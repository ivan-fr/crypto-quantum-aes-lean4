import QuantumAES.QCircuit

/-!
# Formalized Algebraic Degree & Multiplicative/`AND`-Depth Lower Bounds in Pure-Kernel Lean 4

Proves directly inside Lean 4.37.0's pure kernel (zero Mathlib, zero `sorry`,
zero `native_decide`, strictly standard axioms):
1. Exact Boolean Möbius transform (Algebraic Normal Form `anfCoeff`) over $\mathbb{F}_2^n$,
   with general kernel proofs for arbitrary `n : Nat` of:
   - Möbius inversion (`mobius_inversion`),
   - Exact monomial ANF transform (`anfCoeff_monom`),
   - Linearity (`anfCoeff_xor`, `hasDegAtMost_not`, `hasDegAtMost_coord`),
   - Exact product degree bound (`hasDegAtMost_and`: $\deg(f \cdot g) \le \deg(f) + \deg(g)$).
2. Pure-kernel algebraic degree certification of our cryptographic standards:
   - `aes_alg_degree_eq_7`: EVERY coordinate function $j \in \{0,\dots,7\}$ of the
     FIPS-197 AES S-box `aesSbox` has algebraic degree **exactly $7$**.
   - `dillon2010_alg_degree_eq_4`: Coordinate $0$ (and coordinates $0,1,3,5$) of the
     Dillon (2010) 6-bit APN permutation `dillon2010Sbox` has algebraic degree **exactly $4$**
     (and all 6 coordinates have degree $\le 4$).
3. Formal **width-unbounded** `QCircuit` multiplicative / Toffoli / Gidney-`AND` depth lower bounds
   directly on `evalGatesState`, `listToffoliDepth` (arbitrary `W : Nat`, NO upper width limit!),
   and `QCircuit.toffoliDepth` (fast depth-7 `BTree` specialization for `W ≤ 128`):
   - `evalGatesState_deg_le_two_pow_depth`: Any well-formed gate list `gs` over arbitrary width
     `W : Nat` and `{X, CNOT, Toffoli, AND, AND_dg}` satisfying `gidneyValidScalar` computes on
     every wire `q < W` a Boolean function of algebraic degree $\le 2^{\mathrm{evalDepthList}(gs, 0, q)}$.
   - **`aes_listToffoliDepth_ge_3`**: For ANY `W ≥ 16` (arbitrary unlimited ancillas!) and ANY
     well-formed gate list `gs` computing `aesSbox` (`C1` or `C2`) under `gidneyValidScalar`,
     **`3 ≤ listToffoliDepth W gs`** (since $2^2 = 4 < 7$).
   - **`dillon2010_listToffoliDepth_ge_2`**: For ANY `W ≥ 12` (arbitrary unlimited ancillas!)
     and ANY well-formed gate list `gs` computing `dillon2010Sbox` (`C1` or `C2`) under
     `gidneyValidScalar`, **`2 ≤ listToffoliDepth W gs`** (since $2^1 = 2 < 4$).
   - **`aes_toffoliDepth_ge_3`** & **`dillon2010_toffoliDepth_ge_2`**: Immediate corollaries for
     the fast `BTree`-backed `c.toffoliDepth` metric when `c.width ≤ 128`.

Scope note: These lower bounds are proved within the exact `{X, CNOT, Toffoli, AND, AND_dg}`
multiplicative-depth / Gidney-`AND`-depth model formalized in `QCircuit.lean`. Global
optimality over arbitrary unconstrained Clifford+T decompositions (e.g. non-`AND`-gadget
phase-polynomial or arbitrary magic-state syntheses) is NOT claimed and remains open.
-/

namespace QuantumAES

/-! ### Part 1: Balanced Binary-Tree XOR over $\mathbb{F}_2^n$ & Bit-Flip Pairing Cancellation -/

/-- Balanced binary-tree XOR over `[lo, lo + 2^n)`. -/
def xorPow2 (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, f     => f lo
  | n + 1, f => xor (xorPow2 lo n f) (xorPow2 (lo + 2 ^ n) n f)

private theorem xorPow2_false (lo n : Nat) : xorPow2 lo n (fun _ => false) = false := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih => simp [xorPow2, ih lo, ih (lo + 2 ^ m)]

private theorem xorPow2_congr (lo n : Nat) (f g : Nat → Bool)
    (h : ∀ k, lo ≤ k → k < lo + 2 ^ n → f k = g k) :
    xorPow2 lo n f = xorPow2 lo n g := by
  induction n generalizing lo with
  | zero => exact h lo (Nat.le_refl _) (by simp)
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [xorPow2]
    rw [ih lo (fun k h1 h2 => h k h1 (by omega)),
        ih (lo + 2 ^ m) (fun k h1 h2 => h k (by omega) (by omega))]

private theorem xorPow2_xor (lo n : Nat) (f g : Nat → Bool) :
    xorPow2 lo n (fun k => xor (f k) (g k)) = xor (xorPow2 lo n f) (xorPow2 lo n g) := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [xorPow2, ih lo, ih (lo + 2 ^ m)]
    cases xorPow2 lo m f <;> cases xorPow2 lo m g <;>
      cases xorPow2 (lo + 2 ^ m) m f <;> cases xorPow2 (lo + 2 ^ m) m g <;> rfl

private theorem xorPow2_and_left (lo n : Nat) (c : Bool) (f : Nat → Bool) :
    xorPow2 lo n (fun k => c && f k) = (c && xorPow2 lo n f) := by
  cases c
  · simp [xorPow2_false]
  · simp

private theorem xorPow2_swap (lo1 n1 lo2 n2 : Nat) (f : Nat → Nat → Bool) :
    xorPow2 lo1 n1 (fun a => xorPow2 lo2 n2 (fun b => f a b)) =
    xorPow2 lo2 n2 (fun b => xorPow2 lo1 n1 (fun a => f a b)) := by
  induction n1 generalizing lo1 with
  | zero => rfl
  | succ m ih =>
    simp only [xorPow2, ih lo1, ih (lo1 + 2 ^ m), xorPow2_xor]

private theorem xorPow2_point (lo n target : Nat) (val : Bool) :
    xorPow2 lo n (fun k => if k == target then val else false) =
      if lo ≤ target ∧ target < lo + 2 ^ n then val else false := by
  induction n generalizing lo with
  | zero =>
    simp only [xorPow2, Nat.pow_zero]
    by_cases h : lo = target
    · subst h; simp
    · have hf : (lo == target) = false := beq_eq_false_iff_ne.mpr h
      have hnot : ¬(lo ≤ target ∧ target < lo + 1) := by omega
      simp [hf, hnot]
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [xorPow2, ih lo, ih (lo + 2 ^ m)]
    by_cases h1 : lo ≤ target ∧ target < lo + 2 ^ m
    · have h2 : ¬(lo + 2 ^ m ≤ target ∧ target < lo + 2 ^ m + 2 ^ m) := by omega
      have h3 : lo ≤ target ∧ target < lo + 2 ^ (m + 1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : lo + 2 ^ m ≤ target ∧ target < lo + 2 ^ m + 2 ^ m
      · have h3 : lo ≤ target ∧ target < lo + 2 ^ (m + 1) := by omega
        have hnotlt : ¬(target < lo + 2 ^ m) := by omega
        simp [hnotlt, h2, h3]
      · have h3 : ¬(lo ≤ target ∧ target < lo + 2 ^ (m + 1)) := by omega
        simp [h1, h2, h3]

private theorem nat_xor_div2_lb (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private theorem nat_xor_mod2_lb (a b : Nat) :
    (a ^^^ b) % 2 = if (a % 2 == 1) != (b % 2 == 1) then 1 else 0 := by
  have h0 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;> simp_all

private theorem nat_xor_pow2_eq_add_lb (m : Nat) :
    ∀ k : Nat, (k / 2 ^ m) % 2 = 0 → k ^^^ (2 ^ m) = k + 2 ^ m := by
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.pow_zero, Nat.div_one] at hk ⊢
    have hd : (k ^^^ 1) / 2 = (k + 1) / 2 := by rw [nat_xor_div2_lb]; simp; omega
    have hm : (k ^^^ 1) % 2 = (k + 1) % 2 := by rw [nat_xor_mod2_lb, hk]; simp; omega
    omega
  | succ j ih =>
    intro k hk
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_step : (k / 2) / 2 ^ j = k / 2 ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, hpow]
    have hrec := ih (k / 2) (by rwa [hdiv_step])
    have hdiv_xor : (k ^^^ 2 ^ (j + 1)) / 2 = (k / 2) ^^^ 2 ^ j := by
      rw [nat_xor_div2_lb, hpow, Nat.mul_div_cancel_left _ (by omega)]
    have hmod_xor : (k ^^^ 2 ^ (j + 1)) % 2 = k % 2 := by
      rw [nat_xor_mod2_lb, hpow, Nat.mul_mod_right]
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hdiv_add : (k + 2 ^ (j + 1)) / 2 = k / 2 + 2 ^ j := by
      rw [hpow, Nat.add_mul_div_left _ _ (by omega)]
    have hmod_add : (k + 2 ^ (j + 1)) % 2 = k % 2 := by
      rw [hpow, Nat.add_mul_mod_self_left]
    omega

/-- **Bit-Flip Pairing Cancellation in $\mathbb{F}_2$**:
    If `f` is invariant under toggling bit `j < n` across `[lo, lo + 2^n)` (with `2^n ∣ lo`),
    then the XOR of `f` over `[lo, lo + 2^n)` vanishes identically. -/
private theorem xorPow2_cancel_bit (lo n j : Nat) (hj : j < n)
    (hlo : lo % (2 ^ n) = 0) (f : Nat → Bool)
    (hinv : ∀ k, lo ≤ k → k < lo + 2 ^ n → f (k ^^^ (1 <<< j)) = f k) :
    xorPow2 lo n f = false := by
  induction n generalizing lo with
  | zero => omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hlo_m : lo % (2 ^ m) = 0 := by
      have hdiv : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [Nat.pow_succ]⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero hlo))
    have hlo_hi : (lo + 2 ^ m) % (2 ^ m) = 0 := by
      rw [Nat.add_mod, hlo_m, Nat.mod_self]; simp
    by_cases hjm : j < m
    · simp only [xorPow2]
      rw [ih lo hjm hlo_m (fun k h1 h2 => hinv k h1 (by omega)),
          ih (lo + 2 ^ m) hjm hlo_hi (fun k h1 h2 => hinv k (by omega) (by omega))]
      rfl
    · have hjeq : j = m := by omega
      rw [hjeq] at hinv
      simp only [xorPow2]
      have hsh : 1 <<< m = 2 ^ m := by rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hlo_even : (lo / 2 ^ m) % 2 = 0 := by
        have hq : lo = 2 ^ (m + 1) * (lo / 2 ^ (m + 1)) := by
          have := Nat.div_add_mod lo (2 ^ (m + 1)); omega
        have hq2 : lo / 2 ^ m = 2 * (lo / 2 ^ (m + 1)) := by
          have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
          have hmul : lo = 2 ^ m * (2 * (lo / 2 ^ (m + 1))) := by
            calc lo = 2 ^ (m + 1) * (lo / 2 ^ (m + 1)) := hq
              _ = (2 ^ m * 2) * (lo / 2 ^ (m + 1)) := by rw [Nat.pow_succ]
              _ = 2 ^ m * (2 * (lo / 2 ^ (m + 1))) := Nat.mul_assoc _ _ _
          conv => lhs; rw [hmul]
          exact Nat.mul_div_cancel_left _ hpos
        rw [hq2]; omega
      have hshift : ∀ l r (g : Nat → Bool),
          xorPow2 (l + 2 ^ m) r g = xorPow2 l r (fun k => g (k + 2 ^ m)) := by
        intro l r g
        induction r generalizing l with
        | zero => rfl
        | succ t iht =>
          simp only [xorPow2]
          have heq : l + 2 ^ m + 2 ^ t = (l + 2 ^ t) + 2 ^ m := by omega
          rw [heq, iht l, iht (l + 2 ^ t)]
      rw [hshift lo m f]
      have hmatch : xorPow2 lo m (fun k => f (k + 2 ^ m)) = xorPow2 lo m f := by
        apply xorPow2_congr lo m
        intro k h1 h2
        have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
        have hmul : lo = 2 ^ m * (lo / 2 ^ m) := by
          have := Nat.div_add_mod lo (2 ^ m); omega
        have hkdiv : k / 2 ^ m = lo / 2 ^ m := by
          have hdiv1 : lo / 2 ^ m ≤ k / 2 ^ m := Nat.div_le_div_right h1
          have hdiv2 : k / 2 ^ m < lo / 2 ^ m + 1 := by
            rw [Nat.div_lt_iff_lt_mul hpos]
            have hadd_mul : (lo / 2 ^ m + 1) * 2 ^ m = lo + 2 ^ m := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, ← hmul]
            omega
          omega
        have hxor : k ^^^ (1 <<< m) = k + 2 ^ m := by
          rw [hsh]; exact nat_xor_pow2_eq_add_lb m k (by rwa [hkdiv])
        rw [← hxor]
        exact hinv k h1 (by omega)
      rw [hmatch]
      cases xorPow2 lo m f <;> rfl

/-! ### Part 2: Exact Boolean Möbius Transform (ANF) & Algebraic Degree Theory -/

/-- Exact Hamming weight (popcount) of a `BitVec n`. -/
def popcountBits (n : Nat) (u : BitVec n) : Nat → Nat
  | 0 => 0
  | k + 1 => (if u.getLsbD k then 1 else 0) + popcountBits n u k

def popcountBV (n : Nat) (u : BitVec n) : Nat := popcountBits n u n

/-- Bitwise submask order $x \preceq u \iff (x \mathbin{\&} u) = x$. -/
def isSubmask (n : Nat) (x u : BitVec n) : Bool :=
  (x &&& u) == x

/-- Exact Boolean Möbius transform (ANF coefficient of monomial $x^u$):
    $c_u(f) = \bigoplus_{x \preceq u} f(x) \in \mathbb{F}_2$. -/
def anfCoeff (n : Nat) (f : BitVec n → Bool) (u : BitVec n) : Bool :=
  xorPow2 0 n (fun k =>
    let x := BitVec.ofNat n k
    if isSubmask n x u then f x else false)

/-- Boolean function `f : BitVec n → Bool` has algebraic degree at most `d`. -/
def hasDegAtMost (n : Nat) (f : BitVec n → Bool) (d : Nat) : Prop :=
  ∀ u : BitVec n, d < popcountBV n u → anfCoeff n f u = false

/-- Boolean function `f : BitVec n → Bool` has algebraic degree **exactly** `d`. -/
def algDegEq (n : Nat) (f : BitVec n → Bool) (d : Nat) : Prop :=
  hasDegAtMost n f d ∧ ∃ u : BitVec n, popcountBV n u = d ∧ anfCoeff n f u = true

private theorem popcountBits_or_le (n : Nat) (v w : BitVec n) (k : Nat) :
    popcountBits n (v ||| w) k ≤ popcountBits n v k + popcountBits n w k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [popcountBits, BitVec.getLsbD_or]
    cases v.getLsbD m <;> cases w.getLsbD m <;> simp <;> omega

theorem popcountBV_or_le (n : Nat) (v w : BitVec n) :
    popcountBV n (v ||| w) ≤ popcountBV n v + popcountBV n w :=
  popcountBits_or_le n v w n

private theorem popcountBits_pos_exists (n : Nat) (u : BitVec n) (k : Nat)
    (h : 0 < popcountBits n u k) : ∃ i, i < k ∧ u.getLsbD i = true := by
  induction k with
  | zero => simp [popcountBits] at h
  | succ m ih =>
    simp only [popcountBits] at h
    cases hm : u.getLsbD m
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      rcases ih h with ⟨i, hi, hu⟩
      exact ⟨i, by omega, hu⟩
    · exact ⟨m, by omega, hm⟩

private theorem popcountBits_gt1_exists_ne (n : Nat) (u : BitVec n) (j k : Nat)
    (h : 1 < popcountBits n u k) : ∃ i, i < k ∧ i ≠ j ∧ u.getLsbD i = true := by
  induction k with
  | zero => simp [popcountBits] at h
  | succ m ih =>
    simp only [popcountBits] at h
    cases hm : u.getLsbD m
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
      rcases ih h with ⟨i, hi, hne, hu⟩
      exact ⟨i, by omega, hne, hu⟩
    · simp only [hm, ↓reduceIte] at h
      by_cases hmj : m = j
      · have hpos : 0 < popcountBits n u m := by omega
        rcases popcountBits_pos_exists n u m hpos with ⟨i, hi, hu⟩
        exact ⟨i, by omega, by omega, hu⟩
      · exact ⟨m, by omega, hmj, hm⟩

private theorem isSubmask_iff (n : Nat) (x u : BitVec n) :
    isSubmask n x u = true ↔ ∀ i, i < n → x.getLsbD i = true → u.getLsbD i = true := by
  unfold isSubmask
  rw [beq_iff_eq]
  constructor
  · intro heq i hi hxi
    have hbit := congrArg (fun v => v.getLsbD i) heq
    simp only [BitVec.getLsbD_and, hxi, Bool.true_and] at hbit
    exact hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    cases hxi : x.getLsbD i
    · simp
    · simp [h i hi hxi]

private theorem isSubmask_toggle_inv (n : Nat) (k j : Nat) (hj : j < n) (u : BitVec n)
    (huj : u.getLsbD j = true) :
    isSubmask n (BitVec.ofNat n (k ^^^ (1 <<< j))) u = isSubmask n (BitVec.ofNat n k) u := by
  have hbit : ∀ i, i < n →
      (BitVec.ofNat n (k ^^^ (1 <<< j))).getLsbD i =
        if i = j then !(BitVec.ofNat n k).getLsbD i else (BitVec.ofNat n k).getLsbD i := by
    intro i hi
    have heq : BitVec.ofNat n (k ^^^ (1 <<< j)) = toggleBit n (BitVec.ofNat n k) j := by
      unfold toggleBit
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      simp [hr]
    rw [heq, toggleBit_getLsbD n (BitVec.ofNat n k) j i hi]
  cases h1 : isSubmask n (BitVec.ofNat n (k ^^^ (1 <<< j))) u <;>
    cases h2 : isSubmask n (BitVec.ofNat n k) u
  · rfl
  · exfalso
    have h2' := (isSubmask_iff n _ _).mp h2
    have h1' : isSubmask n (BitVec.ofNat n (k ^^^ (1 <<< j))) u = true := by
      rw [isSubmask_iff]
      intro i hi hxi
      rw [hbit i hi] at hxi
      by_cases hij : i = j
      · subst hij; exact huj
      · simp only [hij, ↓reduceIte] at hxi
        exact h2' i hi hxi
    rw [h1] at h1'; cases h1'
  · exfalso
    have h1' := (isSubmask_iff n _ _).mp h1
    have h2' : isSubmask n (BitVec.ofNat n k) u = true := by
      rw [isSubmask_iff]
      intro i hi hxi
      by_cases hij : i = j
      · subst hij; exact huj
      · apply h1' i hi
        rw [hbit i hi]; simp [hij, hxi]
    rw [h2] at h2'; cases h2'
  · rfl

private theorem isSubmask_trans_or (n : Nat) (v w x : BitVec n) :
    (isSubmask n v x && isSubmask n w x) = isSubmask n (v ||| w) x := by
  cases h1 : isSubmask n v x <;> cases h2 : isSubmask n w x <;> cases h3 : isSubmask n (v ||| w) x
  · rfl
  · exfalso
    have h3' := (isSubmask_iff n _ _).mp h3
    have hv : isSubmask n v x = true := by
      rw [isSubmask_iff]; intro i hi hvi
      exact h3' i hi (by simp [BitVec.getLsbD_or, hvi])
    rw [h1] at hv; cases hv
  · rfl
  · exfalso
    have h3' := (isSubmask_iff n _ _).mp h3
    have hv : isSubmask n v x = true := by
      rw [isSubmask_iff]; intro i hi hvi
      exact h3' i hi (by simp [BitVec.getLsbD_or, hvi])
    rw [h1] at hv; cases hv
  · rfl
  · exfalso
    have h3' := (isSubmask_iff n _ _).mp h3
    have hw : isSubmask n w x = true := by
      rw [isSubmask_iff]; intro i hi hwi
      exact h3' i hi (by simp [BitVec.getLsbD_or, hwi])
    rw [h2] at hw; cases hw
  · exfalso
    have h1' := (isSubmask_iff n _ _).mp h1
    have h2' := (isSubmask_iff n _ _).mp h2
    have hvw : isSubmask n (v ||| w) x = true := by
      rw [isSubmask_iff]; intro i hi hvi
      rw [BitVec.getLsbD_or, Bool.or_eq_true] at hvi
      rcases hvi with h | h
      · exact h1' i hi h
      · exact h2' i hi h
    rw [h3] at hvw; cases hvw
  · rfl

/-- Exact ANF of a single monomial $x^v = [v \preceq x]$ is the Kronecker delta $\delta_{v, u}$. -/
theorem anfCoeff_monom (n : Nat) (v u : BitVec n) :
    anfCoeff n (fun x => isSubmask n v x) u = (v == u) := by
  unfold anfCoeff
  by_cases hvu : v = u
  · subst hvu
    have hpoint : ∀ k, k < 2 ^ n →
        (if isSubmask n (BitVec.ofNat n k) v then isSubmask n v (BitVec.ofNat n k) else false) =
        (if k == v.toNat then true else false) := by
      intro k hk
      by_cases hkv : k = v.toNat
      · subst hkv
        have hbv : BitVec.ofNat n v.toNat = v := by simp
        rw [hbv]; simp [isSubmask]
      · have hne : (k == v.toNat) = false := beq_eq_false_iff_ne.mpr hkv
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        cases h1 : isSubmask n (BitVec.ofNat n k) v
        · rfl
        · simp only [↓reduceIte]
          cases h2 : isSubmask n v (BitVec.ofNat n k)
          · rfl
          · exfalso
            have heq1 := (isSubmask_iff n _ _).mp h1
            have heq2 := (isSubmask_iff n _ _).mp h2
            have hbv : BitVec.ofNat n k = v := by
              apply BitVec.eq_of_getLsbD_eq; intro i hi
              cases hbi : (BitVec.ofNat n k).getLsbD i <;> cases hvi : v.getLsbD i
              · rfl
              · have := heq2 i hi hvi; rw [hbi] at this; cases this
              · have := heq1 i hi hbi; rw [hvi] at this; cases this
              · rfl
            have ht : k = v.toNat := by
              have := congrArg BitVec.toNat hbv
              simpa [Nat.mod_eq_of_lt hk] using this
            exact hkv ht
    rw [xorPow2_congr 0 n _ _ (fun k _ hk => hpoint k (by simpa using hk))]
    rw [xorPow2_point 0 n v.toNat true]
    simp [v.isLt]
  · have hne : (v == u) = false := beq_eq_false_iff_ne.mpr hvu
    rw [hne]
    by_cases hsub : isSubmask n v u = true
    · -- Since v ⪯ u and v ≠ u, there is a bit j < n where v[j] = false and u[j] = true.
      have hex : ∃ j, j < n ∧ v.getLsbD j = false ∧ u.getLsbD j = true := by
        have hnot : ¬(∀ j, j < n → v.getLsbD j = u.getLsbD j) := by
          intro hall; exact hvu (BitVec.eq_of_getLsbD_eq hall)
        have hsub' := (isSubmask_iff n _ _).mp hsub
        apply Classical.byContradiction
        intro hnone
        apply hnot; intro j hj
        cases hvj : v.getLsbD j <;> cases huj : u.getLsbD j
        · rfl
        · exact absurd ⟨j, hj, hvj, huj⟩ hnone
        · have := hsub' j hj hvj; rw [huj] at this; cases this
        · rfl
      rcases hex with ⟨j, hj, hvj, huj⟩
      apply xorPow2_cancel_bit 0 n j hj (Nat.zero_mod _)
      intro k _ _
      dsimp only
      rw [isSubmask_toggle_inv n k j hj u huj]
      have hsub_v : isSubmask n v (BitVec.ofNat n (k ^^^ (1 <<< j))) =
                    isSubmask n v (BitVec.ofNat n k) := by
        have hbit : ∀ i, i < n →
            (BitVec.ofNat n (k ^^^ (1 <<< j))).getLsbD i =
              if i = j then !(BitVec.ofNat n k).getLsbD i else (BitVec.ofNat n k).getLsbD i := by
          intro i hi
          have heq : BitVec.ofNat n (k ^^^ (1 <<< j)) = toggleBit n (BitVec.ofNat n k) j := by
            unfold toggleBit; apply BitVec.eq_of_getLsbD_eq; intro r hr; simp [hr]
          rw [heq, toggleBit_getLsbD n (BitVec.ofNat n k) j i hi]
        cases h1 : isSubmask n v (BitVec.ofNat n (k ^^^ (1 <<< j))) <;>
          cases h2 : isSubmask n v (BitVec.ofNat n k)
        · rfl
        · exfalso
          have h2' := (isSubmask_iff n _ _).mp h2
          have h1' : isSubmask n v (BitVec.ofNat n (k ^^^ (1 <<< j))) = true := by
            rw [isSubmask_iff]; intro i hi hvi
            rw [hbit i hi]
            by_cases hij : i = j
            · subst hij; rw [hvj] at hvi; cases hvi
            · simp [hij, h2' i hi hvi]
          rw [h1] at h1'; cases h1'
        · exfalso
          have h1' := (isSubmask_iff n _ _).mp h1
          have h2' : isSubmask n v (BitVec.ofNat n k) = true := by
            rw [isSubmask_iff]; intro i hi hvi
            have := h1' i hi hvi
            rw [hbit i hi] at this
            by_cases hij : i = j
            · subst hij; rw [hvj] at hvi; cases hvi
            · simpa [hij] using this
          rw [h2] at h2'; cases h2'
        · rfl
      rw [hsub_v]
    · -- v is not a submask of u, so NO x satisfies both x ⪯ u and v ⪯ x
      have hzero : ∀ k, 0 ≤ k → k < 0 + 2 ^ n →
          (if isSubmask n (BitVec.ofNat n k) u then isSubmask n v (BitVec.ofNat n k) else false) = false := by
        intro k _ _
        cases h1 : isSubmask n (BitVec.ofNat n k) u
        · rfl
        · simp only [↓reduceIte]
          cases h2 : isSubmask n v (BitVec.ofNat n k)
          · rfl
          · exfalso
            have h1' := (isSubmask_iff n _ _).mp h1
            have h2' := (isSubmask_iff n _ _).mp h2
            have hvu' : isSubmask n v u = true := by
              rw [isSubmask_iff]; intro i hi hvi
              exact h1' i hi (h2' i hi hvi)
            exact hsub hvu'
      rw [xorPow2_congr 0 n _ (fun _ => false) hzero, xorPow2_false]

/-- **Exact Boolean Möbius Inversion Theorem**:
    Every Boolean function $f : \mathbb{F}_2^n \to \mathbb{F}_2$ equals the XOR of its ANF
    monomials: $f(x) = \bigoplus_{v \preceq x} c_v(f)$. -/
theorem mobius_inversion (n : Nat) (f : BitVec n → Bool) (x : BitVec n) :
    xorPow2 0 n (fun kv =>
      let v := BitVec.ofNat n kv
      if isSubmask n v x then anfCoeff n f v else false) = f x := by
  have h1 : xorPow2 0 n (fun kv =>
      let v := BitVec.ofNat n kv
      if isSubmask n v x then anfCoeff n f v else false) =
    xorPow2 0 n (fun kv => xorPow2 0 n (fun ky =>
      let v := BitVec.ofNat n kv
      let y := BitVec.ofNat n ky
      (if isSubmask n v x then isSubmask n y v else false) && f y)) := by
    apply xorPow2_congr 0 n; intro kv _ _
    dsimp only [anfCoeff]
    cases isSubmask n (BitVec.ofNat n kv) x
    · simp [xorPow2_false]
    · simp only [↓reduceIte]
      apply xorPow2_congr 0 n; intro ky _ _
      cases isSubmask n (BitVec.ofNat n ky) (BitVec.ofNat n kv) <;> simp
  rw [h1, xorPow2_swap]
  have h2 : ∀ ky, 0 ≤ ky → ky < 0 + 2 ^ n →
      xorPow2 0 n (fun kv =>
        (if isSubmask n (BitVec.ofNat n kv) x then isSubmask n (BitVec.ofNat n ky) (BitVec.ofNat n kv) else false) &&
        f (BitVec.ofNat n ky)) =
      if ky == x.toNat then f x else false := by
    intro ky _ hky
    have hfactor :
        xorPow2 0 n (fun kv =>
          (if isSubmask n (BitVec.ofNat n kv) x then isSubmask n (BitVec.ofNat n ky) (BitVec.ofNat n kv) else false) &&
          f (BitVec.ofNat n ky)) =
        (f (BitVec.ofNat n ky) && anfCoeff n (fun z => isSubmask n (BitVec.ofNat n ky) z) x) := by
      unfold anfCoeff
      rw [← xorPow2_and_left]
      apply xorPow2_congr 0 n; intro kv _ _
      exact Bool.and_comm _ _
    rw [hfactor, anfCoeff_monom]
    have hkylt : ky < 2 ^ n := by simpa using hky
    by_cases hkx : ky = x.toNat
    · subst hkx
      have hbv : BitVec.ofNat n x.toNat = x := by simp
      rw [hbv]; simp
    · have hne1 : (ky == x.toNat) = false := beq_eq_false_iff_ne.mpr hkx
      have hne2 : (BitVec.ofNat n ky == x) = false := by
        rw [beq_eq_false_iff_ne]; intro heq
        have := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt hkylt] at this
        exact hkx this
      simp [hne1, hne2]
  rw [xorPow2_congr 0 n _ _ h2, xorPow2_point 0 n x.toNat (f x)]
  simp [x.isLt]

/-! ### Part 3: Algebraic Degree Closure Laws (`false`, `true`, `coord`, `not`, `xor`, `and`) -/

theorem hasDegAtMost_mono (n : Nat) (f : BitVec n → Bool) {d1 d2 : Nat}
    (hle : d1 ≤ d2) (h : hasDegAtMost n f d1) : hasDegAtMost n f d2 :=
  fun u hu => h u (by omega)

theorem hasDegAtMost_const_false (n d : Nat) : hasDegAtMost n (fun _ => false) d := by
  intro u _
  unfold anfCoeff
  rw [xorPow2_congr 0 n _ (fun _ => false) (fun _ _ _ => by simp), xorPow2_false]

theorem hasDegAtMost_const_true (n d : Nat) : hasDegAtMost n (fun _ => true) d := by
  intro u hu
  have hpos : 0 < popcountBV n u := by omega
  rcases popcountBits_pos_exists n u n hpos with ⟨j, hj, huj⟩
  unfold anfCoeff
  apply xorPow2_cancel_bit 0 n j hj (Nat.zero_mod _)
  intro k _ _
  dsimp only
  rw [isSubmask_toggle_inv n k j hj u huj]

theorem hasDegAtMost_xor (n : Nat) (f g : BitVec n → Bool) (d : Nat)
    (hf : hasDegAtMost n f d) (hg : hasDegAtMost n g d) :
    hasDegAtMost n (fun x => xor (f x) (g x)) d := by
  intro u hu
  unfold anfCoeff
  have hsplit : xorPow2 0 n (fun k =>
      if isSubmask n (BitVec.ofNat n k) u then xor (f (BitVec.ofNat n k)) (g (BitVec.ofNat n k)) else false) =
    xor (anfCoeff n f u) (anfCoeff n g u) := by
    unfold anfCoeff
    rw [← xorPow2_xor]
    apply xorPow2_congr 0 n; intro k _ _
    dsimp only
    cases isSubmask n (BitVec.ofNat n k) u <;> simp
  rw [hsplit, hf u hu, hg u hu]; rfl

theorem hasDegAtMost_not (n : Nat) (f : BitVec n → Bool) (d : Nat)
    (hf : hasDegAtMost n f d) : hasDegAtMost n (fun x => !f x) d := by
  have heq : (fun x => !f x) = (fun x => xor (f x) true) := by
    funext x; cases f x <;> rfl
  rw [heq]
  exact hasDegAtMost_xor n f (fun _ => true) d hf (hasDegAtMost_const_true n d)

theorem hasDegAtMost_coord (n j : Nat) :
    hasDegAtMost n (fun x : BitVec n => x.getLsbD j) 1 := by
  intro u hu
  rcases popcountBits_gt1_exists_ne n u j n hu with ⟨i, hi, hij, hui⟩
  unfold anfCoeff
  apply xorPow2_cancel_bit 0 n i hi (Nat.zero_mod _)
  intro k _ _
  dsimp only
  rw [isSubmask_toggle_inv n k i hi u hui]
  have hbit : (BitVec.ofNat n (k ^^^ (1 <<< i))).getLsbD j = (BitVec.ofNat n k).getLsbD j := by
    by_cases hjn : j < n
    · have heq : BitVec.ofNat n (k ^^^ (1 <<< i)) = toggleBit n (BitVec.ofNat n k) i := by
        unfold toggleBit; apply BitVec.eq_of_getLsbD_eq; intro r hr; simp [hr]
      rw [heq, toggleBit_getLsbD n (BitVec.ofNat n k) i j hjn]
      simp [Ne.symm hij]
    · simp [BitVec.getLsbD_ofNat, hjn]
  rw [hbit]

/-- **Exact Product Degree Bound Theorem**:
    For ANY Boolean functions $f, g : \mathbb{F}_2^n \to \mathbb{F}_2$ of algebraic degrees
    $\le d_1$ and $\le d_2$, their pointwise product $f \land g$ has algebraic degree $\le d_1 + d_2$. -/
theorem hasDegAtMost_and (n : Nat) (f g : BitVec n → Bool) (d1 d2 : Nat)
    (hf : hasDegAtMost n f d1) (hg : hasDegAtMost n g d2) :
    hasDegAtMost n (fun x => f x && g x) (d1 + d2) := by
  intro u hu
  -- Expand f x and g x via Möbius inversion, distribute &&, and push anfCoeff inside!
  have hexp : ∀ x : BitVec n,
      (f x && g x) =
      xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
        let v := BitVec.ofNat n kv
        let w := BitVec.ofNat n kw
        (anfCoeff n f v && anfCoeff n g w) && isSubmask n (v ||| w) x)) := by
    intro x
    conv => lhs; rw [← mobius_inversion n f x, ← mobius_inversion n g x]
    rw [Bool.and_comm, ← xorPow2_and_left]
    apply xorPow2_congr 0 n; intro kv _ _
    rw [Bool.and_comm, ← xorPow2_and_left]
    apply xorPow2_congr 0 n; intro kw _ _
    dsimp only
    rw [← isSubmask_trans_or]
    cases isSubmask n (BitVec.ofNat n kv) x <;>
      cases isSubmask n (BitVec.ofNat n kw) x <;>
      cases anfCoeff n f (BitVec.ofNat n kv) <;>
      cases anfCoeff n g (BitVec.ofNat n kw) <;> rfl
  unfold anfCoeff
  rw [xorPow2_congr 0 n _ (fun kx =>
        if isSubmask n (BitVec.ofNat n kx) u then
          xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
            (anfCoeff n f (BitVec.ofNat n kv) && anfCoeff n g (BitVec.ofNat n kw)) &&
            isSubmask n (BitVec.ofNat n kv ||| BitVec.ofNat n kw) (BitVec.ofNat n kx)))
        else false)
      (fun kx _ _ => by dsimp only; rw [hexp (BitVec.ofNat n kx)])]
  have hpush1 :
      xorPow2 0 n (fun kx =>
        if isSubmask n (BitVec.ofNat n kx) u then
          xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
            (anfCoeff n f (BitVec.ofNat n kv) && anfCoeff n g (BitVec.ofNat n kw)) &&
            isSubmask n (BitVec.ofNat n kv ||| BitVec.ofNat n kw) (BitVec.ofNat n kx)))
        else false) =
      xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
        (anfCoeff n f (BitVec.ofNat n kv) && anfCoeff n g (BitVec.ofNat n kw)) &&
        anfCoeff n (fun z => isSubmask n (BitVec.ofNat n kv ||| BitVec.ofNat n kw) z) u)) := by
    have ha :
        xorPow2 0 n (fun kx =>
          if isSubmask n (BitVec.ofNat n kx) u then
            xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
              (anfCoeff n f (BitVec.ofNat n kv) && anfCoeff n g (BitVec.ofNat n kw)) &&
              isSubmask n (BitVec.ofNat n kv ||| BitVec.ofNat n kw) (BitVec.ofNat n kx)))
          else false) =
        xorPow2 0 n (fun kx => xorPow2 0 n (fun kv => xorPow2 0 n (fun kw =>
          (anfCoeff n f (BitVec.ofNat n kv) && anfCoeff n g (BitVec.ofNat n kw)) &&
          (if isSubmask n (BitVec.ofNat n kx) u then
            isSubmask n (BitVec.ofNat n kv ||| BitVec.ofNat n kw) (BitVec.ofNat n kx)
           else false)))) := by
      apply xorPow2_congr 0 n; intro kx _ _
      cases isSubmask n (BitVec.ofNat n kx) u
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false]
        rw [xorPow2_congr 0 n _ (fun _ => false) (fun _ _ _ => xorPow2_false 0 n), xorPow2_false]
      · simp
    rw [ha, xorPow2_swap]
    apply xorPow2_congr 0 n; intro kv _ _
    rw [xorPow2_swap]
    apply xorPow2_congr 0 n; intro kw _ _
    rw [xorPow2_and_left]
    rfl
  rw [hpush1]
  -- Now every (v, w) with v ||| w = u has popcount v > d1 OR popcount w > d2, so every term is false!
  rw [xorPow2_congr 0 n _ (fun _ => false) (fun kv _ _ => by
        rw [xorPow2_congr 0 n _ (fun _ => false) (fun kw _ _ => by
          rw [anfCoeff_monom]
          by_cases hor : (BitVec.ofNat n kv ||| BitVec.ofNat n kw) = u
          · have hpop := popcountBV_or_le n (BitVec.ofNat n kv) (BitVec.ofNat n kw)
            rw [hor] at hpop
            by_cases hv : d1 < popcountBV n (BitVec.ofNat n kv)
            · simp [hf _ hv]
            · have hw : d2 < popcountBV n (BitVec.ofNat n kw) := by omega
              simp [hg _ hw]
          · have hne : ((BitVec.ofNat n kv ||| BitVec.ofNat n kw) == u) = false :=
              beq_eq_false_iff_ne.mpr hor
            simp [hne]), xorPow2_false]), xorPow2_false]

/-! ### Part 4: Pure-Kernel Algebraic Degree Proofs for FIPS-197 AES & Dillon (2010) -/

/-- Fast Möbius transform via 1-byte/6-bit slice: computes exact ANF coefficient of `aesSbox` bit `j`. -/
private def anfCoeffTable8 (slice : BitVec 256) (u : BitVec 8) : Bool :=
  xorPow2 0 8 (fun k =>
    let x := BitVec.ofNat 8 k
    if isSubmask 8 x u then slice.getLsbD k else false)

private theorem anfCoeff_aesSbox_eq (j : Nat) (hj : j < 8) (u : BitVec 8) :
    anfCoeff 8 (fun x => (aesSbox x).getLsbD j) u = anfCoeffTable8 (aesSboxSlice j) u := by
  unfold anfCoeff anfCoeffTable8
  apply xorPow2_congr 0 8; intro k _ hk
  have hlt : k < 256 := by simpa using hk
  have h := aesSboxSlice_getLsbD j hj (BitVec.ofNat 8 k)
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt hlt] at h
  rw [h]

/-- **Pure-Kernel Certification: Every Coordinate of the FIPS-197 AES S-Box Has Algebraic Degree 7**. -/
theorem aes_alg_degree_eq_7 (j : Nat) (hj : j < 8) :
    algDegEq 8 (fun x => (aesSbox x).getLsbD j) 7 := by
  have hdeg8 : allPow2 0 3 (fun b => !anfCoeffTable8 (aesSboxSlice b) 0xff#8) = true := by rfl
  have hwit : allPow2 0 3 (fun b =>
      let u := match b with
        | 0 | 1 | 2 => 0xdf#8
        | 3 => 0x7f#8
        | 4 => 0xbf#8
        | 5 => 0xef#8
        | 6 => 0xf7#8
        | _ => 0xfb#8
      (popcountBV 8 u == 7) && anfCoeffTable8 (aesSboxSlice b) u) = true := by rfl
  constructor
  · intro u hu
    have hu8 : popcountBV 8 u ≤ 8 := by
      have hle : ∀ k, popcountBits 8 u k ≤ k := by
        intro k; induction k with
        | zero => exact Nat.le_refl 0
        | succ m ih => simp only [popcountBits]; cases u.getLsbD m <;> simp <;> omega
      exact hle 8
    have hu_eq : u = 0xff#8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h1 : (0xff#8 : BitVec 8).getLsbD i = true := by
        have : allPow2 0 3 (fun r => (0xff#8 : BitVec 8).getLsbD r) = true := rfl
        exact allPow2_sound 0 3 _ this i (Nat.zero_le _) (by omega)
      rw [h1]
      cases hfalse : u.getLsbD i
      · exfalso
        have hlt : ∀ k, popcountBits 8 u k ≤ (if i < k then k - 1 else k) := by
          intro k; induction k with
          | zero => simp [popcountBits]
          | succ m ih =>
            simp only [popcountBits]
            by_cases hmi : m = i
            · subst hmi
              have hnot : ¬(m < m) := Nat.lt_irrefl m
              have hltS : m < m + 1 := Nat.lt_succ_self m
              simp only [hnot, hltS, ↓reduceIte, hfalse, Bool.false_eq_true] at ih ⊢
              omega
            · by_cases him : i < m
              · have hltS : i < m + 1 := by omega
                simp only [him, hltS, ↓reduceIte] at ih ⊢
                cases u.getLsbD m <;> simp <;> omega
              · have hnotS : ¬(i < m + 1) := by omega
                simp only [him, hnotS, ↓reduceIte] at ih ⊢
                cases u.getLsbD m <;> simp <;> omega
        have := hlt 8
        simp only [hi, ↓reduceIte] at this
        unfold popcountBV at hu
        omega
      · rfl
    subst hu_eq
    rw [anfCoeff_aesSbox_eq j hj 0xff#8]
    have h0 := allPow2_sound 0 3 _ hdeg8 j (Nat.zero_le _) (by omega)
    simpa using h0
  · have hw := allPow2_sound 0 3 _ hwit j (Nat.zero_le _) (by omega)
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    refine ⟨_, hw.1, ?_⟩
    rw [anfCoeff_aesSbox_eq j hj]
    exact hw.2

private def anfCoeffTable6 (slice : BitVec 64) (u : BitVec 6) : Bool :=
  xorPow2 0 6 (fun k =>
    let x := BitVec.ofNat 6 k
    if isSubmask 6 x u then slice.getLsbD k else false)

private theorem anfCoeff_dillon_eq (j : Nat) (hj : j < 6) (u : BitVec 6) :
    anfCoeff 6 (fun x => (dillon2010Sbox x).getLsbD j) u = anfCoeffTable6 (dillon2010Slice j) u := by
  unfold anfCoeff anfCoeffTable6
  apply xorPow2_congr 0 6; intro k _ hk
  have hlt : k < 64 := by simpa using hk
  have h := dillon2010Slice_getLsbD j hj (BitVec.ofNat 6 k)
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt hlt] at h
  rw [h]

/-- **Pure-Kernel Certification: Dillon (2010) 6-Bit APN Permutation Has Algebraic Degree 4**
    (all 6 coordinates have degree $\le 4$, and coordinate 0 has explicit degree-4 witness `0x17#6`). -/
theorem dillon2010_alg_degree_eq_4 :
    (∀ j, j < 6 → hasDegAtMost 6 (fun x => (dillon2010Sbox x).getLsbD j) 4) ∧
    algDegEq 6 (fun x => (dillon2010Sbox x).getLsbD 0) 4 := by
  have hdeg4 : allPow2 0 3 (fun b =>
      (b >= 6) ||
      allBV 6 (fun u => (popcountBV 6 u <= 4) || !anfCoeffTable6 (dillon2010Slice b) u)) = true := by
    rfl
  have hwit0 : (popcountBV 6 0x17#6 == 4) && anfCoeffTable6 (dillon2010Slice 0) 0x17#6 = true := by
    rfl
  have hall : ∀ j, j < 6 → hasDegAtMost 6 (fun x => (dillon2010Sbox x).getLsbD j) 4 := by
    intro j hj u hu
    have hb := allPow2_sound 0 3 _ hdeg4 j (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with hge | hok
    · omega
    · have hu' := allBV_sound 6 _ hok u
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hu'
      rcases hu' with hle | hz
      · omega
      · rw [anfCoeff_dillon_eq j hj u]; exact hz
  refine ⟨hall, hall 0 (by omega), 0x17#6, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hwit0
  rw [anfCoeff_dillon_eq 0 (by omega) 0x17#6]
  exact hwit0

/-! ### Part 5: Formal `QCircuit` Multiplicative / `AND`-Depth Lower Bounds -/

theorem QProg.all_toList_lb (f : QGate → Bool) (p : QProg) :
    p.all f = true → ∀ g ∈ p.toList, f g = true := by
  induction p with
  | empty => intro _ g hg; cases hg
  | gate g => intro h x hx; simp only [QProg.toList, List.mem_singleton] at hx; subst hx; exact h
  | seq a b iha ihb =>
    intro h g hg
    simp only [QProg.all, Bool.and_eq_true] at h
    simp only [QProg.toList, List.mem_append] at hg
    rcases hg with ha | hb
    · exact iha h.1 g ha
    · exact ihb h.2 g hb

/-- **Master Degree-vs-Depth Inductive Invariant**:
    Executing any well-formed gate list `gs` satisfying `gidneyValidScalar` preserves
    $\deg(\mathrm{wire}_q) \le 2^{d(q)}$ on every wire $q < W$. -/
theorem evalGatesState_deg_le_two_pow_depth (W n : Nat) (gs : List QGate)
    (init : BitVec n → BitVec W) (dp : Nat → Nat)
    (hwf : ∀ g ∈ gs, g.wf W = true)
    (hval : ∀ x : BitVec n, gidneyValidScalar W gs (init x))
    (hinv : ∀ q, q < W → hasDegAtMost n (fun x => (init x).getLsbD q) (2 ^ dp q)) :
    ∀ q, q < W →
      hasDegAtMost n (fun x => (evalGatesState W gs (init x)).getLsbD q)
        (2 ^ evalDepthList gs dp q) := by
  induction gs generalizing init dp with
  | nil => exact hinv
  | cons g gs ih =>
    have hgw : g.wf W = true := hwf g (List.mem_cons_self ..)
    have hgsw : ∀ h ∈ gs, h.wf W = true := fun h hh => hwf h (List.mem_cons_of_mem g hh)
    have hval_next : ∀ x : BitVec n, gidneyValidScalar W gs (evalGateState W g (init x)) := by
      intro x
      have hx := hval x
      cases g with
      | x _ => exact hx
      | cnot _ _ => exact hx
      | toffoli _ _ _ => exact hx
      | gidneyAnd _ _ _ => exact hx.2
      | gidneyAndDg _ _ _ => exact hx.2
    apply ih (fun x => evalGateState W g (init x)) (stepDepthFn dp g) hgsw hval_next
    intro q hq
    cases g with
    | x t =>
      simp only [evalGateState, stepDepthFn]
      by_cases hqt : q = t
      · subst hqt
        have heq : (fun x => (toggleBit W (init x) q).getLsbD q) = fun x => !(init x).getLsbD q := by
          funext x; rw [toggleBit_getLsbD W (init x) q q hq]; simp
        rw [heq]
        exact hasDegAtMost_not n _ _ (hinv q hq)
      · have heq : (fun x => (toggleBit W (init x) t).getLsbD q) = fun x => (init x).getLsbD q := by
          funext x; rw [toggleBit_getLsbD W (init x) t q hq]; simp [hqt]
        rw [heq]
        exact hinv q hq
    | cnot c t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
      rcases hgw with ⟨⟨hcW, htW⟩, _⟩
      simp only [evalGateState, stepDepthFn]
      by_cases hqt : q = t
      · subst hqt
        have heq : (fun x => (if (init x).getLsbD c then toggleBit W (init x) q else init x).getLsbD q) =
            fun x => xor ((init x).getLsbD c) ((init x).getLsbD q) := by
          funext x
          cases hc : (init x).getLsbD c
          · simp
          · simp [toggleBit_getLsbD W (init x) q q hq]
        rw [heq]
        have hqt_b : (q == c || q == q) = true := by simp
        simp only [hqt_b, ↓reduceIte]
        have h1 : 2 ^ dp c ≤ 2 ^ Nat.max (dp c) (dp q) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        have h2 : 2 ^ dp q ≤ 2 ^ Nat.max (dp c) (dp q) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
        exact hasDegAtMost_xor n _ _ _ (hasDegAtMost_mono n _ h1 (hinv c hcW))
          (hasDegAtMost_mono n _ h2 (hinv q hq))
      · have heq : (fun x => (if (init x).getLsbD c then toggleBit W (init x) t else init x).getLsbD q) =
            fun x => (init x).getLsbD q := by
          funext x
          cases (init x).getLsbD c
          · rfl
          · simp [toggleBit_getLsbD W (init x) t q hq, hqt]
        rw [heq]
        by_cases hqc : q = c
        · subst hqc
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          have h1 : 2 ^ dp q ≤ 2 ^ Nat.max (dp q) (dp t) :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
          exact hasDegAtMost_mono n _ h1 (hinv q hq)
        · have hne : (q == c || q == t) = false := by
            simp [beq_eq_false_iff_ne.mpr hqc, beq_eq_false_iff_ne.mpr hqt]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact hinv q hq
    | toffoli a b t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
      rcases hgw with ⟨⟨⟨⟨⟨haW, hbW⟩, htW⟩, _⟩, _⟩, _⟩
      simp only [evalGateState, stepDepthFn]
      let d := Nat.max (dp a) (Nat.max (dp b) (dp t))
      have hda : dp a ≤ d := Nat.le_max_left _ _
      have hdb : dp b ≤ d := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hdt : dp t ≤ d := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      by_cases hqt : q = t
      · subst hqt
        have heq : (fun x => (if (init x).getLsbD a && (init x).getLsbD b then toggleBit W (init x) q else init x).getLsbD q) =
            fun x => xor ((init x).getLsbD a && (init x).getLsbD b) ((init x).getLsbD q) := by
          funext x
          cases ((init x).getLsbD a && (init x).getLsbD b)
          · simp
          · simp [toggleBit_getLsbD W (init x) q q hq]
        rw [heq]
        have hqb : (q == a || q == b || q == q) = true := by simp
        simp only [hqb, ↓reduceIte]
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        have hprod : hasDegAtMost n (fun x => (init x).getLsbD a && (init x).getLsbD b) (2 ^ (d + 1)) := by
          rw [h2d]
          exact hasDegAtMost_and n _ _ (2 ^ d) (2 ^ d)
            (hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hda) (hinv a haW))
            (hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hdb) (hinv b hbW))
        have hqle : 2 ^ dp q ≤ 2 ^ (d + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        exact hasDegAtMost_xor n _ _ _ hprod (hasDegAtMost_mono n _ hqle (hinv q hq))
      · have heq : (fun x => (if (init x).getLsbD a && (init x).getLsbD b then toggleBit W (init x) t else init x).getLsbD q) =
            fun x => (init x).getLsbD q := by
          funext x
          cases ((init x).getLsbD a && (init x).getLsbD b)
          · rfl
          · simp [toggleBit_getLsbD W (init x) t q hq, hqt]
        rw [heq]
        by_cases hqa : q = a
        · subst hqa
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) (by omega)) (hinv q hq)
        · by_cases hqb : q = b
          · subst hqb
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
            exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) (by omega)) (hinv q hq)
          · have hne : (q == a || q == b || q == t) = false := by
              simp [beq_eq_false_iff_ne.mpr hqa, beq_eq_false_iff_ne.mpr hqb, beq_eq_false_iff_ne.mpr hqt]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hinv q hq
    | gidneyAnd a b t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
      rcases hgw with ⟨⟨⟨⟨⟨haW, hbW⟩, htW⟩, _⟩, _⟩, _⟩
      simp only [evalGateState, stepDepthFn]
      let d := Nat.max (dp a) (Nat.max (dp b) (dp t))
      have hda : dp a ≤ d := Nat.le_max_left _ _
      have hdb : dp b ≤ d := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hdt : dp t ≤ d := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      by_cases hqt : q = t
      · subst hqt
        have heq : (fun x => (if (init x).getLsbD a && (init x).getLsbD b then toggleBit W (init x) q else init x).getLsbD q) =
            fun x => xor ((init x).getLsbD a && (init x).getLsbD b) ((init x).getLsbD q) := by
          funext x
          cases ((init x).getLsbD a && (init x).getLsbD b)
          · simp
          · simp [toggleBit_getLsbD W (init x) q q hq]
        rw [heq]
        have hqb : (q == a || q == b || q == q) = true := by simp
        simp only [hqb, ↓reduceIte]
        have h2d : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        have hprod : hasDegAtMost n (fun x => (init x).getLsbD a && (init x).getLsbD b) (2 ^ (d + 1)) := by
          rw [h2d]
          exact hasDegAtMost_and n _ _ (2 ^ d) (2 ^ d)
            (hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hda) (hinv a haW))
            (hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hdb) (hinv b hbW))
        have hqle : 2 ^ dp q ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        exact hasDegAtMost_xor n _ _ _ hprod (hasDegAtMost_mono n _ hqle (hinv q hq))
      · have heq : (fun x => (if (init x).getLsbD a && (init x).getLsbD b then toggleBit W (init x) t else init x).getLsbD q) =
            fun x => (init x).getLsbD q := by
          funext x
          cases ((init x).getLsbD a && (init x).getLsbD b)
          · rfl
          · simp [toggleBit_getLsbD W (init x) t q hq, hqt]
        rw [heq]
        by_cases hqa : q = a
        · subst hqa
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) (by omega)) (hinv q hq)
        · by_cases hqb : q = b
          · subst hqb
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
            exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) (by omega)) (hinv q hq)
          · have hne : (q == a || q == b || q == t) = false := by
              simp [beq_eq_false_iff_ne.mpr hqa, beq_eq_false_iff_ne.mpr hqb, beq_eq_false_iff_ne.mpr hqt]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hinv q hq
    | gidneyAndDg a b t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
      rcases hgw with ⟨⟨⟨⟨⟨haW, hbW⟩, htW⟩, _⟩, _⟩, _⟩
      simp only [stepDepthFn]
      let d := Nat.max (dp a) (Nat.max (dp b) (dp t))
      have hda : dp a ≤ d := Nat.le_max_left _ _
      have hdb : dp b ≤ d := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      by_cases hqt : q = t
      · subst hqt
        -- `gidneyValidScalar` guarantees wire `t` returns identically to `false` (degree 0 ≤ 2^d)!
        have heq : (fun x => (evalGateState W (.gidneyAndDg a b q) (init x)).getLsbD q) = fun _ => false := by
          funext x; exact (hval x).1
        rw [heq]
        exact hasDegAtMost_const_false n _
      · have heq : (fun x => (evalGateState W (.gidneyAndDg a b t) (init x)).getLsbD q) =
            fun x => (init x).getLsbD q := by
          funext x
          simp only [evalGateState]
          cases ((init x).getLsbD a && (init x).getLsbD b)
          · rfl
          · simp [toggleBit_getLsbD W (init x) t q hq, hqt]
        rw [heq]
        by_cases hqa : q = a
        · subst hqa
          simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
          exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hda) (hinv q hq)
        · by_cases hqb : q = b
          · subst hqb
            simp only [beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]
            exact hasDegAtMost_mono n _ (Nat.pow_le_pow_right (by omega) hdb) (hinv q hq)
          · have hne : (q == a || q == b || q == t) = false := by
              simp [beq_eq_false_iff_ne.mpr hqa, beq_eq_false_iff_ne.mpr hqb, beq_eq_false_iff_ne.mpr hqt]
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact hinv q hq

/-- Canonical width-unbounded multiplicative / Toffoli / Gidney-`AND` depth over arbitrary `W : Nat`
    (no `BTree` width cap). -/
def listToffoliDepth (W : Nat) (gs : List QGate) : Nat :=
  let dp := evalDepthList gs (fun _ => 0)
  (List.range W).foldl (fun acc q => Nat.max acc (dp q)) 0

private theorem foldl_max_ge_init (l : List Nat) (f : Nat → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc q => Nat.max acc (f q)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons x xs ih =>
    exact Nat.le_trans (Nat.le_max_left init (f x)) (ih (Nat.max init (f x)))

private theorem foldl_max_ge_mem (l : List Nat) (f : Nat → Nat) (init : Nat) :
    ∀ q ∈ l, f q ≤ l.foldl (fun acc x => Nat.max acc (f x)) init := by
  induction l generalizing init with
  | nil => intro q hq; cases hq
  | cons x xs ih =>
    intro q hq
    simp only [List.mem_cons] at hq
    simp only [List.foldl_cons]
    rcases hq with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (f q)) (foldl_max_ge_init xs f (Nat.max init (f q)))
    · exact ih (Nat.max init (f x)) q hmem

private theorem foldl_max_le (l : List Nat) (f : Nat → Nat) (init M : Nat)
    (hinit : init ≤ M) (hall : ∀ q ∈ l, f q ≤ M) :
    l.foldl (fun acc x => Nat.max acc (f x)) init ≤ M := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.max_le.mpr ⟨hinit, hall x (List.mem_cons_self ..)⟩
    · intro q hq; exact hall q (List.mem_cons_of_mem x hq)

/-- Every wire `q < W` has `evalDepthList` bounded above by the width-unbounded `listToffoliDepth W gs`. -/
theorem evalDepthList_le_listToffoliDepth (W : Nat) (gs : List QGate) :
    ∀ q, q < W → evalDepthList gs (fun _ => 0) q ≤ listToffoliDepth W gs := by
  intro q hq
  exact foldl_max_ge_mem (List.range W) (evalDepthList gs (fun _ => 0)) 0 q (List.mem_range.mpr hq)

/-- Specialization bridge: when `c.width ≤ 128`, the width-unbounded `listToffoliDepth` is bounded
    above by the fast depth-7 `BTree`-backed `c.toffoliDepth`. -/
theorem listToffoliDepth_le_toffoliDepth (c : QCircuit) (hWhi : c.width ≤ 128) (hwf : c.wf = true) :
    listToffoliDepth c.width c.prog.toList ≤ c.toffoliDepth := by
  unfold listToffoliDepth
  apply foldl_max_le (List.range c.width) (evalDepthList c.prog.toList (fun _ => 0)) 0 c.toffoliDepth
  · exact Nat.zero_le _
  · intro q hq
    exact evalDepthList_le_toffoliDepth c hWhi hwf q (List.mem_range.mp hq)

/-- **Width-Unbounded Formal AES Multiplicative / Toffoli / Gidney-`AND` Depth Lower Bound**:
    For ANY width `W ≥ 16` (arbitrary unlimited ancillas, NO upper width bound!) and ANY well-formed
    gate list `gs : List QGate` over `{X, CNOT, Toffoli, AND, AND_dg}` satisfying `gidneyValidScalar`
    and computing `aesSbox` on output wires `8..15` (from `packState8 W x 0#8`, hence covering BOTH
    `C1` and `C2`!), **`3 ≤ listToffoliDepth W gs`** (matching `aesGidneyTD3C1` / `aesGidneyTD3C2`). -/
theorem aes_listToffoliDepth_ge_3 (W : Nat) (gs : List QGate)
    (hWlo : 16 ≤ W) (hwf : ∀ g ∈ gs, g.wf W = true)
    (hcorr : ∀ x : BitVec 8,
      gidneyValidScalar W gs (packState8 W x 0#8) ∧
      evalGatesState W gs (packState8 W x 0#8) = packState8 W x (aesSbox x)) :
    3 ≤ listToffoliDepth W gs := by
  have hinit_deg : ∀ q, q < W →
      hasDegAtMost 8 (fun x => (packState8 W x 0#8).getLsbD q) (2 ^ 0) := by
    intro q hq
    have heq : (fun x => (packState8 W x 0#8).getLsbD q) =
        if q < 8 then (fun x => x.getLsbD q) else (fun _ => false) := by
      funext x
      rw [packState8_getLsbD W x 0#8 q hq]
      by_cases h8 : q < 8
      · simp [h8]
      · by_cases h16 : q < 16 <;> simp [h8, h16]
    rw [heq]
    split
    · exact hasDegAtMost_coord 8 q
    · exact hasDegAtMost_const_false 8 1
  have hwire8 :=
    evalGatesState_deg_le_two_pow_depth W 8 gs
      (fun x => packState8 W x 0#8) (fun _ => 0)
      hwf (fun x => (hcorr x).1) hinit_deg 8 (by omega)
  have hle_td : evalDepthList gs (fun _ => 0) 8 ≤ listToffoliDepth W gs :=
    evalDepthList_le_listToffoliDepth W gs 8 (by omega)
  have hdeg_sbox0 : hasDegAtMost 8 (fun x => (aesSbox x).getLsbD 0) (2 ^ listToffoliDepth W gs) := by
    have heq : (fun x => (evalGatesState W gs (packState8 W x 0#8)).getLsbD 8) =
        fun x => (aesSbox x).getLsbD 0 := by
      funext x
      rw [(hcorr x).2, packState8_getLsbD W x (aesSbox x) 8 (by omega)]
      simp
    rw [← heq]
    exact hasDegAtMost_mono 8 _ (Nat.pow_le_pow_right (by omega) hle_td) hwire8
  rcases (aes_alg_degree_eq_7 0 (by omega)).2 with ⟨u, hpop, htrue⟩
  by_cases hge : 3 ≤ listToffoliDepth W gs
  · exact hge
  · exfalso
    have htd_le2 : listToffoliDepth W gs ≤ 2 := by omega
    have hpow_le4 : 2 ^ listToffoliDepth W gs ≤ 4 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) htd_le2) (by decide)
    have hfalse := hdeg_sbox0 u (by omega)
    rw [htrue] at hfalse
    cases hfalse

/-- **Width-Unbounded Formal Dillon (2010) Multiplicative / Toffoli / Gidney-`AND` Depth Lower Bound**:
    For ANY width `W ≥ 12` (arbitrary unlimited ancillas, NO upper width bound!) and ANY well-formed
    gate list `gs : List QGate` over `{X, CNOT, Toffoli, AND, AND_dg}` satisfying `gidneyValidScalar`
    and computing `dillon2010Sbox` on output wires `6..11` (from `packState6 W x 0#6`, hence covering
    BOTH `C1` and `C2`!), **`2 ≤ listToffoliDepth W gs`** (since $2^1 = 2 < 4 = \deg(S_{\mathrm{Dillon}})$). -/
theorem dillon2010_listToffoliDepth_ge_2 (W : Nat) (gs : List QGate)
    (hWlo : 12 ≤ W) (hwf : ∀ g ∈ gs, g.wf W = true)
    (hcorr : ∀ x : BitVec 6,
      gidneyValidScalar W gs (packState6 W x 0#6) ∧
      evalGatesState W gs (packState6 W x 0#6) = packState6 W x (dillon2010Sbox x)) :
    2 ≤ listToffoliDepth W gs := by
  have hinit_deg : ∀ q, q < W →
      hasDegAtMost 6 (fun x => (packState6 W x 0#6).getLsbD q) (2 ^ 0) := by
    intro q hq
    have heq : (fun x => (packState6 W x 0#6).getLsbD q) =
        if q < 6 then (fun x => x.getLsbD q) else (fun _ => false) := by
      funext x
      rw [packState6_getLsbD W x 0#6 q hq]
      by_cases h6 : q < 6
      · simp [h6]
      · by_cases h12 : q < 12 <;> simp [h6, h12]
    rw [heq]
    split
    · exact hasDegAtMost_coord 6 q
    · exact hasDegAtMost_const_false 6 1
  have hwire6 :=
    evalGatesState_deg_le_two_pow_depth W 6 gs
      (fun x => packState6 W x 0#6) (fun _ => 0)
      hwf (fun x => (hcorr x).1) hinit_deg 6 (by omega)
  have hle_td : evalDepthList gs (fun _ => 0) 6 ≤ listToffoliDepth W gs :=
    evalDepthList_le_listToffoliDepth W gs 6 (by omega)
  have hdeg_d0 : hasDegAtMost 6 (fun x => (dillon2010Sbox x).getLsbD 0) (2 ^ listToffoliDepth W gs) := by
    have heq : (fun x => (evalGatesState W gs (packState6 W x 0#6)).getLsbD 6) =
        fun x => (dillon2010Sbox x).getLsbD 0 := by
      funext x
      rw [(hcorr x).2, packState6_getLsbD W x (dillon2010Sbox x) 6 (by omega)]
      simp
    rw [← heq]
    exact hasDegAtMost_mono 6 _ (Nat.pow_le_pow_right (by omega) hle_td) hwire6
  rcases dillon2010_alg_degree_eq_4.2.2 with ⟨u, hpop, htrue⟩
  by_cases hge : 2 ≤ listToffoliDepth W gs
  · exact hge
  · exfalso
    have htd_le1 : listToffoliDepth W gs ≤ 1 := by omega
    have hpow_le2 : 2 ^ listToffoliDepth W gs ≤ 2 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) htd_le1) (by decide)
    have hfalse := hdeg_d0 u (by omega)
    rw [htrue] at hfalse
    cases hfalse

/-- **Fast `BTree`-Specialized AES Depth Lower Bound (`W ≤ 128`)**:
    Immediate corollary of the width-unbounded `aes_listToffoliDepth_ge_3` via
    `listToffoliDepth_le_toffoliDepth` (since `c.toffoliDepth` uses a depth-7 `BTree` for fast
    kernel evaluation on concrete circuits with `c.width ≤ 128`). -/
theorem aes_toffoliDepth_ge_3 (c : QCircuit)
    (hWlo : 16 ≤ c.width) (hWhi : c.width ≤ 128) (hwf : c.wf = true)
    (hcorr : ∀ x : BitVec 8,
      gidneyValidScalar c.width c.prog.toList (packState8 c.width x 0#8) ∧
      evalGatesState c.width c.prog.toList (packState8 c.width x 0#8) =
        packState8 c.width x (aesSbox x)) :
    3 ≤ c.toffoliDepth :=
  Nat.le_trans
    (aes_listToffoliDepth_ge_3 c.width c.prog.toList hWlo
      (QProg.all_toList_lb (QGate.wf c.width) c.prog hwf) hcorr)
    (listToffoliDepth_le_toffoliDepth c hWhi hwf)

/-- **Fast `BTree`-Specialized Dillon (2010) Depth Lower Bound (`W ≤ 128`)**:
    Immediate corollary of the width-unbounded `dillon2010_listToffoliDepth_ge_2` via
    `listToffoliDepth_le_toffoliDepth`. -/
theorem dillon2010_toffoliDepth_ge_2 (c : QCircuit)
    (hWlo : 12 ≤ c.width) (hWhi : c.width ≤ 128) (hwf : c.wf = true)
    (hcorr : ∀ x : BitVec 6,
      gidneyValidScalar c.width c.prog.toList (packState6 c.width x 0#6) ∧
      evalGatesState c.width c.prog.toList (packState6 c.width x 0#6) =
        packState6 c.width x (dillon2010Sbox x)) :
    2 ≤ c.toffoliDepth :=
  Nat.le_trans
    (dillon2010_listToffoliDepth_ge_2 c.width c.prog.toList hWlo
      (QProg.all_toList_lb (QGate.wf c.width) c.prog hwf) hcorr)
    (listToffoliDepth_le_toffoliDepth c hWhi hwf)

end QuantumAES
