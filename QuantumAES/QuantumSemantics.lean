import QuantumAES.QCircuit

/-!
# Full Complex-Amplitude, Relative-Phase & Measurement-Based Quantum Semantics

Pure-kernel Lean 4.37.0 formalization (zero Mathlib, zero `sorry`, zero `native_decide`,
strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`) of exact
complex-amplitude quantum superposition semantics over the dyadic cyclotomic ring
$\mathbb{Z}[\omega][1/2] = \mathbb{Z}[1/\sqrt{2}, i]$ ($\omega = e^{i\pi/4}$, $\omega^4 = -1$).

This module closes the semantic gap between computational-basis permutation reasoning
and full complex-amplitude quantum mechanics with measurements and classical feedforward:
1. Exact cyclotomic ring `Cyc8` ($\mathbb{Z}[\omega]$) and dyadic localization `Dyc`
   ($\mathbb{Z}[\omega][1/2]$), with algebraic ring laws, complex conjugation, and exact
   Hermitian squared modulus `normSq z = z * z.conj`.
2. Exact primitive Clifford+T unitary operators (`applyX`, `applyZ`, `applyS`, `applySdg`,
   `applyT`, `applyTdg`, `applyH`, `applyCNOT`, `applyCZ`) and projective computational-basis
   measurement (`projectQubit`) on arbitrary $W$-qubit quantum state vectors
   `QState W := BitVec W → Dyc`.
3. Exact Clifford+T gadget decompositions proved on **arbitrary $W$-qubit superpositions**:
   - **7-$T$ Clifford+T Toffoli** (`toffoli_cliffordT_exact`): exact zero relative phase error.
   - **Gidney (2018) 4-$T$ `AND`** (`gidney_and_cliffordT_exact`, 3-qubit Fig. 4) and
     **4-qubit $T$-depth-1 parallel Gidney `AND`** (`gidney_and_td1_cliffordT_exact`, 4 parallel
     $T/T^\dagger$ gates in one layer using 1 temporary clean $|0\rangle$ auxiliary qubit).
   - **Gidney (2018) measurement-based `AND†`** (`H(t)` + projective $Z$-measurement $m \in \{0,1\}$
     + exact Born-rule renormalization + classical reset $X(t)^m$ + classical feedforward $CZ(a,b)^m$):
     - **Global Born-Rule Theorem** (`gidney_and_dg_born_prob_half`):
       `totalProb W (gidneyAndDgPreNorm W t m ψ) = Dyc.half * totalProb W ψ` for BOTH $m \in \{0,1\}$
       (exact probability $1/2$ independent of $\psi$, proving zero measurement-induced decoherence).
     - **Exact Post-Measurement Phase-Free State Theorem** (`gidney_and_dg_post_state_exact`):
       exact $+1$ relative phase and clean $|0\rangle$ disentanglement for BOTH outcomes $m \in \{0,1\}$.
4. **Master Circuit-Level Quantum Lifting Theorem** (`evalGatesQuantum_exact`) and
   generic instantiators (`liftAesC1_quantum`, `liftAesC2_quantum`, `liftDillonC1_quantum`,
   `liftDillonC2_quantum`) lifting all 19 verified circuits to full complex-amplitude
   superposition theorems for arbitrary input superpositions and arbitrary measurement outcomes.
-/

namespace QuantumAES

/-! ### Part 1: Exact Cyclotomic Ring $\mathbb{Z}[\omega]$ ($\omega = e^{i\pi/4}$, $\omega^4 = -1$) -/

/-- Element $c_0 + c_1 \omega + c_2 \omega^2 + c_3 \omega^3 \in \mathbb{Z}[\omega]$,
    where $\omega = e^{i\pi/4}$, $\omega^2 = i$, $\omega^4 = -1$, $\sqrt{2} = \omega - \omega^3$. -/
structure Cyc8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Cyc8

def zero : Cyc8 := ⟨0, 0, 0, 0⟩
def one : Cyc8 := ⟨1, 0, 0, 0⟩
def omega : Cyc8 := ⟨0, 1, 0, 0⟩
def omegaInv : Cyc8 := ⟨0, 0, 0, -1⟩
def i : Cyc8 := ⟨0, 0, 1, 0⟩
def sqrt2 : Cyc8 := ⟨0, 1, 0, -1⟩
def ofInt (n : Int) : Cyc8 := ⟨n, 0, 0, 0⟩

def add (a b : Cyc8) : Cyc8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

def neg (a : Cyc8) : Cyc8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

def sub (a b : Cyc8) : Cyc8 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

def scale (k : Int) (a : Cyc8) : Cyc8 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3⟩

def mul (a b : Cyc8) : Cyc8 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c3 - a.c2 * b.c2 - a.c3 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - a.c3 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

/-- Complex conjugation $\overline{\omega^k} = \omega^{-k}$:
    $\overline{c_0 + c_1\omega + c_2\omega^2 + c_3\omega^3} = c_0 - c_3\omega - c_2\omega^2 - c_1\omega^3$. -/
def conj (a : Cyc8) : Cyc8 :=
  ⟨a.c0, -a.c3, -a.c2, -a.c1⟩

instance : Zero Cyc8 := ⟨zero⟩
instance : One Cyc8 := ⟨one⟩
instance : Add Cyc8 := ⟨add⟩
instance : Neg Cyc8 := ⟨neg⟩
instance : Sub Cyc8 := ⟨sub⟩
instance : Mul Cyc8 := ⟨mul⟩

theorem ext {a b : Cyc8} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1)
    (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a; cases b; simp_all

theorem add_comm (a b : Cyc8) : a + b = b + a := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  exact ext (Int.add_comm a0 b0) (Int.add_comm a1 b1) (Int.add_comm a2 b2) (Int.add_comm a3 b3)

theorem add_assoc (a b c : Cyc8) : (a + b) + c = a + (b + c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  exact ext (Int.add_assoc a0 b0 c0) (Int.add_assoc a1 b1 c1)
    (Int.add_assoc a2 b2 c2) (Int.add_assoc a3 b3 c3)

theorem zero_add (a : Cyc8) : 0 + a = a := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.zero_add a0) (Int.zero_add a1) (Int.zero_add a2) (Int.zero_add a3)

theorem add_zero (a : Cyc8) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem add_neg (a : Cyc8) : a + (-a) = 0 := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.add_right_neg a0) (Int.add_right_neg a1)
    (Int.add_right_neg a2) (Int.add_right_neg a3)

theorem neg_neg (a : Cyc8) : -(-a) = a := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.neg_neg a0) (Int.neg_neg a1) (Int.neg_neg a2) (Int.neg_neg a3)

theorem neg_add (a b : Cyc8) : -(a + b) = -a + -b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  exact ext (Int.neg_add) (Int.neg_add) (Int.neg_add) (Int.neg_add)

theorem sub_eq_add_neg (a b : Cyc8) : a - b = a + (-b) := by
  cases a; cases b
  exact ext Int.sub_eq_add_neg Int.sub_eq_add_neg Int.sub_eq_add_neg Int.sub_eq_add_neg

theorem scale_one (a : Cyc8) : scale 1 a = a := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.one_mul a0) (Int.one_mul a1) (Int.one_mul a2) (Int.one_mul a3)

theorem scale_zero_val (k : Int) : scale k 0 = 0 := by
  exact ext (Int.mul_zero k) (Int.mul_zero k) (Int.mul_zero k) (Int.mul_zero k)

theorem scale_mul_assoc (j k : Int) (a : Cyc8) : scale j (scale k a) = scale (j * k) a := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.mul_assoc j k a0).symm (Int.mul_assoc j k a1).symm
    (Int.mul_assoc j k a2).symm (Int.mul_assoc j k a3).symm

theorem scale_add (k : Int) (a b : Cyc8) : scale k (a + b) = scale k a + scale k b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  exact ext (Int.mul_add k a0 b0) (Int.mul_add k a1 b1)
    (Int.mul_add k a2 b2) (Int.mul_add k a3 b3)

theorem scale_neg (k : Int) (a : Cyc8) : scale k (-a) = -(scale k a) := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext (Int.mul_neg k a0) (Int.mul_neg k a1) (Int.mul_neg k a2) (Int.mul_neg k a3)

theorem scale_conj (k : Int) (a : Cyc8) : conj (scale k a) = scale k (conj a) := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext rfl (Int.mul_neg k a3).symm (Int.mul_neg k a2).symm (Int.mul_neg k a1).symm

theorem scale_mul_left (k : Int) (a b : Cyc8) : scale k a * b = scale k (a * b) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  apply ext
  · change (k * a0) * b0 - (k * a1) * b3 - (k * a2) * b2 - (k * a3) * b1 =
           k * (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1)
    grind
  · change (k * a0) * b1 + (k * a1) * b0 - (k * a2) * b3 - (k * a3) * b2 =
           k * (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2)
    grind
  · change (k * a0) * b2 + (k * a1) * b1 + (k * a2) * b0 - (k * a3) * b3 =
           k * (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3)
    grind
  · change (k * a0) * b3 + (k * a1) * b2 + (k * a2) * b1 + (k * a3) * b0 =
           k * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
    grind

theorem scale_mul_right (k : Int) (a b : Cyc8) : a * scale k b = scale k (a * b) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  apply ext
  · change a0 * (k * b0) - a1 * (k * b3) - a2 * (k * b2) - a3 * (k * b1) =
           k * (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1)
    grind
  · change a0 * (k * b1) + a1 * (k * b0) - a2 * (k * b3) - a3 * (k * b2) =
           k * (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2)
    grind
  · change a0 * (k * b2) + a1 * (k * b1) + a2 * (k * b0) - a3 * (k * b3) =
           k * (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3)
    grind
  · change a0 * (k * b3) + a1 * (k * b2) + a2 * (k * b1) + a3 * (k * b0) =
           k * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0)
    grind

theorem scale_inj {k : Int} (hk : k ≠ 0) {a b : Cyc8} (h : scale k a = scale k b) : a = b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  simp only [scale, mk.injEq] at h
  exact ext (Int.eq_of_mul_eq_mul_left hk h.1)
    (Int.eq_of_mul_eq_mul_left hk h.2.1)
    (Int.eq_of_mul_eq_mul_left hk h.2.2.1)
    (Int.eq_of_mul_eq_mul_left hk h.2.2.2)

theorem mul_comm (a b : Cyc8) : a * b = b * a := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  apply ext
  · change a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1 = b0 * a0 - b1 * a3 - b2 * a2 - b3 * a1; grind
  · change a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2 = b0 * a1 + b1 * a0 - b2 * a3 - b3 * a2; grind
  · change a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3 = b0 * a2 + b1 * a1 + b2 * a0 - b3 * a3; grind
  · change a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 = b0 * a3 + b1 * a2 + b2 * a1 + b3 * a0; grind

theorem mul_add (a b c : Cyc8) : a * (b + c) = a * b + a * c := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  apply ext
  · change a0 * (b0 + c0) - a1 * (b3 + c3) - a2 * (b2 + c2) - a3 * (b1 + c1) =
      (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1) + (a0 * c0 - a1 * c3 - a2 * c2 - a3 * c1); grind
  · change a0 * (b1 + c1) + a1 * (b0 + c0) - a2 * (b3 + c3) - a3 * (b2 + c2) =
      (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) + (a0 * c1 + a1 * c0 - a2 * c3 - a3 * c2); grind
  · change a0 * (b2 + c2) + a1 * (b1 + c1) + a2 * (b0 + c0) - a3 * (b3 + c3) =
      (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) + (a0 * c2 + a1 * c1 + a2 * c0 - a3 * c3); grind
  · change a0 * (b3 + c3) + a1 * (b2 + c2) + a2 * (b1 + c1) + a3 * (b0 + c0) =
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + (a0 * c3 + a1 * c2 + a2 * c1 + a3 * c0); grind

theorem add_mul (a b c : Cyc8) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_assoc (a b c : Cyc8) : (a * b) * c = a * (b * c) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  cases c with | mk c0 c1 c2 c3 =>
  apply ext
  · change (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1) * c0 -
      (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) * c3 -
      (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) * c2 -
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * c1 =
      a0 * (b0 * c0 - b1 * c3 - b2 * c2 - b3 * c1) -
      a1 * (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0) -
      a2 * (b0 * c2 + b1 * c1 + b2 * c0 - b3 * c3) -
      a3 * (b0 * c1 + b1 * c0 - b2 * c3 - b3 * c2); grind
  · change (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1) * c1 +
      (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) * c0 -
      (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) * c3 -
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * c2 =
      a0 * (b0 * c1 + b1 * c0 - b2 * c3 - b3 * c2) +
      a1 * (b0 * c0 - b1 * c3 - b2 * c2 - b3 * c1) -
      a2 * (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0) -
      a3 * (b0 * c2 + b1 * c1 + b2 * c0 - b3 * c3); grind
  · change (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1) * c2 +
      (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) * c1 +
      (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) * c0 -
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * c3 =
      a0 * (b0 * c2 + b1 * c1 + b2 * c0 - b3 * c3) +
      a1 * (b0 * c1 + b1 * c0 - b2 * c3 - b3 * c2) +
      a2 * (b0 * c0 - b1 * c3 - b2 * c2 - b3 * c1) -
      a3 * (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0); grind
  · change (a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1) * c3 +
      (a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) * c2 +
      (a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) * c1 +
      (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) * c0 =
      a0 * (b0 * c3 + b1 * c2 + b2 * c1 + b3 * c0) +
      a1 * (b0 * c2 + b1 * c1 + b2 * c0 - b3 * c3) +
      a2 * (b0 * c1 + b1 * c0 - b2 * c3 - b3 * c2) +
      a3 * (b0 * c0 - b1 * c3 - b2 * c2 - b3 * c1); grind

theorem one_mul (a : Cyc8) : 1 * a = a := by
  cases a with | mk a0 a1 a2 a3 =>
  apply ext
  · change 1 * a0 - 0 * a3 - 0 * a2 - 0 * a1 = a0; omega
  · change 1 * a1 + 0 * a0 - 0 * a3 - 0 * a2 = a1; omega
  · change 1 * a2 + 0 * a1 + 0 * a0 - 0 * a3 = a2; omega
  · change 1 * a3 + 0 * a2 + 0 * a1 + 0 * a0 = a3; omega

theorem mul_one (a : Cyc8) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Cyc8) : 0 * a = 0 := by
  cases a with | mk a0 a1 a2 a3 =>
  apply ext
  · change 0 * a0 - 0 * a3 - 0 * a2 - 0 * a1 = 0; omega
  · change 0 * a1 + 0 * a0 - 0 * a3 - 0 * a2 = 0; omega
  · change 0 * a2 + 0 * a1 + 0 * a0 - 0 * a3 = 0; omega
  · change 0 * a3 + 0 * a2 + 0 * a1 + 0 * a0 = 0; omega

theorem mul_zero (a : Cyc8) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (a b : Cyc8) : (-a) * b = -(a * b) := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  apply ext
  · change (-a0) * b0 - (-a1) * b3 - (-a2) * b2 - (-a3) * b1 =
           -(a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1); grind
  · change (-a0) * b1 + (-a1) * b0 - (-a2) * b3 - (-a3) * b2 =
           -(a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2); grind
  · change (-a0) * b2 + (-a1) * b1 + (-a2) * b0 - (-a3) * b3 =
           -(a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3); grind
  · change (-a0) * b3 + (-a1) * b2 + (-a2) * b1 + (-a3) * b0 =
           -(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0); grind

theorem mul_neg (a b : Cyc8) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem conj_conj (a : Cyc8) : conj (conj a) = a := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext rfl (Int.neg_neg a1) (Int.neg_neg a2) (Int.neg_neg a3)

theorem conj_add (a b : Cyc8) : conj (a + b) = conj a + conj b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  exact ext rfl (Int.neg_add) (Int.neg_add) (Int.neg_add)

theorem conj_neg (a : Cyc8) : conj (-a) = -(conj a) := by
  cases a with | mk a0 a1 a2 a3 =>
  exact ext rfl rfl rfl rfl

theorem conj_mul (a b : Cyc8) : conj (a * b) = conj a * conj b := by
  cases a with | mk a0 a1 a2 a3 =>
  cases b with | mk b0 b1 b2 b3 =>
  apply ext
  · change a0 * b0 - a1 * b3 - a2 * b2 - a3 * b1 =
           a0 * b0 - (-a3) * (-b1) - (-a2) * (-b2) - (-a1) * (-b3); grind
  · change -(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) =
           a0 * (-b3) + (-a3) * b0 - (-a2) * (-b1) - (-a1) * (-b2); grind
  · change -(a0 * b2 + a1 * b1 + a2 * b0 - a3 * b3) =
           a0 * (-b2) + (-a3) * (-b3) + (-a2) * b0 - (-a1) * (-b1); grind
  · change -(a0 * b1 + a1 * b0 - a2 * b3 - a3 * b2) =
           a0 * (-b1) + (-a3) * (-b2) + (-a2) * (-b3) + (-a1) * b0; grind

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.natCast_nonneg (n * n)
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = Int.ofNat ((n + 1) * (n + 1)) := by
      change (-(n + 1 : Int)) * (-(n + 1 : Int)) = _; grind
    rw [this]; exact Int.natCast_nonneg _

theorem mul_conj_c0 (a : Cyc8) :
    (a * conj a).c0 = a.c0 * a.c0 + a.c1 * a.c1 + a.c2 * a.c2 + a.c3 * a.c3 := by
  cases a with | mk a0 a1 a2 a3 =>
  change a0 * a0 - a1 * (-a1) - a2 * (-a2) - a3 * (-a3) =
         a0 * a0 + a1 * a1 + a2 * a2 + a3 * a3
  grind

theorem mul_conj_eq_zero_iff (a : Cyc8) : a * conj a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hc0 : (a * conj a).c0 = 0 := congrArg Cyc8.c0 h
    rw [mul_conj_c0] at hc0
    have s0 := int_mul_self_nonneg a.c0
    have s1 := int_mul_self_nonneg a.c1
    have s2 := int_mul_self_nonneg a.c2
    have s3 := int_mul_self_nonneg a.c3
    have h0 : a.c0 * a.c0 = 0 := by omega
    have h1 : a.c1 * a.c1 = 0 := by omega
    have h2 : a.c2 * a.c2 = 0 := by omega
    have h3 : a.c3 * a.c3 = 0 := by omega
    have z0 : a.c0 = 0 := by rcases Int.mul_eq_zero.mp h0 with h | h <;> exact h
    have z1 : a.c1 = 0 := by rcases Int.mul_eq_zero.mp h1 with h | h <;> exact h
    have z2 : a.c2 = 0 := by rcases Int.mul_eq_zero.mp h2 with h | h <;> exact h
    have z3 : a.c3 = 0 := by rcases Int.mul_eq_zero.mp h3 with h | h <;> exact h
    exact ext z0 z1 z2 z3
  · intro h; subst h; exact zero_mul _

theorem omega_pow_four : omega * omega * omega * omega = -1 := rfl
theorem omega_mul_omegaInv : omega * omegaInv = 1 := rfl
theorem i_sq : i * i = -1 := rfl
theorem sqrt2_sq : sqrt2 * sqrt2 = ofInt 2 := rfl
theorem conj_sqrt2 : conj sqrt2 = sqrt2 := rfl

end Cyc8

/-! ### Part 2: Exact Dyadic Cyclotomic Ring `Dyc` ($\mathbb{Z}[\omega][1/2] = \mathbb{Z}[1/\sqrt{2}, i]$) -/

/-- Raw fraction `val / 2^exp` in $\mathbb{Z}[\omega][1/2]$. -/
structure DycRaw where
  val : Cyc8
  exp : Nat

private def pow2Int (k : Nat) : Int := Int.ofNat (2 ^ k)

private theorem pow2Int_ne_zero (k : Nat) : pow2Int k ≠ 0 := by
  unfold pow2Int
  have h : 0 < 2 ^ k := Nat.pow_pos (by omega)
  intro hc
  have : 2 ^ k = 0 := Int.ofNat.inj hc
  omega

private theorem pow2Int_add (k m : Nat) : pow2Int (k + m) = pow2Int k * pow2Int m := by
  unfold pow2Int
  rw [Nat.pow_add]
  rfl

private def dycRel (x y : DycRaw) : Prop :=
  Cyc8.scale (pow2Int y.exp) x.val = Cyc8.scale (pow2Int x.exp) y.val

private theorem dycRel_refl (x : DycRaw) : dycRel x x := rfl

private theorem dycRel_symm {x y : DycRaw} (h : dycRel x y) : dycRel y x := h.symm

private theorem dycRel_trans {x y z : DycRaw} (hxy : dycRel x y) (hyz : dycRel y z) :
    dycRel x z := by
  unfold dycRel at hxy hyz ⊢
  apply Cyc8.scale_inj (pow2Int_ne_zero y.exp)
  calc Cyc8.scale (pow2Int y.exp) (Cyc8.scale (pow2Int z.exp) x.val)
      = Cyc8.scale (pow2Int z.exp) (Cyc8.scale (pow2Int y.exp) x.val) := by
          rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, Int.mul_comm]
    _ = Cyc8.scale (pow2Int z.exp) (Cyc8.scale (pow2Int x.exp) y.val) := by rw [hxy]
    _ = Cyc8.scale (pow2Int x.exp) (Cyc8.scale (pow2Int z.exp) y.val) := by
          rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, Int.mul_comm]
    _ = Cyc8.scale (pow2Int x.exp) (Cyc8.scale (pow2Int y.exp) z.val) := by rw [hyz]
    _ = Cyc8.scale (pow2Int y.exp) (Cyc8.scale (pow2Int x.exp) z.val) := by
          rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, Int.mul_comm]

instance dycSetoid : Setoid DycRaw where
  r := dycRel
  iseqv := ⟨dycRel_refl, dycRel_symm, dycRel_trans⟩

/-- Exact dyadic cyclotomic ring $\mathbb{Z}[\omega][1/2] = \mathbb{Z}[1/\sqrt{2}, i]$. -/
abbrev Dyc : Type := Quotient dycSetoid

namespace Dyc

def mk (v : Cyc8) (k : Nat) : Dyc := Quotient.mk dycSetoid ⟨v, k⟩

def zero : Dyc := mk 0 0
def one : Dyc := mk 1 0
def half : Dyc := mk 1 1
def omega : Dyc := mk Cyc8.omega 0
def omegaInv : Dyc := mk Cyc8.omegaInv 0
def i : Dyc := mk Cyc8.i 0
def sqrt2 : Dyc := mk Cyc8.sqrt2 0
def invSqrt2 : Dyc := mk Cyc8.sqrt2 1

def add : Dyc → Dyc → Dyc :=
  Quotient.lift₂
    (fun x y => mk (Cyc8.scale (pow2Int y.exp) x.val + Cyc8.scale (pow2Int x.exp) y.val) (x.exp + y.exp))
    (fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change Cyc8.scale (pow2Int (x2.exp + y2.exp)) _ = Cyc8.scale (pow2Int (x1.exp + y1.exp)) _
      change Cyc8.scale (pow2Int x2.exp) x1.val = Cyc8.scale (pow2Int x1.exp) x2.val at hx
      change Cyc8.scale (pow2Int y2.exp) y1.val = Cyc8.scale (pow2Int y1.exp) y2.val at hy
      rw [Cyc8.scale_add, Cyc8.scale_add, pow2Int_add, pow2Int_add]
      congr 1
      · calc Cyc8.scale (pow2Int x2.exp * pow2Int y2.exp) (Cyc8.scale (pow2Int y1.exp) x1.val)
            = Cyc8.scale (pow2Int y1.exp * pow2Int y2.exp) (Cyc8.scale (pow2Int x2.exp) x1.val) := by
                rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc]; congr 1; grind
          _ = Cyc8.scale (pow2Int y1.exp * pow2Int y2.exp) (Cyc8.scale (pow2Int x1.exp) x2.val) := by rw [hx]
          _ = Cyc8.scale (pow2Int x1.exp * pow2Int y1.exp) (Cyc8.scale (pow2Int y2.exp) x2.val) := by
                rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc]; congr 1; grind
      · calc Cyc8.scale (pow2Int x2.exp * pow2Int y2.exp) (Cyc8.scale (pow2Int x1.exp) y1.val)
            = Cyc8.scale (pow2Int x1.exp * pow2Int x2.exp) (Cyc8.scale (pow2Int y2.exp) y1.val) := by
                rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc]; congr 1; grind
          _ = Cyc8.scale (pow2Int x1.exp * pow2Int x2.exp) (Cyc8.scale (pow2Int y1.exp) y2.val) := by rw [hy]
          _ = Cyc8.scale (pow2Int x1.exp * pow2Int y1.exp) (Cyc8.scale (pow2Int x2.exp) y2.val) := by
                rw [Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc]; congr 1; grind)

def neg : Dyc → Dyc :=
  Quotient.lift (fun x => mk (-x.val) x.exp) (fun x1 x2 hx => by
    apply Quotient.sound
    change Cyc8.scale (pow2Int x2.exp) (-x1.val) = Cyc8.scale (pow2Int x1.exp) (-x2.val)
    rw [Cyc8.scale_neg, Cyc8.scale_neg, hx])

def sub (a b : Dyc) : Dyc := add a (neg b)

def mul : Dyc → Dyc → Dyc :=
  Quotient.lift₂
    (fun x y => mk (x.val * y.val) (x.exp + y.exp))
    (fun x1 y1 x2 y2 hx hy => by
      apply Quotient.sound
      change Cyc8.scale (pow2Int (x2.exp + y2.exp)) (x1.val * y1.val) =
             Cyc8.scale (pow2Int (x1.exp + y1.exp)) (x2.val * y2.val)
      change Cyc8.scale (pow2Int x2.exp) x1.val = Cyc8.scale (pow2Int x1.exp) x2.val at hx
      change Cyc8.scale (pow2Int y2.exp) y1.val = Cyc8.scale (pow2Int y1.exp) y2.val at hy
      rw [pow2Int_add, pow2Int_add, ← Cyc8.scale_mul_assoc, ← Cyc8.scale_mul_assoc,
          ← Cyc8.scale_mul_right, ← Cyc8.scale_mul_left, hx, hy,
          Cyc8.scale_mul_left, Cyc8.scale_mul_right])

def conj : Dyc → Dyc :=
  Quotient.lift (fun x => mk (Cyc8.conj x.val) x.exp) (fun x1 x2 hx => by
    apply Quotient.sound
    change Cyc8.scale (pow2Int x2.exp) (Cyc8.conj x1.val) = Cyc8.scale (pow2Int x1.exp) (Cyc8.conj x2.val)
    rw [← Cyc8.scale_conj, ← Cyc8.scale_conj, hx])

instance : Zero Dyc := ⟨zero⟩
instance : One Dyc := ⟨one⟩
instance : Add Dyc := ⟨add⟩
instance : Neg Dyc := ⟨neg⟩
instance : Sub Dyc := ⟨sub⟩
instance : Mul Dyc := ⟨mul⟩

/-- Exact Hermitian squared modulus $|z|^2 = z \cdot \bar{z} \in \mathbb{Z}[\sqrt{2}][1/2] \subset \mathbb{R}_{\ge 0}$. -/
def normSq (z : Dyc) : Dyc := z * conj z

theorem add_comm (a b : Dyc) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (y.exp + x.exp)) _ = Cyc8.scale (pow2Int (x.exp + y.exp)) _
  rw [Nat.add_comm y.exp x.exp, Cyc8.add_comm]

theorem add_assoc (a b c : Dyc) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + (y.exp + z.exp))) _ =
         Cyc8.scale (pow2Int (x.exp + y.exp + z.exp)) _
  rw [Nat.add_assoc x.exp y.exp z.exp]
  congr 1
  rw [Cyc8.scale_add, Cyc8.scale_add, Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc,
      Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, pow2Int_add, pow2Int_add, Cyc8.add_assoc]
  rw [Int.mul_comm (pow2Int z.exp) (pow2Int x.exp), Int.mul_comm (pow2Int z.exp) (pow2Int y.exp)]

theorem zero_add (a : Dyc) : 0 + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int x.exp) (Cyc8.scale (pow2Int x.exp) 0 + Cyc8.scale (pow2Int 0) x.val) =
         Cyc8.scale (pow2Int (0 + x.exp)) x.val
  rw [Cyc8.scale_zero_val, Cyc8.zero_add, show pow2Int 0 = 1 from rfl, Cyc8.scale_one, Nat.zero_add]

theorem add_zero (a : Dyc) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg (a : Dyc) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int 0) (Cyc8.scale (pow2Int x.exp) x.val + Cyc8.scale (pow2Int x.exp) (-x.val)) =
         Cyc8.scale (pow2Int (x.exp + x.exp)) 0
  rw [Cyc8.scale_neg, Cyc8.add_neg, Cyc8.scale_zero_val, Cyc8.scale_zero_val]

theorem neg_add (a : Dyc) : (-a) + a = 0 := by rw [add_comm, add_neg]

theorem sub_eq_add_neg (a b : Dyc) : a - b = a + (-b) := rfl

theorem neg_neg (a : Dyc) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int x.exp) (- -x.val) = Cyc8.scale (pow2Int x.exp) x.val
  rw [Cyc8.neg_neg]

theorem neg_zero : -(0 : Dyc) = 0 := by
  apply Quotient.sound; rfl

theorem mul_comm (a b : Dyc) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (y.exp + x.exp)) (x.val * y.val) =
         Cyc8.scale (pow2Int (x.exp + y.exp)) (y.val * x.val)
  rw [Nat.add_comm y.exp x.exp, Cyc8.mul_comm]

theorem mul_assoc (a b c : Dyc) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + (y.exp + z.exp))) ((x.val * y.val) * z.val) =
         Cyc8.scale (pow2Int (x.exp + y.exp + z.exp)) (x.val * (y.val * z.val))
  rw [Nat.add_assoc, Cyc8.mul_assoc]

theorem one_mul (a : Dyc) : 1 * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int x.exp) (1 * x.val) = Cyc8.scale (pow2Int (0 + x.exp)) x.val
  rw [Cyc8.one_mul, Nat.zero_add]

theorem mul_one (a : Dyc) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Dyc) : 0 * a = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int 0) (0 * x.val) = Cyc8.scale (pow2Int (0 + x.exp)) 0
  rw [Cyc8.zero_mul, Cyc8.scale_zero_val, Cyc8.scale_zero_val]

theorem mul_zero (a : Dyc) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem neg_mul (a b : Dyc) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + y.exp)) ((-x.val) * y.val) =
         Cyc8.scale (pow2Int (x.exp + y.exp)) (-(x.val * y.val))
  rw [Cyc8.neg_mul]

theorem mul_neg (a b : Dyc) : a * (-b) = -(a * b) := by rw [mul_comm, neg_mul, mul_comm]

theorem mul_add (a b c : Dyc) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + y.exp + (x.exp + z.exp)))
           (x.val * (Cyc8.scale (pow2Int z.exp) y.val + Cyc8.scale (pow2Int y.exp) z.val)) =
         Cyc8.scale (pow2Int (x.exp + (y.exp + z.exp)))
           (Cyc8.scale (pow2Int (x.exp + z.exp)) (x.val * y.val) +
            Cyc8.scale (pow2Int (x.exp + y.exp)) (x.val * z.val))
  rw [Cyc8.mul_add, Cyc8.scale_add, Cyc8.scale_add, Cyc8.scale_mul_right, Cyc8.scale_mul_right,
      Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc, Cyc8.scale_mul_assoc]
  congr 1
  · congr 1
    rw [← pow2Int_add, ← pow2Int_add]; congr 1; omega
  · congr 1
    rw [← pow2Int_add, ← pow2Int_add]; congr 1; omega

theorem add_mul (a b c : Dyc) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : Dyc) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, sub_eq_add_neg]

theorem neg_add_distrib (a b : Dyc) : -(a + b) = -a + -b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + y.exp))
           (-(Cyc8.scale (pow2Int y.exp) x.val + Cyc8.scale (pow2Int x.exp) y.val)) =
         Cyc8.scale (pow2Int (x.exp + y.exp))
           (Cyc8.scale (pow2Int y.exp) (-x.val) + Cyc8.scale (pow2Int x.exp) (-y.val))
  rw [Cyc8.neg_add, Cyc8.scale_neg, Cyc8.scale_neg]

theorem conj_conj (a : Dyc) : conj (conj a) = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int x.exp) (Cyc8.conj (Cyc8.conj x.val)) = Cyc8.scale (pow2Int x.exp) x.val
  rw [Cyc8.conj_conj]

theorem conj_add (a b : Dyc) : conj (a + b) = conj a + conj b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + y.exp))
           (Cyc8.conj (Cyc8.scale (pow2Int y.exp) x.val + Cyc8.scale (pow2Int x.exp) y.val)) =
         Cyc8.scale (pow2Int (x.exp + y.exp))
           (Cyc8.scale (pow2Int y.exp) (Cyc8.conj x.val) + Cyc8.scale (pow2Int x.exp) (Cyc8.conj y.val))
  rw [Cyc8.conj_add, Cyc8.scale_conj, Cyc8.scale_conj]

theorem conj_neg (a : Dyc) : conj (-a) = -(conj a) := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int x.exp) (Cyc8.conj (-x.val)) = Cyc8.scale (pow2Int x.exp) (-(Cyc8.conj x.val))
  rw [Cyc8.conj_neg]

theorem conj_mul (a b : Dyc) : conj (a * b) = conj a * conj b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change Cyc8.scale (pow2Int (x.exp + y.exp)) (Cyc8.conj (x.val * y.val)) =
         Cyc8.scale (pow2Int (x.exp + y.exp)) (Cyc8.conj x.val * Cyc8.conj y.val)
  rw [Cyc8.conj_mul]

/-- Fundamental cyclotomic & dyadic constants verified in `Dyc`. -/
theorem omega_pow_four : omega * omega * omega * omega = -1 := by
  apply Quotient.sound; rfl

theorem omega_mul_omegaInv : omega * omegaInv = 1 := by
  apply Quotient.sound; rfl

theorem omegaInv_mul_omega : omegaInv * omega = 1 := by
  rw [mul_comm, omega_mul_omegaInv]

theorem omega_sq : omega * omega = i := by
  apply Quotient.sound; rfl

theorem omegaInv_sq : omegaInv * omegaInv = -i := by
  apply Quotient.sound; rfl

theorem i_sq : i * i = -1 := by
  apply Quotient.sound; rfl

theorem i_mul_neg_i : i * (-i) = 1 := by
  rw [mul_neg, i_sq, neg_neg]

theorem invSqrt2_mul_invSqrt2 : invSqrt2 * invSqrt2 = half := by
  apply Quotient.sound; rfl

theorem sqrt2_mul_invSqrt2 : sqrt2 * invSqrt2 = 1 := by
  apply Quotient.sound; rfl

theorem invSqrt2_mul_sqrt2 : invSqrt2 * sqrt2 = 1 := by
  rw [mul_comm, sqrt2_mul_invSqrt2]

theorem half_add_half : half + half = 1 := by
  apply Quotient.sound; rfl

theorem conj_invSqrt2 : conj invSqrt2 = invSqrt2 := by
  apply Quotient.sound; rfl

theorem normSq_mul (a b : Dyc) : normSq (a * b) = normSq a * normSq b := by
  unfold normSq
  rw [conj_mul, mul_assoc, ← mul_assoc b, mul_comm b (conj a), mul_assoc, ← mul_assoc]

theorem normSq_neg (a : Dyc) : normSq (-a) = normSq a := by
  unfold normSq; rw [conj_neg, neg_mul, mul_neg, neg_neg]

theorem normSq_zero : normSq 0 = 0 := by
  unfold normSq; rw [zero_mul]

theorem normSq_invSqrt2 : normSq invSqrt2 = half := by
  unfold normSq; rw [conj_invSqrt2, invSqrt2_mul_invSqrt2]

theorem normSq_real (a : Dyc) : conj (normSq a) = normSq a := by
  unfold normSq; rw [conj_mul, conj_conj, mul_comm]

theorem normSq_eq_zero_iff (a : Dyc) : normSq a = 0 ↔ a = 0 := by
  induction a using Quotient.ind with | _ x =>
  constructor
  · intro h
    have hrel := Quotient.exact h
    change Cyc8.scale (pow2Int 0) (x.val * Cyc8.conj x.val) = Cyc8.scale (pow2Int (x.exp + x.exp)) 0 at hrel
    rw [show pow2Int 0 = 1 from rfl, Cyc8.scale_one, Cyc8.scale_zero_val] at hrel
    have hx0 : x.val = 0 := (Cyc8.mul_conj_eq_zero_iff x.val).mp hrel
    apply Quotient.sound
    change Cyc8.scale (pow2Int 0) x.val = Cyc8.scale (pow2Int x.exp) 0
    rw [hx0, Cyc8.scale_zero_val, Cyc8.scale_zero_val]
  · intro h
    have hrel := Quotient.exact h
    change Cyc8.scale (pow2Int 0) x.val = Cyc8.scale (pow2Int x.exp) 0 at hrel
    rw [show pow2Int 0 = 1 from rfl, Cyc8.scale_one, Cyc8.scale_zero_val] at hrel
    apply Quotient.sound
    change Cyc8.scale (pow2Int 0) (x.val * Cyc8.conj x.val) = Cyc8.scale (pow2Int (x.exp + x.exp)) 0
    rw [hrel, Cyc8.zero_mul, Cyc8.scale_zero_val, Cyc8.scale_zero_val]

theorem half_mul_add_self (a : Dyc) : half * (a + a) = a := by
  rw [mul_add, ← add_mul, half_add_half, one_mul]

end Dyc

/-! ### Part 3: Bit-Vector Toggle Algebra & Primitive Clifford+T Quantum Operators -/

theorem toggleBit_self (W : Nat) (s : BitVec W) (t : Nat) :
    toggleBit W (toggleBit W s t) t = s := by
  unfold toggleBit
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem toggleBit_comm (W : Nat) (s : BitVec W) (i j : Nat) :
    toggleBit W (toggleBit W s i) j = toggleBit W (toggleBit W s j) i := by
  unfold toggleBit
  rw [BitVec.xor_assoc, BitVec.xor_comm (BitVec.ofNat W (1 <<< i)), ← BitVec.xor_assoc]

theorem toggleBit_getLsbD_self (W : Nat) (s : BitVec W) (t : Nat) (ht : t < W) :
    (toggleBit W s t).getLsbD t = !s.getLsbD t := by
  rw [toggleBit_getLsbD W s t t ht]; simp

theorem toggleBit_getLsbD_ne (W : Nat) (s : BitVec W) (t i : Nat) (hi : i < W) (hne : i ≠ t) :
    (toggleBit W s t).getLsbD i = s.getLsbD i := by
  rw [toggleBit_getLsbD W s t i hi]; simp [hne]

/-- Exact $W$-qubit quantum state vector with complex amplitudes in $\mathbb{Z}[\omega][1/2]$. -/
abbrev QState (W : Nat) : Type := BitVec W → Dyc

/-- Support predicate: `ψ` vanishes on every computational basis state violating `P`. -/
def SupportedOn (W : Nat) (P : BitVec W → Prop) (ψ : QState W) : Prop :=
  ∀ s : BitVec W, ψ s ≠ 0 → P s

/-- Exact single-qubit Pauli-$X$ unitary on qubit `t`. -/
def applyX (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => ψ (toggleBit W s t)

/-- Exact single-qubit Pauli-$Z$ unitary on qubit `t`. -/
def applyZ (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t then -ψ s else ψ s

/-- Exact single-qubit phase gate $S = \mathrm{diag}(1, i)$ on qubit `t`. -/
def applyS (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t then Dyc.i * ψ s else ψ s

/-- Exact single-qubit adjoint phase gate $S^\dagger = \mathrm{diag}(1, -i)$ on qubit `t`. -/
def applySdg (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t then (-Dyc.i) * ψ s else ψ s

/-- Exact single-qubit $T = \mathrm{diag}(1, e^{i\pi/4})$ gate on qubit `t`. -/
def applyT (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t then Dyc.omega * ψ s else ψ s

/-- Exact single-qubit $T^\dagger = \mathrm{diag}(1, e^{-i\pi/4})$ gate on qubit `t`. -/
def applyTdg (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t then Dyc.omegaInv * ψ s else ψ s

/-- Exact single-qubit Hadamard gate $H = \frac{1}{\sqrt{2}}\begin{pmatrix}1 & 1 \\ 1 & -1\end{pmatrix}$ on qubit `t`. -/
def applyH (W : Nat) (t : Nat) (ψ : QState W) : QState W :=
  fun s =>
    if s.getLsbD t then Dyc.invSqrt2 * (ψ (toggleBit W s t) - ψ s)
    else Dyc.invSqrt2 * (ψ s + ψ (toggleBit W s t))

/-- Exact two-qubit $\mathrm{CNOT}(c, t)$ unitary. -/
def applyCNOT (W : Nat) (c t : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD c then ψ (toggleBit W s t) else ψ s

/-- Exact two-qubit controlled-$Z$ unitary $\mathrm{CZ}(a, b)$. -/
def applyCZ (W : Nat) (a b : Nat) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD a && s.getLsbD b then -ψ s else ψ s

/-- Exact projective computational-basis measurement on qubit `t` with outcome `m : Bool`
    (unnormalized post-measurement state $\Pi_{t,m}\ket{\psi}$). -/
def projectQubit (W : Nat) (t : Nat) (m : Bool) (ψ : QState W) : QState W :=
  fun s => if s.getLsbD t == m then ψ s else 0

/-- Scalar multiplication of a quantum state vector. -/
def scaleState (W : Nat) (c : Dyc) (ψ : QState W) : QState W :=
  fun s => c * ψ s

/-! #### Exact Unitarity / Involutivity Laws of Primitive Clifford+T Gates -/

theorem applyX_applyX (W t : Nat) (ψ : QState W) :
    applyX W t (applyX W t ψ) = ψ := by
  funext s; simp [applyX, toggleBit_self]

theorem applyZ_applyZ (W t : Nat) (ψ : QState W) :
    applyZ W t (applyZ W t ψ) = ψ := by
  funext s; simp only [applyZ]; cases s.getLsbD t <;> simp [Dyc.neg_neg]

theorem applyS_applySdg (W t : Nat) (ψ : QState W) :
    applyS W t (applySdg W t ψ) = ψ := by
  funext s; simp only [applyS, applySdg]
  cases s.getLsbD t
  · rfl
  · simp [← Dyc.mul_assoc, Dyc.i_mul_neg_i, Dyc.one_mul]

theorem applyT_applyTdg (W t : Nat) (ψ : QState W) :
    applyT W t (applyTdg W t ψ) = ψ := by
  funext s; simp only [applyT, applyTdg]
  cases s.getLsbD t
  · rfl
  · simp [← Dyc.mul_assoc, Dyc.omega_mul_omegaInv, Dyc.one_mul]

theorem applyCNOT_applyCNOT (W c t : Nat) (hc : c < W) (hct : c ≠ t) (ψ : QState W) :
    applyCNOT W c t (applyCNOT W c t ψ) = ψ := by
  funext s; simp only [applyCNOT]
  cases h : s.getLsbD c
  · simp
  · simp [toggleBit_getLsbD_ne W s t c hc hct, h, toggleBit_self]

theorem applyCZ_applyCZ (W a b : Nat) (ψ : QState W) :
    applyCZ W a b (applyCZ W a b ψ) = ψ := by
  funext s; simp only [applyCZ]
  cases (s.getLsbD a && s.getLsbD b) <;> simp [Dyc.neg_neg]

theorem applyH_applyH (W t : Nat) (ht : t < W) (ψ : QState W) :
    applyH W t (applyH W t ψ) = ψ := by
  funext s
  simp only [applyH, toggleBit_getLsbD_self W s t ht, toggleBit_self]
  cases s.getLsbD t
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2]
    rw [Dyc.sub_eq_add_neg, Dyc.add_assoc (ψ s), ← Dyc.add_assoc (ψ (toggleBit W s t)),
        Dyc.add_comm (ψ (toggleBit W s t)) (ψ s), Dyc.add_assoc (ψ s), Dyc.add_neg,
        Dyc.add_zero, Dyc.half_mul_add_self]
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [← Dyc.mul_sub, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2]
    rw [Dyc.sub_eq_add_neg, Dyc.sub_eq_add_neg, Dyc.neg_add_distrib, Dyc.neg_neg]
    rw [Dyc.add_comm (ψ (toggleBit W s t)) (ψ s), Dyc.add_assoc, ← Dyc.add_assoc (ψ (toggleBit W s t)),
        Dyc.add_neg, Dyc.zero_add, Dyc.half_mul_add_self]

/-! ### Part 4: Exact 7-$T$ Clifford+T Toffoli (`CCX`) Decomposition -/

/-- Exact 7-$T$ Clifford+T Toffoli circuit (Nielsen & Chuang Fig. 4.9 / Amy et al.)
    in chronological execution order:
    `H(t), CNOT(b,t), T†(t), CNOT(a,t), T(t), CNOT(b,t), T†(t), CNOT(a,t), T(b), T(t), H(t), CNOT(a,b), T(a), T†(b), CNOT(a,b)`. -/
def applyToffoliCliffordT (W a b t : Nat) (ψ : QState W) : QState W :=
  let ψ1  := applyH W t ψ
  let ψ2  := applyCNOT W b t ψ1
  let ψ3  := applyTdg W t ψ2
  let ψ4  := applyCNOT W a t ψ3
  let ψ5  := applyT W t ψ4
  let ψ6  := applyCNOT W b t ψ5
  let ψ7  := applyTdg W t ψ6
  let ψ8  := applyCNOT W a t ψ7
  let ψ9  := applyT W b ψ8
  let ψ10 := applyT W t ψ9
  let ψ11 := applyH W t ψ10
  let ψ12 := applyCNOT W a b ψ11
  let ψ13 := applyT W a ψ12
  let ψ14 := applyTdg W b ψ13
  applyCNOT W a b ψ14

private def toffPhase (ba bb bt : Bool) : Dyc :=
  (if ba then Dyc.omega else 1) *
  (if xor ba bb then Dyc.omegaInv else 1) *
  (if bt then Dyc.omega else 1) *
  (if bb then Dyc.omega else 1) *
  (if xor ba bt then Dyc.omegaInv else 1) *
  (if xor ba (xor bb bt) then Dyc.omega else 1) *
  (if xor bb bt then Dyc.omegaInv else 1)

private theorem toffPhase_eq (ba bb bt : Bool) :
    toffPhase ba bb bt = if ba && bb && bt then -1 else 1 := by
  cases ba <;> cases bb <;> cases bt <;>
    simp only [toffPhase, Bool.bne_false, Bool.false_bne, Bool.bne_true, Bool.true_bne,
      Bool.and_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true] <;>
    apply Quotient.sound <;> rfl

private theorem cnot_t_cnot_diag (W a b : Nat) (ha : a < W) (hb : b < W) (hab : a ≠ b)
    (φ : QState W) (s : BitVec W) :
    applyCNOT W a b (applyTdg W b (applyT W a (applyCNOT W a b φ))) s =
      ((if s.getLsbD a then Dyc.omega else 1) *
       (if xor (s.getLsbD a) (s.getLsbD b) then Dyc.omegaInv else 1)) * φ s := by
  simp only [applyCNOT, applyTdg, applyT]
  cases ha_v : s.getLsbD a <;> cases hb_v : s.getLsbD b
  · simp [Dyc.one_mul]
  · simp [Dyc.one_mul]
  · simp [toggleBit_getLsbD_ne W s b a ha hab, toggleBit_getLsbD_self W s b hb,
          ha_v, hb_v, toggleBit_self, Dyc.mul_assoc]
    rw [← Dyc.mul_assoc, Dyc.mul_comm Dyc.omegaInv Dyc.omega, Dyc.mul_assoc]
  · simp [toggleBit_getLsbD_ne W s b a ha hab, toggleBit_getLsbD_self W s b hb,
          ha_v, hb_v, toggleBit_self, Dyc.mul_one]

private theorem toffoli_mid_diag (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W)
    (hat : a ≠ t) (hbt : b ≠ t)
    (φ : QState W) (s : BitVec W) :
    let ψ2  := applyCNOT W b t φ
    let ψ3  := applyTdg W t ψ2
    let ψ4  := applyCNOT W a t ψ3
    let ψ5  := applyT W t ψ4
    let ψ6  := applyCNOT W b t ψ5
    let ψ7  := applyTdg W t ψ6
    let ψ8  := applyCNOT W a t ψ7
    let ψ9  := applyT W b ψ8
    applyT W t ψ9 s =
      ((if s.getLsbD t then Dyc.omega else 1) *
       (if s.getLsbD b then Dyc.omega else 1) *
       (if xor (s.getLsbD a) (s.getLsbD t) then Dyc.omegaInv else 1) *
       (if xor (s.getLsbD a) (xor (s.getLsbD b) (s.getLsbD t)) then Dyc.omega else 1) *
       (if xor (s.getLsbD b) (s.getLsbD t) then Dyc.omegaInv else 1)) * φ s := by
  dsimp only [applyT, applyTdg, applyCNOT]
  cases ha_v : s.getLsbD a <;> cases hb_v : s.getLsbD b <;> cases ht_v : s.getLsbD t <;>
    simp [toggleBit_getLsbD_ne W _ t a ha hat, toggleBit_getLsbD_ne W _ t b hb hbt,
          toggleBit_getLsbD_self W _ t ht, toggleBit_self, ha_v, hb_v, ht_v,
          Dyc.one_mul, Dyc.mul_one, Dyc.mul_assoc]

/-- **Exact 7-$T$ Clifford+T Toffoli Theorem (Arbitrary $W$-Qubit Superposition)**:
    For ANY distinct wires `a, b, t < W` and ANY complex quantum state `ψ : QState W`,
    the 15-gate (7-$T$) Clifford+T Toffoli decomposition maps `ψ` to the exact phase-free
    controlled-controlled-NOT state with ZERO relative phase error across all $2^W$ amplitudes. -/
theorem toffoli_cliffordT_exact (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState W) (s : BitVec W) :
    applyToffoliCliffordT W a b t ψ s =
      ψ (evalGateState W (.toffoli a b t) s) := by
  unfold applyToffoliCliffordT
  rw [cnot_t_cnot_diag W a b ha hb hab]
  simp only [applyH, toffoli_mid_diag W a b t ha hb ht hat hbt]
  have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
  have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
  have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
  simp only [hna, hnb, hnt, toggleBit_self, evalGateState]
  let ca := (if s.getLsbD a then Dyc.omega else 1) * (if xor (s.getLsbD a) (s.getLsbD b) then Dyc.omegaInv else 1)
  have hcombine : ∀ bt : Bool,
      ca * ((if bt then Dyc.omega else 1) *
        (if s.getLsbD b then Dyc.omega else 1) *
        (if xor (s.getLsbD a) bt then Dyc.omegaInv else 1) *
        (if xor (s.getLsbD a) (xor (s.getLsbD b) bt) then Dyc.omega else 1) *
        (if xor (s.getLsbD b) bt then Dyc.omegaInv else 1)) =
      if s.getLsbD a && s.getLsbD b && bt then -1 else 1 := by
    intro bt
    have := toffPhase_eq (s.getLsbD a) (s.getLsbD b) bt
    unfold toffPhase at this
    simpa only [ca, Dyc.mul_assoc] using this
  have hca_shift : ∀ x : Dyc, ca * (Dyc.invSqrt2 * x) = Dyc.invSqrt2 * (ca * x) := by
    intro x; rw [← Dyc.mul_assoc, Dyc.mul_comm ca Dyc.invSqrt2, Dyc.mul_assoc]
  have hcF : ∀ x : Dyc,
      ca * (((((1 * if s.getLsbD b = true then Dyc.omega else 1) *
          if (s.getLsbD a ^^ false) = true then Dyc.omegaInv else 1) *
          if (s.getLsbD a ^^ (s.getLsbD b ^^ false)) = true then Dyc.omega else 1) *
          if (s.getLsbD b ^^ false) = true then Dyc.omegaInv else 1) * x) =
        (if (s.getLsbD a && s.getLsbD b && false) = true then -1 else 1) * x := by
    intro x
    have h := hcombine false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [← Dyc.mul_assoc, h]
  have hcT : ∀ x : Dyc,
      ca * (((((Dyc.omega * if s.getLsbD b = true then Dyc.omega else 1) *
          if (s.getLsbD a ^^ true) = true then Dyc.omegaInv else 1) *
          if (s.getLsbD a ^^ (s.getLsbD b ^^ true)) = true then Dyc.omega else 1) *
          if (s.getLsbD b ^^ true) = true then Dyc.omegaInv else 1) * x) =
        (if (s.getLsbD a && s.getLsbD b && true) = true then -1 else 1) * x := by
    intro x
    have h := hcombine true
    simp only [↓reduceIte] at h
    rw [← Dyc.mul_assoc, h]
  cases s.getLsbD t
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    change ca * (Dyc.invSqrt2 * _) = _
    rw [hca_shift, Dyc.mul_add, hcF, hcT]
    cases s.getLsbD a <;> cases s.getLsbD b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2, Dyc.sub_eq_add_neg,
          Dyc.add_assoc (ψ s), ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_comm (ψ (toggleBit W s t)) (ψ s), Dyc.add_assoc (ψ s), Dyc.add_neg,
          Dyc.add_zero, Dyc.half_mul_add_self]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2, Dyc.sub_eq_add_neg,
          Dyc.add_assoc (ψ s), ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_comm (ψ (toggleBit W s t)) (ψ s), Dyc.add_assoc (ψ s), Dyc.add_neg,
          Dyc.add_zero, Dyc.half_mul_add_self]
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2, Dyc.sub_eq_add_neg,
          Dyc.add_assoc (ψ s), ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_comm (ψ (toggleBit W s t)) (ψ s), Dyc.add_assoc (ψ s), Dyc.add_neg,
          Dyc.add_zero, Dyc.half_mul_add_self]
    · simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul, Dyc.neg_mul]
      rw [← Dyc.mul_neg, ← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2,
          Dyc.sub_eq_add_neg, Dyc.neg_add_distrib, Dyc.neg_neg,
          Dyc.add_comm (ψ s), Dyc.add_assoc, ← Dyc.add_assoc (ψ s), Dyc.add_neg, Dyc.zero_add,
          Dyc.half_mul_add_self]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    change ca * (Dyc.invSqrt2 * _) = _
    rw [hca_shift, Dyc.mul_sub, hcF, hcT]
    cases s.getLsbD a <;> cases s.getLsbD b
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_sub, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2,
          Dyc.sub_eq_add_neg, Dyc.sub_eq_add_neg, Dyc.neg_add_distrib, Dyc.neg_neg,
          Dyc.add_comm (ψ (toggleBit W s t)), Dyc.add_assoc, ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_neg, Dyc.zero_add, Dyc.half_mul_add_self]
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_sub, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2,
          Dyc.sub_eq_add_neg, Dyc.sub_eq_add_neg, Dyc.neg_add_distrib, Dyc.neg_neg,
          Dyc.add_comm (ψ (toggleBit W s t)), Dyc.add_assoc, ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_neg, Dyc.zero_add, Dyc.half_mul_add_self]
    · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul]
      rw [← Dyc.mul_sub, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2,
          Dyc.sub_eq_add_neg, Dyc.sub_eq_add_neg, Dyc.neg_add_distrib, Dyc.neg_neg,
          Dyc.add_comm (ψ (toggleBit W s t)), Dyc.add_assoc, ← Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_neg, Dyc.zero_add, Dyc.half_mul_add_self]
    · simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Dyc.one_mul, Dyc.neg_mul]
      rw [Dyc.sub_eq_add_neg, Dyc.neg_neg, ← Dyc.mul_add, ← Dyc.mul_assoc, Dyc.invSqrt2_mul_invSqrt2,
          Dyc.sub_eq_add_neg, Dyc.add_assoc (ψ (toggleBit W s t)), ← Dyc.add_assoc (ψ s),
          Dyc.add_comm (ψ s) (ψ (toggleBit W s t)), Dyc.add_assoc (ψ (toggleBit W s t)),
          Dyc.add_neg, Dyc.add_zero, Dyc.half_mul_add_self]

/-! ### Part 5: Exact Gidney (2018) 4-$T$ `AND` Gadgets (3-Qubit Fig. 4 & 4-Qubit $T$-Depth-1) -/

/-- Exact Gidney (2018) 4-$T$ temporary logical `AND` Clifford+T circuit (Fig. 4, 3 qubits):
    `H(t), T(t), CNOT(a,t), CNOT(b,t), CNOT(t,a), CNOT(t,b), T†(a), T†(b), T(t), CNOT(t,a), CNOT(t,b), H(t), S(t)`. -/
def applyGidneyAndCliffordT (W a b t : Nat) (ψ : QState W) : QState W :=
  let ψ1  := applyH W t ψ
  let ψ2  := applyT W t ψ1
  let ψ3  := applyCNOT W a t ψ2
  let ψ4  := applyCNOT W b t ψ3
  let ψ5  := applyCNOT W t a ψ4
  let ψ6  := applyCNOT W t b ψ5
  let ψ7  := applyTdg W a ψ6
  let ψ8  := applyTdg W b ψ7
  let ψ9  := applyT W t ψ8
  let ψ10 := applyCNOT W t a ψ9
  let ψ11 := applyCNOT W t b ψ10
  let ψ12 := applyH W t ψ11
  applyS W t ψ12

/-- Exact 4-qubit $T$-depth-1 parallel Gidney `AND` Clifford+T circuit using 1 temporary clean
    $|0\rangle$ auxiliary qubit `aux`: all 4 $T/T^\dagger$ gates (`T†(a), T†(b), T(t), T(aux)`)
    execute in a **single parallel $T$-layer ($T$-depth $= 1$)**, and `aux` returns cleanly to $|0\rangle$. -/
def applyGidneyAndTD1CliffordT (W a b t aux : Nat) (ψ : QState W) : QState W :=
  let ψ1  := applyH W t ψ
  let ψ2  := applyCNOT W a aux ψ1
  let ψ3  := applyCNOT W b aux ψ2
  let ψ4  := applyCNOT W t aux ψ3
  let ψ5  := applyCNOT W t a ψ4
  let ψ6  := applyCNOT W t b ψ5
  let ψ7  := applyTdg W a ψ6
  let ψ8  := applyTdg W b ψ7
  let ψ9  := applyT W t ψ8
  let ψ10 := applyT W aux ψ9
  let ψ11 := applyCNOT W t b ψ10
  let ψ12 := applyCNOT W t a ψ11
  let ψ13 := applyCNOT W t aux ψ12
  let ψ14 := applyCNOT W b aux ψ13
  let ψ15 := applyCNOT W a aux ψ14
  let ψ16 := applyCNOT W a t ψ15
  let ψ17 := applyCNOT W b t ψ16
  let ψ18 := applyH W t ψ17
  applyS W t ψ18

private def gidneyPhase (ba bb bt : Bool) : Dyc :=
  (if bt then Dyc.omega else 1) *
  (if xor bb bt then Dyc.omegaInv else 1) *
  (if xor ba bt then Dyc.omegaInv else 1) *
  (if xor ba (xor bb bt) then Dyc.omega else 1)

private theorem gidney_and_coeff (ba bb bt : Bool) :
    (if bt then Dyc.i else 1) *
      (Dyc.half * (if bt then gidneyPhase ba bb false - gidneyPhase ba bb true
                   else gidneyPhase ba bb false + gidneyPhase ba bb true)) =
    if bt == (ba && bb) then 1 else 0 := by
  cases ba <;> cases bb <;> cases bt <;>
    simp only [gidneyPhase, Bool.bne_false, Bool.false_bne, Bool.bne_true, Bool.true_bne,
      Bool.and_false, Bool.and_true, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true] <;>
    apply Quotient.sound <;> rfl

/-- On any state supported on `s[t] = false`, `H(t)` produces `invSqrt2 * ψ (clearBit t s)`. -/
private theorem applyH_of_zero_target (W t : Nat) (ht : t < W) (ψ : QState W)
    (h0 : SupportedOn W (fun s => s.getLsbD t = false) ψ) (s : BitVec W) :
    applyH W t ψ s = Dyc.invSqrt2 * ψ (if s.getLsbD t then toggleBit W s t else s) := by
  have hzero : ∀ u : BitVec W, u.getLsbD t = true → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · have ht0 : u.getLsbD t = false := h0 u h
      rw [hu] at ht0; cases ht0
  simp only [applyH]
  cases h : s.getLsbD t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ht1 : (toggleBit W s t).getLsbD t = true := by rw [toggleBit_getLsbD_self W s t ht, h]; rfl
    rw [hzero _ ht1, Dyc.add_zero]
  · simp only [↓reduceIte, hzero s h, Dyc.sub_eq_add_neg, Dyc.neg_zero, Dyc.add_zero]

private theorem gidney_mid_action (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState W) (h0 : SupportedOn W (fun s => s.getLsbD t = false) ψ) (s : BitVec W) :
    let ψ1  := applyH W t ψ
    let ψ2  := applyT W t ψ1
    let ψ3  := applyCNOT W a t ψ2
    let ψ4  := applyCNOT W b t ψ3
    let ψ5  := applyCNOT W t a ψ4
    let ψ6  := applyCNOT W t b ψ5
    let ψ7  := applyTdg W a ψ6
    let ψ8  := applyTdg W b ψ7
    let ψ9  := applyT W t ψ8
    let ψ10 := applyCNOT W t a ψ9
    applyCNOT W t b ψ10 s =
      gidneyPhase (s.getLsbD a) (s.getLsbD b) (s.getLsbD t) *
        (Dyc.invSqrt2 * ψ (if s.getLsbD t then toggleBit W s t else s)) := by
  dsimp only [applyCNOT, applyT, applyTdg]
  have hH := applyH_of_zero_target W t ht ψ h0
  cases ha_v : s.getLsbD a <;> cases hb_v : s.getLsbD b <;> cases ht_v : s.getLsbD t <;>
    simp [gidneyPhase, hH,
          toggleBit_getLsbD_ne W _ t a ha hat,
          toggleBit_getLsbD_ne W _ a t ht (Ne.symm hat), toggleBit_getLsbD_ne W _ b t ht (Ne.symm hbt),
          toggleBit_getLsbD_ne W _ a b hb (Ne.symm hab), toggleBit_getLsbD_ne W _ b a ha hab,
          toggleBit_getLsbD_self W _ a ha, toggleBit_getLsbD_self W _ b hb,
          toggleBit_getLsbD_self W _ t ht,
          toggleBit_self, toggleBit_comm, ha_v, hb_v, ht_v,
          Dyc.one_mul, Dyc.mul_one, Dyc.mul_assoc]

private theorem gidney_finish_false (p0 p1 x : Dyc) :
    Dyc.invSqrt2 * (p0 * (Dyc.invSqrt2 * x) + p1 * (Dyc.invSqrt2 * x)) =
      (Dyc.half * (p0 + p1)) * x := by
  calc Dyc.invSqrt2 * (p0 * (Dyc.invSqrt2 * x) + p1 * (Dyc.invSqrt2 * x))
      = Dyc.invSqrt2 * ((p0 + p1) * (Dyc.invSqrt2 * x)) := by rw [← Dyc.add_mul]
    _ = (Dyc.invSqrt2 * (p0 + p1)) * (Dyc.invSqrt2 * x) := by rw [← Dyc.mul_assoc]
    _ = ((p0 + p1) * Dyc.invSqrt2) * (Dyc.invSqrt2 * x) := by rw [Dyc.mul_comm Dyc.invSqrt2]
    _ = (p0 + p1) * (Dyc.invSqrt2 * (Dyc.invSqrt2 * x)) := by rw [Dyc.mul_assoc]
    _ = (p0 + p1) * ((Dyc.invSqrt2 * Dyc.invSqrt2) * x) := by rw [← Dyc.mul_assoc Dyc.invSqrt2]
    _ = (p0 + p1) * (Dyc.half * x) := by rw [Dyc.invSqrt2_mul_invSqrt2]
    _ = ((p0 + p1) * Dyc.half) * x := by rw [← Dyc.mul_assoc]
    _ = (Dyc.half * (p0 + p1)) * x := by rw [Dyc.mul_comm (p0 + p1) Dyc.half]

private theorem gidney_finish_true (p0 p1 x : Dyc) :
    Dyc.i * (Dyc.invSqrt2 * (p0 * (Dyc.invSqrt2 * x) - p1 * (Dyc.invSqrt2 * x))) =
      (Dyc.i * (Dyc.half * (p0 - p1))) * x := by
  calc Dyc.i * (Dyc.invSqrt2 * (p0 * (Dyc.invSqrt2 * x) - p1 * (Dyc.invSqrt2 * x)))
      = Dyc.i * (Dyc.invSqrt2 * (p0 * (Dyc.invSqrt2 * x) + (-p1) * (Dyc.invSqrt2 * x))) := by
          rw [Dyc.sub_eq_add_neg, Dyc.neg_mul]
    _ = Dyc.i * ((Dyc.half * (p0 + -p1)) * x) := by rw [gidney_finish_false]
    _ = (Dyc.i * (Dyc.half * (p0 - p1))) * x := by rw [← Dyc.sub_eq_add_neg, ← Dyc.mul_assoc]

/-- **Exact Gidney (2018) 4-$T$ `AND` Theorem (Arbitrary $W$-Qubit Superposition)**:
    For ANY distinct wires `a, b, t < W` and ANY complex superposition `ψ : QState W`
    supported on target qubit `t = |0⟩`, the 4-$T$ Gidney Clifford+T `AND` circuit maps `ψ`
    to the exact phase-free logical-AND state with ZERO phase kickback across all $2^W$ amplitudes. -/
theorem gidney_and_cliffordT_exact (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState W) (h0 : SupportedOn W (fun s => s.getLsbD t = false) ψ) (s : BitVec W) :
    applyGidneyAndCliffordT W a b t ψ s =
      ψ (evalGateState W (.gidneyAnd a b t) s) := by
  have hzero : ∀ u : BitVec W, u.getLsbD t = true → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · have ht0 : u.getLsbD t = false := h0 u h
      rw [hu] at ht0; cases ht0
  unfold applyGidneyAndCliffordT
  simp only [applyS, applyH, gidney_mid_action W a b t ha hb ht hab hat hbt ψ h0]
  have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
  have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
  have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
  simp only [hna, hnb, hnt, toggleBit_self, evalGateState]
  have hcoef := gidney_and_coeff (s.getLsbD a) (s.getLsbD b) (s.getLsbD t)
  cases ht_v : s.getLsbD t
  · simp only [ht_v, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hcoef ⊢
    rw [Dyc.one_mul] at hcoef
    rw [gidney_finish_false, hcoef]
    cases s.getLsbD a <;> cases s.getLsbD b
    · simp [Dyc.one_mul]
    · simp [Dyc.one_mul]
    · simp [Dyc.one_mul]
    · simp only [Bool.and_self, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
      have : (toggleBit W s t).getLsbD t = true := by rw [toggleBit_getLsbD_self W s t ht, ht_v]; rfl
      exact (hzero _ this).symm
  · simp only [ht_v, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hcoef ⊢
    rw [gidney_finish_true, hcoef]
    cases s.getLsbD a <;> cases s.getLsbD b
    · simp only [Bool.false_and, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
      exact (hzero s ht_v).symm
    · simp only [Bool.false_and, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
      exact (hzero s ht_v).symm
    · simp only [Bool.and_false, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
      exact (hzero s ht_v).symm
    · simp [Dyc.one_mul]

private theorem gidney_td1_diag (W a b t aux : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (haux : aux < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haaux : a ≠ aux) (hbaux : b ≠ aux) (htaux : t ≠ aux)
    (φ : QState W) (u : BitVec W) :
    (let p2  := applyCNOT W a aux φ
     let p3  := applyCNOT W b aux p2
     let p4  := applyCNOT W t aux p3
     let p5  := applyCNOT W t a p4
     let p6  := applyCNOT W t b p5
     let p7  := applyTdg W a p6
     let p8  := applyTdg W b p7
     let p9  := applyT W t p8
     let p10 := applyT W aux p9
     let p11 := applyCNOT W t b p10
     let p12 := applyCNOT W t a p11
     let p13 := applyCNOT W t aux p12
     let p14 := applyCNOT W b aux p13
     applyCNOT W a aux p14 u) =
    ((if xor (u.getLsbD a) (xor (u.getLsbD b) (xor (u.getLsbD t) (u.getLsbD aux))) then Dyc.omega else 1) *
     (if u.getLsbD t then Dyc.omega else 1) *
     (if xor (u.getLsbD b) (u.getLsbD t) then Dyc.omegaInv else 1) *
     (if xor (u.getLsbD a) (u.getLsbD t) then Dyc.omegaInv else 1)) * φ u := by
  dsimp only [applyCNOT, applyT, applyTdg]
  cases ua : u.getLsbD a <;> cases ub : u.getLsbD b <;>
    cases ut : u.getLsbD t <;> cases ux : u.getLsbD aux <;>
    simp [toggleBit_getLsbD_ne W _ a b hb (Ne.symm hab),
          toggleBit_getLsbD_ne W _ b a ha hab,
          toggleBit_getLsbD_ne W _ a t ht (Ne.symm hat),
          toggleBit_getLsbD_ne W _ b t ht (Ne.symm hbt),
          toggleBit_getLsbD_ne W _ a aux haux (Ne.symm haaux),
          toggleBit_getLsbD_ne W _ aux a ha haaux,
          toggleBit_getLsbD_ne W _ b aux haux (Ne.symm hbaux),
          toggleBit_getLsbD_ne W _ aux b hb hbaux,
          toggleBit_getLsbD_ne W _ aux t ht htaux,
          toggleBit_getLsbD_self W _ a ha, toggleBit_getLsbD_self W _ b hb,
          toggleBit_getLsbD_self W _ aux haux,
          toggleBit_self, toggleBit_comm, ua, ub, ut, ux,
          Dyc.one_mul, Dyc.mul_one, Dyc.mul_assoc]

private theorem gidney_td1_mid_action (W a b t aux : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (haux : aux < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haaux : a ≠ aux) (hbaux : b ≠ aux) (htaux : t ≠ aux)
    (ψ : QState W) (h0 : SupportedOn W (fun s => s.getLsbD t = false ∧ s.getLsbD aux = false) ψ)
    (s : BitVec W) :
    let ψ1  := applyH W t ψ
    let ψ2  := applyCNOT W a aux ψ1
    let ψ3  := applyCNOT W b aux ψ2
    let ψ4  := applyCNOT W t aux ψ3
    let ψ5  := applyCNOT W t a ψ4
    let ψ6  := applyCNOT W t b ψ5
    let ψ7  := applyTdg W a ψ6
    let ψ8  := applyTdg W b ψ7
    let ψ9  := applyT W t ψ8
    let ψ10 := applyT W aux ψ9
    let ψ11 := applyCNOT W t b ψ10
    let ψ12 := applyCNOT W t a ψ11
    let ψ13 := applyCNOT W t aux ψ12
    let ψ14 := applyCNOT W b aux ψ13
    let ψ15 := applyCNOT W a aux ψ14
    let ψ16 := applyCNOT W a t ψ15
    applyCNOT W b t ψ16 s =
      if s.getLsbD aux then 0
      else gidneyPhase (s.getLsbD a) (s.getLsbD b) (s.getLsbD t) *
        (Dyc.invSqrt2 * ψ (if s.getLsbD t then toggleBit W s t else s)) := by
  have h0t : SupportedOn W (fun u => u.getLsbD t = false) ψ := fun u hu => (h0 u hu).1
  have h0aux : ∀ u : BitVec W, u.getLsbD aux = true → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · have := (h0 u h).2; rw [hu] at this; cases this
  have hH := applyH_of_zero_target W t ht ψ h0t
  have haux_t : (toggleBit W s t).getLsbD aux = s.getLsbD aux :=
    toggleBit_getLsbD_ne W s t aux haux (Ne.symm htaux)
  have ha_t : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
  have hb_t : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
  have ht_t : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
  have houter : ∀ φ : QState W,
      applyCNOT W b t (applyCNOT W a t φ) s =
        φ (if xor (s.getLsbD a) (s.getLsbD b) then toggleBit W s t else s) := by
    intro φ
    simp only [applyCNOT]
    cases ha_v : s.getLsbD a <;> cases s.getLsbD b <;>
      simp [ha_v, ha_t, toggleBit_self]
  dsimp only
  rw [houter, gidney_td1_diag W a b t aux ha hb ht haux hab hat hbt haaux hbaux htaux, hH]
  cases hx : s.getLsbD aux
  · cases ha_v : s.getLsbD a <;> cases hb_v : s.getLsbD b <;> cases ht_v : s.getLsbD t <;>
    · simp only [ha_v, hb_v, ht_v, hx, ha_t, hb_t, ht_t, haux_t, toggleBit_self,
                 Bool.bne_false, Bool.bne_true,
                 Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      congr 1
  · have haux_t1 : (toggleBit W s t).getLsbD aux = true := by rw [haux_t, hx]
    cases ha_v : s.getLsbD a <;> cases hb_v : s.getLsbD b <;> cases ht_v : s.getLsbD t <;>
      simp only [ha_v, hb_v, ht_v, hx, ha_t, hb_t, ht_t, haux_t, toggleBit_self,
                 Bool.bne_false, Bool.bne_true,
                 Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
                 h0aux s hx, h0aux (toggleBit W s t) haux_t1, Dyc.mul_zero]

/-- **Exact 4-Qubit $T$-Depth-1 Parallel Gidney `AND` Theorem (Arbitrary $W$-Qubit Superposition)**:
    Certifies the exact $T$-depth-1 physical Gidney `AND` decomposition (all 4 $T/T^\dagger$ gates
    in a single parallel layer using 1 clean temporary $|0\rangle$ auxiliary qubit `aux`, returning
    `aux` cleanly to $|0\rangle$ with zero relative phase error). This directly justifies the
    physical Clifford+$T$ width metric $W_{\mathrm{CT}}$. -/
theorem gidney_and_td1_cliffordT_exact (W a b t aux : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (haux : aux < W)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    (haaux : a ≠ aux) (hbaux : b ≠ aux) (htaux : t ≠ aux)
    (ψ : QState W) (h0 : SupportedOn W (fun s => s.getLsbD t = false ∧ s.getLsbD aux = false) ψ)
    (s : BitVec W) :
    applyGidneyAndTD1CliffordT W a b t aux ψ s =
      ψ (evalGateState W (.gidneyAnd a b t) s) := by
  have hzero_t : ∀ u : BitVec W, u.getLsbD t = true → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · have := (h0 u h).1; rw [hu] at this; cases this
  have hzero_aux : ∀ u : BitVec W, u.getLsbD aux = true → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · have := (h0 u h).2; rw [hu] at this; cases this
  unfold applyGidneyAndTD1CliffordT
  simp only [applyS, applyH, gidney_td1_mid_action W a b t aux ha hb ht haux hab hat hbt haaux hbaux htaux ψ h0]
  have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
  have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
  have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
  have hnaux : (toggleBit W s t).getLsbD aux = s.getLsbD aux :=
    toggleBit_getLsbD_ne W s t aux haux (Ne.symm htaux)
  simp only [hna, hnb, hnt, hnaux, toggleBit_self, evalGateState]
  cases hx : s.getLsbD aux
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hcoef := gidney_and_coeff (s.getLsbD a) (s.getLsbD b) (s.getLsbD t)
    cases ht_v : s.getLsbD t
    · simp only [ht_v, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hcoef ⊢
      rw [Dyc.one_mul] at hcoef
      rw [gidney_finish_false, hcoef]
      cases s.getLsbD a <;> cases s.getLsbD b
      · simp [Dyc.one_mul]
      · simp [Dyc.one_mul]
      · simp [Dyc.one_mul]
      · simp only [Bool.and_self, show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
        have : (toggleBit W s t).getLsbD t = true := by rw [toggleBit_getLsbD_self W s t ht, ht_v]; rfl
        exact (hzero_t _ this).symm
    · simp only [ht_v, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at hcoef ⊢
      rw [gidney_finish_true, hcoef]
      cases s.getLsbD a <;> cases s.getLsbD b
      · simp only [Bool.false_and, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
        exact (hzero_t s ht_v).symm
      · simp only [Bool.false_and, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
        exact (hzero_t s ht_v).symm
      · simp only [Bool.and_false, show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.zero_mul]
        exact (hzero_t s ht_v).symm
      · simp [Dyc.one_mul]
  · simp only [↓reduceIte]
    have haux_res : (if s.getLsbD a && s.getLsbD b then toggleBit W s t else s).getLsbD aux = true := by
      cases (s.getLsbD a && s.getLsbD b)
      · simp [hx]
      · simp [hnaux, hx]
    rw [hzero_aux _ haux_res]
    cases s.getLsbD t <;> simp [Dyc.add_zero, Dyc.sub_eq_add_neg, Dyc.neg_zero, Dyc.mul_zero]

/-! ### Part 6: Exact Gidney (2018) Measurement-Based `AND†` Uncomputation & Born-Rule Probability -/

/-- Exact balanced binary-tree sum over `[lo, lo + 2^n)` in `Dyc`. -/
def sumPow2Dyc (lo : Nat) : Nat → (Nat → Dyc) → Dyc
  | 0, f     => f lo
  | n + 1, f => sumPow2Dyc lo n f + sumPow2Dyc (lo + 2 ^ n) n f

/-- Exact total Born probability $\sum_{s \in \{0,1\}^W} |\psi(s)|^2 \in \mathbb{Z}[\sqrt{2}][1/2]$
    of a $W$-qubit quantum state vector `ψ : QState W`. -/
def totalProb (W : Nat) (ψ : QState W) : Dyc :=
  sumPow2Dyc 0 W (fun k => Dyc.normSq (ψ (BitVec.ofNat W k)))

private theorem sumPow2Dyc_add (lo n : Nat) (f g : Nat → Dyc) :
    sumPow2Dyc lo n (fun k => f k + g k) = sumPow2Dyc lo n f + sumPow2Dyc lo n g := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [sumPow2Dyc, ih lo, ih (lo + 2 ^ m)]
    rw [Dyc.add_assoc, ← Dyc.add_assoc (sumPow2Dyc lo m g),
        Dyc.add_comm (sumPow2Dyc lo m g), Dyc.add_assoc, ← Dyc.add_assoc]

private theorem sumPow2Dyc_mul_left (lo n : Nat) (c : Dyc) (f : Nat → Dyc) :
    sumPow2Dyc lo n (fun k => c * f k) = c * sumPow2Dyc lo n f := by
  induction n generalizing lo with
  | zero => rfl
  | succ m ih =>
    simp only [sumPow2Dyc, ih lo, ih (lo + 2 ^ m), Dyc.mul_add]

private theorem sumPow2Dyc_congr (lo n : Nat) (f g : Nat → Dyc)
    (h : ∀ k, lo ≤ k → k < lo + 2 ^ n → f k = g k) :
    sumPow2Dyc lo n f = sumPow2Dyc lo n g := by
  induction n generalizing lo with
  | zero => exact h lo (Nat.le_refl _) (by simp)
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    simp only [sumPow2Dyc]
    rw [ih lo (fun k h1 h2 => h k h1 (by omega)),
        ih (lo + 2 ^ m) (fun k h1 h2 => h k (by omega) (by omega))]

private theorem nat_xor_div2 (a b : Nat) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.testBit_succ, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]

private theorem nat_xor_mod2 (a b : Nat) : (a ^^^ b) % 2 = if (a % 2 == 1) != (b % 2 == 1) then 1 else 0 := by
  have h0 : (a ^^^ b).testBit 0 = xor (a.testBit 0) (b.testBit 0) := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at h0
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  have hab : (a ^^^ b) % 2 = 0 ∨ (a ^^^ b) % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hab with hab | hab <;>
    simp_all

/-- If bit `m` of `k` is `0` (`(k / 2^m) % 2 = 0`), then `k ^^^ 2^m = k + 2^m`. -/
private theorem nat_xor_pow2_eq_add (m : Nat) :
    ∀ k : Nat, (k / 2 ^ m) % 2 = 0 → k ^^^ (2 ^ m) = k + 2 ^ m := by
  induction m with
  | zero =>
    intro k hk
    simp only [Nat.pow_zero, Nat.div_one] at hk ⊢
    have hd : (k ^^^ 1) / 2 = (k + 1) / 2 := by
      rw [nat_xor_div2]; simp; omega
    have hm : (k ^^^ 1) % 2 = (k + 1) % 2 := by
      rw [nat_xor_mod2, hk]; simp; omega
    omega
  | succ j ih =>
    intro k hk
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv_step : (k / 2) / 2 ^ j = k / 2 ^ (j + 1) := by
      rw [Nat.div_div_eq_div_mul, hpow]
    have hrec := ih (k / 2) (by rwa [hdiv_step])
    have hdiv_xor : (k ^^^ 2 ^ (j + 1)) / 2 = (k / 2) ^^^ 2 ^ j := by
      rw [nat_xor_div2, hpow, Nat.mul_div_cancel_left _ (by omega)]
    have hmod_xor : (k ^^^ 2 ^ (j + 1)) % 2 = k % 2 := by
      rw [nat_xor_mod2, hpow, Nat.mul_mod_right]
      have : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hdiv_add : (k + 2 ^ (j + 1)) / 2 = k / 2 + 2 ^ j := by
      rw [hpow, Nat.add_mul_div_left _ _ (by omega)]
    have hmod_add : (k + 2 ^ (j + 1)) % 2 = k % 2 := by
      rw [hpow, Nat.add_mul_mod_self_left]
    omega

/-- Flipping bit `t < n` permutes `[0, 2^n)` bijectively, preserving `sumPow2Dyc`. -/
private theorem sumPow2Dyc_xor_bit (lo n t : Nat) (ht : t < n)
    (hlo : lo % (2 ^ n) = 0) (f : Nat → Dyc) :
    sumPow2Dyc lo n (fun k => f (k ^^^ (1 <<< t))) = sumPow2Dyc lo n f := by
  induction n generalizing lo with
  | zero => omega
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hlo_m : lo % (2 ^ m) = 0 := by
      have hdiv : 2 ^ m ∣ 2 ^ (m + 1) := ⟨2, by rw [Nat.pow_succ]⟩
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdiv (Nat.dvd_of_mod_eq_zero hlo))
    have hlo_hi : (lo + 2 ^ m) % (2 ^ m) = 0 := by
      rw [Nat.add_mod, hlo_m, Nat.mod_self]; simp
    by_cases htm : t < m
    · simp only [sumPow2Dyc, ih lo htm hlo_m, ih (lo + 2 ^ m) htm hlo_hi]
    · have hteq : t = m := by omega
      rw [hteq]
      simp only [sumPow2Dyc]
      rw [Dyc.add_comm]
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
      have hxor_lo : ∀ k, lo ≤ k → k < lo + 2 ^ m → k ^^^ (1 <<< m) = k + 2 ^ m := by
        intro k h1 h2
        rw [hsh]
        have hkdiv : k / 2 ^ m = lo / 2 ^ m := by
          have hpos : 0 < 2 ^ m := Nat.pow_pos (by omega)
          have hmul : lo = 2 ^ m * (lo / 2 ^ m) := by
            have := Nat.div_add_mod lo (2 ^ m); omega
          have hdiv1 : lo / 2 ^ m ≤ k / 2 ^ m := Nat.div_le_div_right h1
          have hdiv2 : k / 2 ^ m < lo / 2 ^ m + 1 := by
            rw [Nat.div_lt_iff_lt_mul hpos]
            have hadd_mul : (lo / 2 ^ m + 1) * 2 ^ m = lo + 2 ^ m := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm, ← hmul]
            omega
          omega
        exact nat_xor_pow2_eq_add m k (by rwa [hkdiv])
      have hxor_hi : ∀ k, lo + 2 ^ m ≤ k → k < lo + 2 ^ m + 2 ^ m → k ^^^ (1 <<< m) = k - 2 ^ m := by
        intro k h1 h2
        have hx : (k - 2 ^ m) ^^^ (1 <<< m) = k := by
          have h0 := hxor_lo (k - 2 ^ m) (by omega) (by omega)
          omega
        calc k ^^^ (1 <<< m) = ((k - 2 ^ m) ^^^ (1 <<< m)) ^^^ (1 <<< m) := by rw [hx]
          _ = k - 2 ^ m := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hshift_sum : ∀ l r (g : Nat → Dyc),
          sumPow2Dyc (l + 2 ^ m) r (fun k => g (k - 2 ^ m)) = sumPow2Dyc l r g := by
        intro l r g
        induction r generalizing l with
        | zero => simp [sumPow2Dyc]
        | succ j ihj =>
          simp only [sumPow2Dyc]
          have heq : l + 2 ^ m + 2 ^ j = (l + 2 ^ j) + 2 ^ m := by omega
          rw [heq, ihj l, ihj (l + 2 ^ j)]
      have hshift_sum_add : ∀ l r (g : Nat → Dyc),
          sumPow2Dyc l r (fun k => g (k + 2 ^ m)) = sumPow2Dyc (l + 2 ^ m) r g := by
        intro l r g
        induction r generalizing l with
        | zero => simp [sumPow2Dyc]
        | succ j ihj =>
          simp only [sumPow2Dyc]
          have heq : l + 2 ^ m + 2 ^ j = (l + 2 ^ j) + 2 ^ m := by omega
          rw [heq, ihj l, ihj (l + 2 ^ j)]
      congr 1
      · rw [sumPow2Dyc_congr (lo + 2 ^ m) m _ (fun k => f (k - 2 ^ m)) (fun k h1 h2 => by rw [hxor_hi k h1 h2])]
        exact hshift_sum lo m f
      · rw [sumPow2Dyc_congr lo m _ (fun k => f (k + 2 ^ m)) (fun k h1 h2 => by rw [hxor_lo k h1 h2])]
        exact hshift_sum_add lo m f

/-- Exact Gidney (2018) measurement-based `AND†` uncomputation protocol on measurement outcome
    `m : Bool`:
    1. Apply Hadamard `H(t)` to the temporary logical-AND target qubit `t`.
    2. Projectively measure qubit `t` in the computational basis with outcome `m ∈ {false, true}`.
    3. Renormalize by the exact Born-rule factor $1/\sqrt{P(m)} = \sqrt{2}$.
    4. If `m = true`, apply classical reset `X(t)` (returning `t` to $|0\rangle$) and
       classically controlled phase fixup `CZ(a, b)`. -/
def applyGidneyAndDgNormalized (W a b t : Nat) (m : Bool) (ψ : QState W) : QState W :=
  let φ_meas := projectQubit W t m (applyH W t ψ)
  let φ_norm := scaleState W Dyc.sqrt2 φ_meas
  if m then applyCZ W a b (applyX W t φ_norm) else φ_norm

/-- Unnormalized post-measurement state $\Pi_{t,m} H_t \ket{\psi}$ of Gidney `AND†`. -/
def gidneyAndDgPreNorm (W t : Nat) (m : Bool) (ψ : QState W) : QState W :=
  projectQubit W t m (applyH W t ψ)

/-- Exact pointwise formula for `H(t)` on a state satisfying the Gidney `AND†` precondition
    `s[t] = (s[a] && s[b])`. -/
private theorem applyH_andDg_precond (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t)
    (ψ : QState W)
    (hpre : SupportedOn W (fun s => s.getLsbD t = (s.getLsbD a && s.getLsbD b)) ψ)
    (s : BitVec W) :
    applyH W t ψ s =
      if s.getLsbD a && s.getLsbD b then
        (if s.getLsbD t then -Dyc.invSqrt2 else Dyc.invSqrt2) *
          ψ (if s.getLsbD t then s else toggleBit W s t)
      else
        Dyc.invSqrt2 * ψ (if s.getLsbD t then toggleBit W s t else s) := by
  have hzero : ∀ u : BitVec W, u.getLsbD t ≠ (u.getLsbD a && u.getLsbD b) → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · exact absurd (hpre u h) hu
  have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
  have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
  have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
  simp only [applyH]
  cases hab_v : (s.getLsbD a && s.getLsbD b) <;> cases ht_v : s.getLsbD t
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
      rw [hnt, hna, hnb, ht_v, hab_v]; decide
    rw [hzero _ hne, Dyc.add_zero]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : s.getLsbD t ≠ (s.getLsbD a && s.getLsbD b) := by rw [ht_v, hab_v]; decide
    rw [hzero s hne, Dyc.sub_eq_add_neg, Dyc.neg_zero, Dyc.add_zero]
  · simp only [↓reduceIte, Bool.false_eq_true]
    have hne : s.getLsbD t ≠ (s.getLsbD a && s.getLsbD b) := by rw [ht_v, hab_v]; decide
    rw [hzero s hne, Dyc.zero_add]
  · simp only [↓reduceIte]
    have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
      rw [hnt, hna, hnb, ht_v, hab_v]; decide
    rw [hzero _ hne, Dyc.sub_eq_add_neg, Dyc.zero_add, Dyc.mul_neg, Dyc.neg_mul]

/-- **Exact Global Born-Rule Probability Theorem for Gidney `AND†`**:
    For ANY $W$-qubit complex superposition `ψ` satisfying the `AND†` precondition
    `s[t] = (s[a] && s[b])`, and for BOTH measurement outcomes `m ∈ {false, true}`,
    the exact total Born probability of outcome `m` is identically $\frac{1}{2}\lVert\psi\rVert^2$
    (hence $P(m = 0) = P(m = 1) = 1/2$ for every normalized state, proving zero information
    leakage and zero measurement-induced decoherence). -/
theorem gidney_and_dg_born_prob_half (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t)
    (m : Bool) (ψ : QState W)
    (hpre : SupportedOn W (fun s => s.getLsbD t = (s.getLsbD a && s.getLsbD b)) ψ) :
    totalProb W (gidneyAndDgPreNorm W t m ψ) = Dyc.half * totalProb W ψ := by
  have hzero : ∀ u : BitVec W, u.getLsbD t ≠ (u.getLsbD a && u.getLsbD b) → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · exact absurd (hpre u h) hu
  have hpoint : ∀ s : BitVec W,
      Dyc.normSq (gidneyAndDgPreNorm W t m ψ s) =
        Dyc.half * (if s.getLsbD t == m then
          Dyc.normSq (ψ s) + Dyc.normSq (ψ (toggleBit W s t)) else 0) := by
    intro s
    unfold gidneyAndDgPreNorm projectQubit
    have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
    have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
    have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
    cases (s.getLsbD t == m)
    · simp [Dyc.normSq_zero, Dyc.mul_zero]
    · simp only [↓reduceIte, applyH_andDg_precond W a b t ha hb ht hat hbt ψ hpre s]
      cases hab_v : (s.getLsbD a && s.getLsbD b) <;> cases ht_v : s.getLsbD t
      · have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
          rw [hnt, hna, hnb, ht_v, hab_v]; decide
        simp [Dyc.normSq_mul, Dyc.normSq_invSqrt2, hzero _ hne, Dyc.normSq_zero, Dyc.add_zero]
      · have hne : s.getLsbD t ≠ (s.getLsbD a && s.getLsbD b) := by rw [ht_v, hab_v]; decide
        simp [Dyc.normSq_mul, Dyc.normSq_invSqrt2, hzero s hne, Dyc.normSq_zero, Dyc.zero_add]
      · have hne : s.getLsbD t ≠ (s.getLsbD a && s.getLsbD b) := by rw [ht_v, hab_v]; decide
        simp [Dyc.normSq_mul, Dyc.normSq_invSqrt2, hzero s hne, Dyc.normSq_zero, Dyc.zero_add]
      · have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
          rw [hnt, hna, hnb, ht_v, hab_v]; decide
        simp [Dyc.normSq_mul, Dyc.normSq_neg, Dyc.normSq_invSqrt2, hzero _ hne, Dyc.normSq_zero, Dyc.add_zero]
  unfold totalProb
  rw [sumPow2Dyc_congr 0 W _ (fun k =>
        Dyc.half * ((if (BitVec.ofNat W k).getLsbD t == m then Dyc.normSq (ψ (BitVec.ofNat W k)) else 0) +
                    (if (BitVec.ofNat W k).getLsbD t == m then Dyc.normSq (ψ (toggleBit W (BitVec.ofNat W k) t)) else 0)))
      (fun k _ _ => by
        rw [hpoint (BitVec.ofNat W k)]
        cases ((BitVec.ofNat W k).getLsbD t == m) <;> simp [Dyc.add_zero])]
  rw [sumPow2Dyc_mul_left, sumPow2Dyc_add]
  congr 1
  have hflip : ∀ k, k < 2 ^ W →
      toggleBit W (BitVec.ofNat W k) t = BitVec.ofNat W (k ^^^ (1 <<< t)) := by
    intro k _
    unfold toggleBit
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  have hsec :
      sumPow2Dyc 0 W (fun k =>
        if (BitVec.ofNat W k).getLsbD t == m then Dyc.normSq (ψ (toggleBit W (BitVec.ofNat W k) t)) else 0) =
      sumPow2Dyc 0 W (fun k =>
        if (BitVec.ofNat W k).getLsbD t == !m then Dyc.normSq (ψ (BitVec.ofNat W k)) else 0) := by
    rw [← sumPow2Dyc_xor_bit 0 W t ht (Nat.zero_mod _)
        (fun k => if (BitVec.ofNat W k).getLsbD t == !m then Dyc.normSq (ψ (BitVec.ofNat W k)) else 0)]
    apply sumPow2Dyc_congr 0 W
    intro k _ hk
    have hklt : k < 2 ^ W := by simpa using hk
    rw [← hflip k hklt, toggleBit_getLsbD_self W _ t ht]
    cases (BitVec.ofNat W k).getLsbD t <;> cases m <;> rfl
  rw [hsec, ← sumPow2Dyc_add]
  apply sumPow2Dyc_congr 0 W
  intro k _ _
  cases (BitVec.ofNat W k).getLsbD t <;> cases m <;> simp [Dyc.add_zero, Dyc.zero_add]

/-- **Exact Post-Measurement Phase-Free Uncomputation Theorem for Gidney `AND†`**:
    For ANY distinct wires `a, b, t < W`, ANY complex superposition `ψ` satisfying the `AND†`
    precondition `s[t] = (s[a] && s[b])`, and BOTH measurement outcomes `m ∈ {false, true}`,
    the normalized measurement + classical-reset + `CZ(a,b)^m` protocol equals the EXACT
    phase-free uncomputed superposition `ψ ∘ evalGateState (.gidneyAndDg a b t)` with
    qubit `t` cleanly disentangled into $|0\rangle$ and ZERO relative phase error! -/
theorem gidney_and_dg_post_state_exact (W a b t : Nat)
    (ha : a < W) (hb : b < W) (ht : t < W) (hat : a ≠ t) (hbt : b ≠ t)
    (m : Bool) (ψ : QState W)
    (hpre : SupportedOn W (fun s => s.getLsbD t = (s.getLsbD a && s.getLsbD b)) ψ)
    (s : BitVec W) :
    applyGidneyAndDgNormalized W a b t m ψ s =
      ψ (evalGateState W (.gidneyAndDg a b t) s) := by
  have hzero : ∀ u : BitVec W, u.getLsbD t ≠ (u.getLsbD a && u.getLsbD b) → ψ u = 0 := by
    intro u hu
    by_cases h : ψ u = 0
    · exact h
    · exact absurd (hpre u h) hu
  unfold applyGidneyAndDgNormalized
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte, scaleState, projectQubit, evalGateState]
    cases ht_v : s.getLsbD t
    · simp only [beq_self_eq_true, ↓reduceIte, applyH_andDg_precond W a b t ha hb ht hat hbt ψ hpre s, ht_v,
        Bool.false_eq_true]
      cases (s.getLsbD a && s.getLsbD b) <;>
        simp [← Dyc.mul_assoc, Dyc.sqrt2_mul_invSqrt2, Dyc.one_mul]
    · simp only [show (true == false) = false from rfl, Bool.false_eq_true, ↓reduceIte, Dyc.mul_zero]
      cases hab_v : (s.getLsbD a && s.getLsbD b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hzero s (by rw [ht_v, hab_v]; decide)).symm
      · simp only [↓reduceIte]
        have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
          rw [toggleBit_getLsbD_self W s t ht, toggleBit_getLsbD_ne W s t a ha hat,
              toggleBit_getLsbD_ne W s t b hb hbt, ht_v, hab_v]; decide
        exact (hzero _ hne).symm
  · simp only [↓reduceIte, applyCZ, applyX, scaleState, projectQubit, evalGateState]
    have hna : (toggleBit W s t).getLsbD a = s.getLsbD a := toggleBit_getLsbD_ne W s t a ha hat
    have hnb : (toggleBit W s t).getLsbD b = s.getLsbD b := toggleBit_getLsbD_ne W s t b hb hbt
    have hnt : (toggleBit W s t).getLsbD t = !s.getLsbD t := toggleBit_getLsbD_self W s t ht
    cases ht_v : s.getLsbD t
    · simp only [hnt, ht_v, Bool.not_false, beq_self_eq_true, ↓reduceIte,
        applyH_andDg_precond W a b t ha hb ht hat hbt ψ hpre (toggleBit W s t), hna, hnb, toggleBit_self]
      cases (s.getLsbD a && s.getLsbD b)
      · simp [← Dyc.mul_assoc, Dyc.sqrt2_mul_invSqrt2, Dyc.one_mul]
      · simp [Dyc.mul_neg, Dyc.neg_mul, Dyc.neg_neg, ← Dyc.mul_assoc, Dyc.sqrt2_mul_invSqrt2, Dyc.one_mul]
    · simp only [hnt, ht_v, Bool.not_true, show (false == true) = false from rfl,
        Bool.false_eq_true, ↓reduceIte, Dyc.mul_zero]
      cases hab_v : (s.getLsbD a && s.getLsbD b)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (hzero s (by rw [ht_v, hab_v]; decide)).symm
      · simp only [↓reduceIte, Dyc.neg_zero]
        have hne : (toggleBit W s t).getLsbD t ≠ ((toggleBit W s t).getLsbD a && (toggleBit W s t).getLsbD b) := by
          rw [hnt, hna, hnb, ht_v, hab_v]; decide
        exact (hzero _ hne).symm

/-! ### Part 7: Master Circuit-Level Complex Quantum Lifting Theorem -/

/-- Exact involutivity of every well-formed reversible gate on `BitVec W`. -/
theorem evalGateState_involutive (W : Nat) (g : QGate) (hwf : g.wf W = true) (s : BitVec W) :
    evalGateState W g (evalGateState W g s) = s := by
  cases g with
  | x t =>
    simp [evalGateState, toggleBit_self]
  | cnot c t =>
    simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
    simp only [evalGateState]
    by_cases hc : s.getLsbD c = true
    · simp [hc, toggleBit_getLsbD_ne W s t c hwf.1.1 hwf.2, toggleBit_self]
    · simp [hc]
  | toffoli a b t =>
    simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, hat⟩, hbt⟩
    simp only [evalGateState]
    by_cases h : (s.getLsbD a && s.getLsbD b) = true
    · simp [h, toggleBit_getLsbD_ne W s t a ha hat, toggleBit_getLsbD_ne W s t b hb hbt, toggleBit_self]
    · simp [h]
  | gidneyAnd a b t =>
    simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, hat⟩, hbt⟩
    simp only [evalGateState]
    by_cases h : (s.getLsbD a && s.getLsbD b) = true
    · simp [h, toggleBit_getLsbD_ne W s t a ha hat, toggleBit_getLsbD_ne W s t b hb hbt, toggleBit_self]
    · simp [h]
  | gidneyAndDg a b t =>
    simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
    rcases hwf with ⟨⟨⟨⟨⟨ha, hb⟩, _⟩, _⟩, hat⟩, hbt⟩
    simp only [evalGateState]
    by_cases h : (s.getLsbD a && s.getLsbD b) = true
    · simp [h, toggleBit_getLsbD_ne W s t a ha hat, toggleBit_getLsbD_ne W s t b hb hbt, toggleBit_self]
    · simp [h]

/-- Full complex-amplitude, measurement-based single-gate quantum semantics over $\mathbb{Z}[\omega][1/2]$:
    - `x` → Pauli-$X$
    - `cnot` → $\mathrm{CNOT}$
    - `toffoli` → exact 7-$T$ Clifford+T Toffoli decomposition (`applyToffoliCliffordT`)
    - `gidneyAnd` → exact 4-$T$ Gidney Clifford+T `AND` gadget (`applyGidneyAndCliffordT`)
    - `gidneyAndDg` → exact Gidney measurement-based `H + M_Z(m) + √2 + X^m + CZ^m` (`applyGidneyAndDgNormalized`). -/
def evalGateQuantum (W : Nat) (g : QGate) (m : Bool) (ψ : QState W) : QState W :=
  match g with
  | .x t => applyX W t ψ
  | .cnot c t => applyCNOT W c t ψ
  | .toffoli a b t => applyToffoliCliffordT W a b t ψ
  | .gidneyAnd a b t => applyGidneyAndCliffordT W a b t ψ
  | .gidneyAndDg a b t => applyGidneyAndDgNormalized W a b t m ψ

/-- Full complex-amplitude circuit evaluator threading a measurement outcome stream `ms : List Bool`
    (consuming one outcome bit per `gidneyAndDg` measurement, defaulting to `false` if exhausted). -/
def evalGatesQuantum (W : Nat) : List QGate → List Bool → QState W → QState W
  | [], _, ψ => ψ
  | .gidneyAndDg a b t :: gs, ms, ψ =>
      let m := ms.headD false
      evalGatesQuantum W gs ms.tail (applyGidneyAndDgNormalized W a b t m ψ)
  | g :: gs, ms, ψ =>
      evalGatesQuantum W gs ms (evalGateQuantum W g false ψ)

/-- Inductive proposition asserting that EVERY `gidneyAndDg` measurement executed along `gs`
    has exact Born probability $P(m) = \frac{1}{2}\lVert\psi\rVert^2$ for BOTH $m \in \{0,1\}$. -/
def allMeasurementsBornHalf (W : Nat) : List QGate → List Bool → QState W → Prop
  | [], _, _ => True
  | .gidneyAndDg a b t :: gs, ms, ψ =>
      (∀ m : Bool, totalProb W (gidneyAndDgPreNorm W t m ψ) = Dyc.half * totalProb W ψ) ∧
      allMeasurementsBornHalf W gs ms.tail (applyGidneyAndDgNormalized W a b t (ms.headD false) ψ)
  | g :: gs, ms, ψ =>
      allMeasurementsBornHalf W gs ms (evalGateQuantum W g false ψ)

private theorem QProg.all_iff_toList (f : QGate → Bool) (p : QProg) :
    p.all f = true ↔ ∀ g ∈ p.toList, f g = true := by
  induction p with
  | empty => simp [QProg.all, QProg.toList]
  | gate g => simp [QProg.all, QProg.toList]
  | seq a b iha ihb =>
    simp only [QProg.all, QProg.toList, Bool.and_eq_true, List.mem_append, iha, ihb]
    constructor
    · intro ⟨ha, hb⟩ g hg; rcases hg with h | h; exact ha g h; exact hb g h
    · intro h; exact ⟨fun g hg => h g (Or.inl hg), fun g hg => h g (Or.inr hg)⟩

private theorem evalGatesState_reverse_left (W : Nat) (gs : List QGate)
    (hwf : ∀ g ∈ gs, g.wf W = true) (s : BitVec W) :
    evalGatesState W gs.reverse (evalGatesState W gs s) = s := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.reverse_cons, evalGatesState, evalGatesState_append]
    rw [ih (fun x hx => hwf x (List.mem_cons_of_mem g hx))]
    exact evalGateState_involutive W g (hwf g (List.mem_cons_self ..)) s

private theorem evalGatesState_reverse_right (W : Nat) (gs : List QGate)
    (hwf : ∀ g ∈ gs, g.wf W = true) (s : BitVec W) :
    evalGatesState W gs (evalGatesState W gs.reverse s) = s := by
  have hrev := evalGatesState_reverse_left W gs.reverse
    (fun g hg => hwf g (List.mem_reverse.mp hg)) s
  simpa using hrev

private theorem andDg_post_zero_iff_pre (W a b t : Nat)
    (ht : t < W) (s : BitVec W) :
    (evalGateState W (.gidneyAndDg a b t) s).getLsbD t = false ↔
      s.getLsbD t = (s.getLsbD a && s.getLsbD b) := by
  simp only [evalGateState]
  cases (s.getLsbD a && s.getLsbD b)
  · simp
  · simp [toggleBit_getLsbD_self W s t ht]

/-- **Master Circuit-Level Complex Quantum Lifting Theorem (`evalGatesQuantum_exact`)**:
    For ANY well-formed circuit `gs`, ANY initial complex $W$-qubit superposition `ψ : QState W`
    supported on basis states satisfying `gidneyValidScalar W gs`, and ANY sequence of projective
    measurement outcomes `ms : List Bool`:
    1. Every basis amplitude is mapped with **EXACT $+1$ relative phase** (zero phase error):
       `∀ s, evalGatesQuantum W gs ms ψ (evalGatesState W gs s) = ψ s`
       and `∀ s', evalGatesQuantum W gs ms ψ s' = ψ (evalGatesState W gs.reverse s')`.
    2. Every Gidney `AND†` measurement along the circuit satisfies the exact Born-rule law
       `totalProb W (Π_{t,m} H_t ψ_k) = (1/2) * totalProb W ψ_k` for BOTH outcomes $m \in \{0,1\}$. -/
theorem evalGatesQuantum_exact (W : Nat) (gs : List QGate) (ms : List Bool) (ψ : QState W)
    (hwf : ∀ g ∈ gs, g.wf W = true)
    (hsupp : SupportedOn W (gidneyValidScalar W gs) ψ) :
    (∀ s' : BitVec W, evalGatesQuantum W gs ms ψ s' = ψ (evalGatesState W gs.reverse s')) ∧
    (∀ s : BitVec W, evalGatesQuantum W gs ms ψ (evalGatesState W gs s) = ψ s) ∧
    allMeasurementsBornHalf W gs ms ψ := by
  have hmain : ∀ (gs : List QGate) (ms : List Bool) (ψ : QState W),
      (∀ g ∈ gs, g.wf W = true) →
      SupportedOn W (gidneyValidScalar W gs) ψ →
      (∀ s' : BitVec W, evalGatesQuantum W gs ms ψ s' = ψ (evalGatesState W gs.reverse s')) ∧
      allMeasurementsBornHalf W gs ms ψ := by
    intro gs
    induction gs with
    | nil =>
      intro ms ψ _ _
      exact ⟨fun _ => rfl, trivial⟩
    | cons g gs ih =>
      intro ms ψ hwf' hsupp'
      have hgw : g.wf W = true := hwf' g (List.mem_cons_self ..)
      have hgsw : ∀ x ∈ gs, x.wf W = true := fun x hx => hwf' x (List.mem_cons_of_mem g hx)
      have hstep : ∀ (m : Bool),
          (∀ u : BitVec W, evalGateQuantum W g m ψ u = ψ (evalGateState W g u)) →
          SupportedOn W (gidneyValidScalar W gs) (evalGateQuantum W g m ψ) := by
        intro m hact u hu
        rw [hact u] at hu
        have hvalid := hsupp' (evalGateState W g u) hu
        have hinv := evalGateState_involutive W g hgw u
        cases g with
        | x _ => simpa [gidneyValidScalar, hinv] using hvalid
        | cnot _ _ => simpa [gidneyValidScalar, hinv] using hvalid
        | toffoli _ _ _ => simpa [gidneyValidScalar, hinv] using hvalid
        | gidneyAnd _ _ _ => simpa [gidneyValidScalar, hinv] using hvalid.2
        | gidneyAndDg _ _ _ => simpa [gidneyValidScalar, hinv] using hvalid.2
      cases g with
      | x t =>
        have hact : ∀ u, evalGateQuantum W (.x t) false ψ u = ψ (evalGateState W (.x t) u) := fun _ => rfl
        have ⟨heq, hborn⟩ := ih ms (evalGateQuantum W (.x t) false ψ) hgsw (hstep false hact)
        refine ⟨fun s' => ?_, hborn⟩
        simp only [evalGatesQuantum, List.reverse_cons, evalGatesState_append, evalGatesState]
        rw [heq s', hact]
      | cnot c t =>
        have hact : ∀ u, evalGateQuantum W (.cnot c t) false ψ u = ψ (evalGateState W (.cnot c t) u) := by
          intro u; simp only [evalGateQuantum, applyCNOT, evalGateState]
          cases u.getLsbD c <;> rfl
        have ⟨heq, hborn⟩ := ih ms (evalGateQuantum W (.cnot c t) false ψ) hgsw (hstep false hact)
        refine ⟨fun s' => ?_, hborn⟩
        simp only [evalGatesQuantum, List.reverse_cons, evalGatesState_append, evalGatesState]
        rw [heq s', hact]
      | toffoli a b t =>
        simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
        rcases hgw with ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hab⟩, hat⟩, hbt⟩
        have hact : ∀ u, evalGateQuantum W (.toffoli a b t) false ψ u = ψ (evalGateState W (.toffoli a b t) u) :=
          fun u => toffoli_cliffordT_exact W a b t ha hb ht hab hat hbt ψ u
        have ⟨heq, hborn⟩ := ih ms (evalGateQuantum W (.toffoli a b t) false ψ) hgsw (hstep false hact)
        refine ⟨fun s' => ?_, hborn⟩
        simp only [evalGatesQuantum, List.reverse_cons, evalGatesState_append, evalGatesState]
        rw [heq s', hact]
      | gidneyAnd a b t =>
        simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
        rcases hgw with ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hab⟩, hat⟩, hbt⟩
        have h0 : SupportedOn W (fun s => s.getLsbD t = false) ψ :=
          fun s hs => (hsupp' s hs).1
        have hact : ∀ u, evalGateQuantum W (.gidneyAnd a b t) false ψ u = ψ (evalGateState W (.gidneyAnd a b t) u) :=
          fun u => gidney_and_cliffordT_exact W a b t ha hb ht hab hat hbt ψ h0 u
        have ⟨heq, hborn⟩ := ih ms (evalGateQuantum W (.gidneyAnd a b t) false ψ) hgsw (hstep false hact)
        refine ⟨fun s' => ?_, hborn⟩
        simp only [evalGatesQuantum, List.reverse_cons, evalGatesState_append, evalGatesState]
        rw [heq s', hact]
      | gidneyAndDg a b t =>
        simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hgw
        rcases hgw with ⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, _⟩, hat⟩, hbt⟩
        have hpre : SupportedOn W (fun s => s.getLsbD t = (s.getLsbD a && s.getLsbD b)) ψ :=
          fun s hs => (andDg_post_zero_iff_pre W a b t ht s).mp (hsupp' s hs).1
        have hborn_here : ∀ m : Bool, totalProb W (gidneyAndDgPreNorm W t m ψ) = Dyc.half * totalProb W ψ :=
          fun m => gidney_and_dg_born_prob_half W a b t ha hb ht hat hbt m ψ hpre
        have hact : ∀ u, evalGateQuantum W (.gidneyAndDg a b t) (ms.headD false) ψ u =
            ψ (evalGateState W (.gidneyAndDg a b t) u) :=
          fun u => gidney_and_dg_post_state_exact W a b t ha hb ht hat hbt (ms.headD false) ψ hpre u
        have ⟨heq, hborn_rest⟩ :=
          ih ms.tail (applyGidneyAndDgNormalized W a b t (ms.headD false) ψ) hgsw (hstep (ms.headD false) hact)
        refine ⟨fun s' => ?_, ⟨hborn_here, hborn_rest⟩⟩
        simp only [evalGatesQuantum, List.reverse_cons, evalGatesState_append, evalGatesState]
        rw [heq s']
        exact hact _
  have ⟨h1, h3⟩ := hmain gs ms ψ hwf hsupp
  refine ⟨h1, fun s => ?_, h3⟩
  rw [h1 (evalGatesState W gs s), evalGatesState_reverse_left W gs hwf s]

/-! ### Part 8: Generic Superposition Lifting Theorems for $C_1$ and $C_2$ S-Box Oracles -/

/-- Valid $C_1$ input subspace $\mathrm{span}\{\ket{x, 0^8, 0^{W-16}}\}$. -/
def isC1Subspace8 (W : Nat) (s : BitVec W) : Prop :=
  ∃ x : BitVec 8, s = packState8 W x 0#8

/-- Valid $C_2$ input subspace $\mathrm{span}\{\ket{x, b, 0^{W-16}}\}$. -/
def isC2Subspace8 (W : Nat) (s : BitVec W) : Prop :=
  ∃ x b : BitVec 8, s = packState8 W x b

/-- Valid 6-bit $C_1$ input subspace $\mathrm{span}\{\ket{x, 0^6, 0^{W-12}}\}$. -/
def isC1Subspace6 (W : Nat) (s : BitVec W) : Prop :=
  ∃ x : BitVec 6, s = packState6 W x 0#6

/-- Valid 6-bit $C_2$ input subspace $\mathrm{span}\{\ket{x, b, 0^{W-12}}\}$. -/
def isC2Subspace6 (W : Nat) (s : BitVec W) : Prop :=
  ∃ x b : BitVec 6, s = packState6 W x b

/-- **Generic AES $C_1$ Complex Superposition Lifting Theorem**:
    For ANY well-formed circuit `c` verified by `verifyAesC1_sound`, ANY complex input
    superposition `ψ : QState c.width` supported on $\mathrm{span}\{\ket{x, 0^8, 0^{W-16}}\}$,
    and ANY measurement outcome stream `ms : List Bool`, the full Clifford+T + measurement +
    feedforward circuit maps $\sum_x \psi(x,0,0)\ket{x,0,0} \mapsto \sum_x \psi(x,0,0)\ket{x, S_{\mathrm{AES}}(x), 0}$
    with exact $+1$ relative phase, clean $|0\rangle$ ancillas, and exact $1/2$ Born probabilities
    at every Gidney `AND†` measurement. -/
theorem liftAesC1_quantum (c : QCircuit)
    (hwf : c.wf = true)
    (hcorr : ∀ x : BitVec 8,
      gidneyValidScalar c.width c.prog.toList (packState8 c.width x 0#8) ∧
      evalGatesState c.width c.prog.toList (packState8 c.width x 0#8) =
        packState8 c.width x (aesSbox x))
    (ms : List Bool) (ψ : QState c.width)
    (hsupp : SupportedOn c.width (isC1Subspace8 c.width) ψ) :
    (∀ x : BitVec 8,
      evalGatesQuantum c.width c.prog.toList ms ψ (packState8 c.width x (aesSbox x)) =
        ψ (packState8 c.width x 0#8)) ∧
    (∀ s' : BitVec c.width,
      (∀ x : BitVec 8, s' ≠ packState8 c.width x (aesSbox x)) →
      evalGatesQuantum c.width c.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf c.width c.prog.toList ms ψ := by
  have hwfL : ∀ g ∈ c.prog.toList, g.wf c.width = true :=
    (QProg.all_iff_toList (QGate.wf c.width) c.prog).mp hwf
  have hvalid : SupportedOn c.width (gidneyValidScalar c.width c.prog.toList) ψ := by
    intro s hs
    rcases hsupp s hs with ⟨x, rfl⟩
    exact (hcorr x).1
  have ⟨hrev, hfwd, hborn⟩ := evalGatesQuantum_exact c.width c.prog.toList ms ψ hwfL hvalid
  refine ⟨fun x => ?_, fun s' hne => ?_, hborn⟩
  · rw [← (hcorr x).2]; exact hfwd (packState8 c.width x 0#8)
  · rw [hrev s']
    by_cases hz : ψ (evalGatesState c.width c.prog.toList.reverse s') = 0
    · exact hz
    · rcases hsupp _ hz with ⟨x, hx⟩
      have hback : s' = evalGatesState c.width c.prog.toList (packState8 c.width x 0#8) := by
        rw [← hx, evalGatesState_reverse_right c.width c.prog.toList hwfL s']
      rw [(hcorr x).2] at hback
      exact absurd hback (hne x)

/-- **Generic AES $C_2$ Complex Superposition Lifting Theorem**:
    For ANY well-formed circuit `c` verified by `verifyAesC2_sound`, ANY arbitrary entangled
    complex superposition `ψ : QState c.width` supported on $\mathrm{span}\{\ket{x, b, 0^{W-16}}\}$,
    and ANY measurement outcome stream `ms : List Bool`, the full Clifford+T + measurement +
    feedforward circuit maps $\sum_{x,b} \psi(x,b,0)\ket{x,b,0} \mapsto \sum_{x,b} \psi(x,b,0)\ket{x, b\oplus S_{\mathrm{AES}}(x), 0}$
    with exact $+1$ relative phase, zero ancilla entanglement, and exact $1/2$ Born probabilities. -/
theorem liftAesC2_quantum (c : QCircuit)
    (hwf : c.wf = true)
    (hcorr : ∀ x b : BitVec 8,
      gidneyValidScalar c.width c.prog.toList (packState8 c.width x b) ∧
      evalGatesState c.width c.prog.toList (packState8 c.width x b) =
        packState8 c.width x (b ^^^ aesSbox x))
    (ms : List Bool) (ψ : QState c.width)
    (hsupp : SupportedOn c.width (isC2Subspace8 c.width) ψ) :
    (∀ x b : BitVec 8,
      evalGatesQuantum c.width c.prog.toList ms ψ (packState8 c.width x (b ^^^ aesSbox x)) =
        ψ (packState8 c.width x b)) ∧
    (∀ s' : BitVec c.width,
      (∀ x b : BitVec 8, s' ≠ packState8 c.width x b) →
      evalGatesQuantum c.width c.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf c.width c.prog.toList ms ψ := by
  have hwfL : ∀ g ∈ c.prog.toList, g.wf c.width = true :=
    (QProg.all_iff_toList (QGate.wf c.width) c.prog).mp hwf
  have hvalid : SupportedOn c.width (gidneyValidScalar c.width c.prog.toList) ψ := by
    intro s hs
    rcases hsupp s hs with ⟨x, b, rfl⟩
    exact (hcorr x b).1
  have ⟨hrev, hfwd, hborn⟩ := evalGatesQuantum_exact c.width c.prog.toList ms ψ hwfL hvalid
  refine ⟨fun x b => ?_, fun s' hne => ?_, hborn⟩
  · rw [← (hcorr x b).2]; exact hfwd (packState8 c.width x b)
  · rw [hrev s']
    by_cases hz : ψ (evalGatesState c.width c.prog.toList.reverse s') = 0
    · exact hz
    · rcases hsupp _ hz with ⟨x, b, hx⟩
      have hback : s' = evalGatesState c.width c.prog.toList (packState8 c.width x b) := by
        rw [← hx, evalGatesState_reverse_right c.width c.prog.toList hwfL s']
      rw [(hcorr x b).2] at hback
      exact absurd hback (hne x (b ^^^ aesSbox x))

/-- **Generic Dillon (2010) 6-Bit APN $C_1$ Complex Superposition Lifting Theorem**. -/
theorem liftDillonC1_quantum (c : QCircuit)
    (hwf : c.wf = true)
    (hcorr : ∀ x : BitVec 6,
      gidneyValidScalar c.width c.prog.toList (packState6 c.width x 0#6) ∧
      evalGatesState c.width c.prog.toList (packState6 c.width x 0#6) =
        packState6 c.width x (dillon2010Sbox x))
    (ms : List Bool) (ψ : QState c.width)
    (hsupp : SupportedOn c.width (isC1Subspace6 c.width) ψ) :
    (∀ x : BitVec 6,
      evalGatesQuantum c.width c.prog.toList ms ψ (packState6 c.width x (dillon2010Sbox x)) =
        ψ (packState6 c.width x 0#6)) ∧
    (∀ s' : BitVec c.width,
      (∀ x : BitVec 6, s' ≠ packState6 c.width x (dillon2010Sbox x)) →
      evalGatesQuantum c.width c.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf c.width c.prog.toList ms ψ := by
  have hwfL : ∀ g ∈ c.prog.toList, g.wf c.width = true :=
    (QProg.all_iff_toList (QGate.wf c.width) c.prog).mp hwf
  have hvalid : SupportedOn c.width (gidneyValidScalar c.width c.prog.toList) ψ := by
    intro s hs
    rcases hsupp s hs with ⟨x, rfl⟩
    exact (hcorr x).1
  have ⟨hrev, hfwd, hborn⟩ := evalGatesQuantum_exact c.width c.prog.toList ms ψ hwfL hvalid
  refine ⟨fun x => ?_, fun s' hne => ?_, hborn⟩
  · rw [← (hcorr x).2]; exact hfwd (packState6 c.width x 0#6)
  · rw [hrev s']
    by_cases hz : ψ (evalGatesState c.width c.prog.toList.reverse s') = 0
    · exact hz
    · rcases hsupp _ hz with ⟨x, hx⟩
      have hback : s' = evalGatesState c.width c.prog.toList (packState6 c.width x 0#6) := by
        rw [← hx, evalGatesState_reverse_right c.width c.prog.toList hwfL s']
      rw [(hcorr x).2] at hback
      exact absurd hback (hne x)

/-- **Generic Dillon (2010) 6-Bit APN $C_2$ Complex Superposition Lifting Theorem**. -/
theorem liftDillonC2_quantum (c : QCircuit)
    (hwf : c.wf = true)
    (hcorr : ∀ x b : BitVec 6,
      gidneyValidScalar c.width c.prog.toList (packState6 c.width x b) ∧
      evalGatesState c.width c.prog.toList (packState6 c.width x b) =
        packState6 c.width x (b ^^^ dillon2010Sbox x))
    (ms : List Bool) (ψ : QState c.width)
    (hsupp : SupportedOn c.width (isC2Subspace6 c.width) ψ) :
    (∀ x b : BitVec 6,
      evalGatesQuantum c.width c.prog.toList ms ψ (packState6 c.width x (b ^^^ dillon2010Sbox x)) =
        ψ (packState6 c.width x b)) ∧
    (∀ s' : BitVec c.width,
      (∀ x b : BitVec 6, s' ≠ packState6 c.width x b) →
      evalGatesQuantum c.width c.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf c.width c.prog.toList ms ψ := by
  have hwfL : ∀ g ∈ c.prog.toList, g.wf c.width = true :=
    (QProg.all_iff_toList (QGate.wf c.width) c.prog).mp hwf
  have hvalid : SupportedOn c.width (gidneyValidScalar c.width c.prog.toList) ψ := by
    intro s hs
    rcases hsupp s hs with ⟨x, b, rfl⟩
    exact (hcorr x b).1
  have ⟨hrev, hfwd, hborn⟩ := evalGatesQuantum_exact c.width c.prog.toList ms ψ hwfL hvalid
  refine ⟨fun x b => ?_, fun s' hne => ?_, hborn⟩
  · rw [← (hcorr x b).2]; exact hfwd (packState6 c.width x b)
  · rw [hrev s']
    by_cases hz : ψ (evalGatesState c.width c.prog.toList.reverse s') = 0
    · exact hz
    · rcases hsupp _ hz with ⟨x, b, hx⟩
      have hback : s' = evalGatesState c.width c.prog.toList (packState6 c.width x b) := by
        rw [← hx, evalGatesState_reverse_right c.width c.prog.toList hwfL s']
      rw [(hcorr x b).2] at hback
      exact absurd hback (hne x (b ^^^ dillon2010Sbox x))

end QuantumAES
