import QuantumAES.Standards

/-!
# Pure-Kernel Reversible Quantum Circuit Semantics & Sound Bit-Sliced Verification

Provides 100% end-to-end zero-gap formalization of reversible quantum circuits over
`{X, CNOT, Toffoli, AND, AND_dg}` in pure-kernel Lean 4.37.0:
1. Exact scalar computational-basis semantics `evalGatesState : List QGate → BitVec W → BitVec W`.
2. Exact scalar Gidney `|0⟩`-target soundness predicate `gidneyValidScalar` requiring that
   every `AND` target is identically `0` before execution and every `AND_dg` target returns
   to `0` after execution.
3. Unified bit-sliced symbolic evaluator (`runSym`) supporting both `C1` (zero-initialized
   output) and `C2` (arbitrary initial output register `b : BitVec n`, including dirty-ancilla
   parity cancellation such as `W = 20`), with a complete kernel soundness proof (`runSym_sound`)
   yielding universal `∀ x : BitVec n` (`C1`) and `∀ x b : BitVec n` (`C2`) theorems.
4. Exact resource accounting (`countX`, `countCNOT`, `countToffoli`, `countAnd`, `countAndDg`,
   `toffoliDepth`, `fullDepth`, `gidneyTCount`, `gidneyCliffordTMetrics`).
-/

namespace QuantumAES

private theorem testBit_false_of_lt {a k : Nat} (h : a < 2 ^ k) : a.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

/-! ### Reversible Quantum Gates & Circuits -/

inductive QGate where
  | x (t : Nat)
  | cnot (c t : Nat)
  | toffoli (c1 c2 t : Nat)
  | gidneyAnd (c1 c2 t : Nat)
  | gidneyAndDg (c1 c2 t : Nat)
  deriving Repr, DecidableEq, BEq

/-- Balanced binary-tree program representation for `O(log |gates|)` kernel reduction depth,
    provably equivalent to flat `List QGate` semantics via `evalProgState_eq_evalGatesState`. -/
inductive QProg where
  | empty
  | gate (g : QGate)
  | seq (a b : QProg)
  deriving Repr, DecidableEq, BEq

def QProg.ofList : List QGate → QProg
  | [] => .empty
  | [g] => .gate g
  | g :: gs => .seq (.gate g) (QProg.ofList gs)

def QProg.toList : QProg → List QGate
  | .empty => []
  | .gate g => [g]
  | .seq a b => a.toList ++ b.toList

structure QCircuit where
  width : Nat
  prog  : QProg
  deriving Repr, DecidableEq, BEq

/-- Strict wire bounds and pairwise distinctness per gate. -/
def QGate.wf (W : Nat) : QGate → Bool
  | .x t => t < W
  | .cnot c t => c < W && t < W && c != t
  | .toffoli c1 c2 t => c1 < W && c2 < W && t < W && c1 != c2 && c1 != t && c2 != t
  | .gidneyAnd c1 c2 t => c1 < W && c2 < W && t < W && c1 != c2 && c1 != t && c2 != t
  | .gidneyAndDg c1 c2 t => c1 < W && c2 < W && t < W && c1 != c2 && c1 != t && c2 != t

def QProg.all (f : QGate → Bool) : QProg → Bool
  | .empty => true
  | .gate g => f g
  | .seq a b => a.all f && b.all f

private def strictNat (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

private def strictBV {w : Nat} (v : BitVec w) (k : BitVec w → α) : α :=
  match v with
  | ⟨⟨n, h⟩⟩ =>
    match n with
    | 0 => k ⟨⟨0, h⟩⟩
    | m + 1 => k ⟨⟨m + 1, h⟩⟩

private theorem strictBV_eq {w : Nat} (v : BitVec w) (k : BitVec w → α) :
    strictBV v k = k v := by
  rcases v with ⟨⟨n, h⟩⟩
  cases n <;> rfl

private def QProg.sum (f : QGate → Nat) : QProg → Nat
  | .empty => 0
  | .gate g => f g
  | .seq a b => a.sum f + b.sum f

def QCircuit.wf (c : QCircuit) : Bool :=
  c.prog.all (QGate.wf c.width)

def QCircuit.isUnitaryNCT (c : QCircuit) : Bool :=
  c.prog.all fun g =>
    match g with
    | .x _ | .cnot _ _ | .toffoli _ _ _ => true
    | .gidneyAnd _ _ _ | .gidneyAndDg _ _ _ => false

def QCircuit.isGidneyAnd (c : QCircuit) : Bool :=
  c.prog.all fun g =>
    match g with
    | .x _ | .cnot _ _ | .gidneyAnd _ _ _ | .gidneyAndDg _ _ _ => true
    | .toffoli _ _ _ => false

/-! ### Exact Scalar Computational-Basis Quantum Circuit Semantics -/

/-- Flip qubit `t` in a `W`-qubit computational basis state. -/
def toggleBit (W : Nat) (s : BitVec W) (t : Nat) : BitVec W :=
  s ^^^ BitVec.ofNat W (1 <<< t)

theorem toggleBit_getLsbD (W : Nat) (s : BitVec W) (t i : Nat) (hi : i < W) :
    (toggleBit W s t).getLsbD i = if i = t then !s.getLsbD i else s.getLsbD i := by
  unfold toggleBit
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
  by_cases h : i = t
  · subst h
    simp
  · by_cases hge : t ≤ i
    · have hlt : 1 < 2 ^ (i - t) := by
        have hpos : 1 ≤ i - t := by omega
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ (i - t) := Nat.pow_le_pow_right (by omega) hpos
      have htb : Nat.testBit 1 (i - t) = false := testBit_false_of_lt hlt
      simp [h, hge, htb]
    · simp [h, hge]

/-- Exact scalar action of a single reversible gate on a `W`-qubit basis state. -/
def evalGateState (W : Nat) (g : QGate) (s : BitVec W) : BitVec W :=
  match g with
  | .x t => toggleBit W s t
  | .cnot c t => if s.getLsbD c then toggleBit W s t else s
  | .toffoli c1 c2 t => if s.getLsbD c1 && s.getLsbD c2 then toggleBit W s t else s
  | .gidneyAnd c1 c2 t => if s.getLsbD c1 && s.getLsbD c2 then toggleBit W s t else s
  | .gidneyAndDg c1 c2 t => if s.getLsbD c1 && s.getLsbD c2 then toggleBit W s t else s

/-- Exact scalar action of a gate list on a `W`-qubit basis state. -/
def evalGatesState (W : Nat) : List QGate → BitVec W → BitVec W
  | [], s => s
  | g :: gs, s => evalGatesState W gs (evalGateState W g s)

theorem evalGatesState_append (W : Nat) (l1 l2 : List QGate) (s : BitVec W) :
    evalGatesState W (l1 ++ l2) s = evalGatesState W l2 (evalGatesState W l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih (evalGateState W g s)

/-- Exact scalar Gidney `|0⟩`-target soundness invariant:
    every `gidneyAnd` executes on a strictly `0` target qubit, and every `gidneyAndDg`
    uncomputes its target qubit cleanly back to `0`. -/
def gidneyValidScalar (W : Nat) : List QGate → BitVec W → Prop
  | [], _ => True
  | .gidneyAnd c1 c2 t :: gs, s =>
      s.getLsbD t = false ∧ gidneyValidScalar W gs (evalGateState W (.gidneyAnd c1 c2 t) s)
  | .gidneyAndDg c1 c2 t :: gs, s =>
      (evalGateState W (.gidneyAndDg c1 c2 t) s).getLsbD t = false ∧
      gidneyValidScalar W gs (evalGateState W (.gidneyAndDg c1 c2 t) s)
  | g :: gs, s =>
      gidneyValidScalar W gs (evalGateState W g s)

theorem gidneyValidScalar_append (W : Nat) (l1 l2 : List QGate) (s : BitVec W) :
    gidneyValidScalar W (l1 ++ l2) s ↔
      gidneyValidScalar W l1 s ∧ gidneyValidScalar W l2 (evalGatesState W l1 s) := by
  induction l1 generalizing s with
  | nil => simp [gidneyValidScalar, evalGatesState]
  | cons g gs ih =>
    cases g with
    | gidneyAnd c1 c2 t =>
      simp only [List.cons_append, gidneyValidScalar, evalGatesState, ih, and_assoc]
    | gidneyAndDg c1 c2 t =>
      simp only [List.cons_append, gidneyValidScalar, evalGatesState, ih, and_assoc]
    | x _ => exact ih _
    | cnot _ _ => exact ih _
    | toffoli _ _ _ => exact ih _

/-- Pack input `x : BitVec 8`, output register `y : BitVec 8`, and `W - 16` zero ancillas. -/
def packState8 (W : Nat) (x y : BitVec 8) : BitVec W :=
  BitVec.ofNat W (x.toNat ||| (y.toNat <<< 8))

/-- Pack input `x : BitVec 6`, output register `y : BitVec 6`, and `W - 12` zero ancillas. -/
def packState6 (W : Nat) (x y : BitVec 6) : BitVec W :=
  BitVec.ofNat W (x.toNat ||| (y.toNat <<< 6))

theorem packState8_getLsbD (W : Nat) (x y : BitVec 8) (q : Nat) (hq : q < W) :
    (packState8 W x y).getLsbD q =
      if q < 8 then x.getLsbD q
      else if q < 16 then y.getLsbD (q - 8)
      else false := by
  unfold packState8
  rw [BitVec.getLsbD_ofNat]
  simp only [hq, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h8 : q < 8
  · have hge : ¬(8 ≤ q) := by omega
    simp [h8, hge, BitVec.getLsbD]
  · have hx0 : x.toNat.testBit q = false :=
      testBit_false_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hge : 8 ≤ q := by omega
    by_cases h16 : q < 16
    · simp [h8, h16, hge, hx0, BitVec.getLsbD]
    · have hy0 : y.toNat.testBit (q - 8) = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h8, h16, hge, hx0, hy0]

theorem packState6_getLsbD (W : Nat) (x y : BitVec 6) (q : Nat) (hq : q < W) :
    (packState6 W x y).getLsbD q =
      if q < 6 then x.getLsbD q
      else if q < 12 then y.getLsbD (q - 6)
      else false := by
  unfold packState6
  rw [BitVec.getLsbD_ofNat]
  simp only [hq, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases h6 : q < 6
  · have hge : ¬(6 ≤ q) := by omega
    simp [h6, hge, BitVec.getLsbD]
  · have hx0 : x.toNat.testBit q = false :=
      testBit_false_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
    have hge : 6 ≤ q := by omega
    by_cases h12 : q < 12
    · simp [h6, h12, hge, hx0, BitVec.getLsbD]
    · have hy0 : y.toNat.testBit (q - 6) = false :=
        testBit_false_of_lt (Nat.lt_of_lt_of_le y.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h6, h12, hge, hx0, hy0]

/-! ### Depth-7 Balanced Binary Tree (`O(7)` Kernel Lookup & Update for `W ≤ 128`) -/

inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)

def BTree.balanced : Nat → BTree α → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.balanced d ∧ r.balanced d
  | _, _ => False

def BTree.build : (d : Nat) → (Nat → α) → BTree α
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (BTree.build d (fun k => f (2 * k))) (BTree.build d (fun k => f (2 * k + 1)))

def BTree.get : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

def BTree.set (idx : Nat) (val : α) : BTree α → BTree α
  | .leaf _ => .leaf val
  | .node l r =>
    if idx % 2 == 0 then
      match l.set (idx / 2) val with
      | .leaf v => .node (.leaf v) r
      | .node a b => .node (.node a b) r
    else
      match r.set (idx / 2) val with
      | .leaf v => .node l (.leaf v)
      | .node a b => .node l (.node a b)

private theorem BTree.set_node_left (idx : Nat) (val : α) (l r : BTree α) (h : (idx % 2 == 0) = true) :
    BTree.set idx val (.node l r) = .node (l.set (idx / 2) val) r := by
  simp only [BTree.set, h, ↓reduceIte]
  cases l.set (idx / 2) val <;> rfl

private theorem BTree.set_node_right (idx : Nat) (val : α) (l r : BTree α) (h : (idx % 2 == 0) = false) :
    BTree.set idx val (.node l r) = .node l (r.set (idx / 2) val) := by
  simp only [BTree.set, h, Bool.false_eq_true, ↓reduceIte]
  cases r.set (idx / 2) val <;> rfl

theorem BTree.build_balanced (d : Nat) (f : Nat → α) : (BTree.build d f).balanced d := by
  induction d generalizing f with
  | zero => trivial
  | succ k ih => exact ⟨ih _, ih _⟩

theorem BTree.set_balanced {d : Nat} {t : BTree α} (hb : t.balanced d) (idx : Nat) (v : α) :
    (t.set idx v).balanced d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf _ => trivial
    | node _ _ => exact False.elim hb
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hb
    | node l r =>
      cases hc : (idx % 2 == 0)
      · rw [BTree.set_node_right _ _ _ _ hc]
        exact ⟨hb.1, ih hb.2 _⟩
      · rw [BTree.set_node_left _ _ _ _ hc]
        exact ⟨ih hb.1 _, hb.2⟩

theorem BTree.get_build (d : Nat) (f : Nat → α) (idx : Nat) (h : idx < 2 ^ d) :
    (BTree.build d f).get idx = f idx := by
  induction d generalizing f idx with
  | zero =>
    have h0 : idx = 0 := by simp at h; omega
    subst h0; rfl
  | succ k ih =>
    simp only [BTree.build, BTree.get]
    have hdiv : idx / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at h; omega
    split
    · rename_i heq
      simp only [beq_iff_eq] at heq
      rw [ih _ (idx / 2) hdiv]
      congr 1; omega
    · rename_i hne
      simp only [beq_iff_eq] at hne
      rw [ih _ (idx / 2) hdiv]
      congr 1; omega

theorem BTree.get_set_eq {d : Nat} {t : BTree α} (hb : t.balanced d) (idx : Nat) (v : α) :
    (t.set idx v).get idx = v := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf _ => rfl
    | node _ _ => exact False.elim hb
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hb
    | node l r =>
      cases hc : (idx % 2 == 0)
      · rw [BTree.set_node_right _ _ _ _ hc]; simp [BTree.get, hc, ih hb.2]
      · rw [BTree.set_node_left _ _ _ _ hc]; simp [BTree.get, hc, ih hb.1]

theorem BTree.get_set_ne {d : Nat} {t : BTree α} (hb : t.balanced d)
    (i idx : Nat) (hi : i < 2 ^ d) (hidx : idx < 2 ^ d) (hne : i ≠ idx) (v : α) :
    (t.set idx v).get i = t.get i := by
  induction d generalizing t i idx with
  | zero =>
    simp at hi hidx; omega
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hb
    | node l r =>
      rw [Nat.pow_succ] at hi hidx
      have hi2 : i / 2 < 2 ^ k := by omega
      have hidx2 : idx / 2 < 2 ^ k := by omega
      by_cases h1 : idx % 2 = 0 <;> by_cases h2 : i % 2 = 0
      · have h1b : (idx % 2 == 0) = true := beq_iff_eq.mpr h1
        have h2b : (i % 2 == 0) = true := beq_iff_eq.mpr h2
        rw [BTree.set_node_left _ _ _ _ h1b]
        simp only [BTree.get, h2b, ↓reduceIte]
        exact ih hb.1 (i / 2) (idx / 2) hi2 hidx2 (by omega)
      · have h1b : (idx % 2 == 0) = true := beq_iff_eq.mpr h1
        have h2b : (i % 2 == 0) = false := beq_eq_false_iff_ne.mpr h2
        rw [BTree.set_node_left _ _ _ _ h1b]
        simp only [BTree.get, h2b, Bool.false_eq_true, ↓reduceIte]
      · have h1b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.mpr h1
        have h2b : (i % 2 == 0) = true := beq_iff_eq.mpr h2
        rw [BTree.set_node_right _ _ _ _ h1b]
        simp only [BTree.get, h2b, ↓reduceIte]
      · have h1b : (idx % 2 == 0) = false := beq_eq_false_iff_ne.mpr h1
        have h2b : (i % 2 == 0) = false := beq_eq_false_iff_ne.mpr h2
        rw [BTree.set_node_right _ _ _ _ h1b]
        simp only [BTree.get, h2b, Bool.false_eq_true, ↓reduceIte]
        exact ih hb.2 (i / 2) (idx / 2) hi2 hidx2 (by omega)

/-! ### Bit-Vector Parity & Linear Mask Helpers -/

def parityBits (n : Nat) (v : BitVec n) : Nat → Bool
  | 0 => false
  | k + 1 => xor (v.getLsbD k) (parityBits n v k)

def parityBV (n : Nat) (v : BitVec n) : Bool := parityBits n v n

private theorem parityBits_zero (n k : Nat) : parityBits n 0#n k = false := by
  induction k with
  | zero => rfl
  | succ m ih => simp [parityBits, ih]

theorem parityBV_zero (n : Nat) : parityBV n 0#n = false := parityBits_zero n n

private theorem parityBits_xor (n k : Nat) (a b : BitVec n) :
    parityBits n (a ^^^ b) k = xor (parityBits n a k) (parityBits n b k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [parityBits, BitVec.getLsbD_xor, ih]
    cases a.getLsbD m <;> cases b.getLsbD m <;>
      cases parityBits n a m <;> cases parityBits n b m <;> rfl

theorem parityBV_xor (n : Nat) (a b : BitVec n) :
    parityBV n (a ^^^ b) = xor (parityBV n a) (parityBV n b) :=
  parityBits_xor n n a b

theorem parityBV_and_xor (n : Nat) (b m1 m2 : BitVec n) :
    parityBV n (b &&& (m1 ^^^ m2)) = xor (parityBV n (b &&& m1)) (parityBV n (b &&& m2)) := by
  have h : b &&& (m1 ^^^ m2) = (b &&& m1) ^^^ (b &&& m2) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases b.getLsbD i <;> cases m1.getLsbD i <;> cases m2.getLsbD i <;> rfl
  rw [h, parityBV_xor]

private theorem parityBits_and_single (n k : Nat) (hk : k ≤ n) (b : BitVec n) (j : Nat) :
    parityBits n (b &&& BitVec.ofNat n (1 <<< j)) k = if j < k then b.getLsbD j else false := by
  induction k with
  | zero => simp [parityBits]
  | succ m ih =>
    simp only [parityBits, ih (by omega), BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
      show m < n by omega, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    by_cases hjm : j = m
    · subst hjm
      simp
    · by_cases hlt : j < m
      · have hle : j ≤ m := by omega
        have hlt1 : 1 < 2 ^ (m - j) := by
          have hpos : 1 ≤ m - j := by omega
          calc 1 < 2 ^ 1 := by decide
            _ ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by omega) hpos
        have htb : Nat.testBit 1 (m - j) = false := testBit_false_of_lt hlt1
        have hltS : j < m + 1 := by omega
        simp [hlt, hltS, hle, htb]
      · have hnotle : ¬(j ≤ m) := by omega
        have hnotS : ¬(j < m + 1) := by omega
        simp [hlt, hnotle, hnotS]

theorem parityBV_and_single (n : Nat) (b : BitVec n) (j : Nat) (hj : j < n) :
    parityBV n (b &&& BitVec.ofNat n (1 <<< j)) = b.getLsbD j := by
  unfold parityBV
  rw [parityBits_and_single n n (Nat.le_refl _) b j]
  simp [hj]

/-! ### Unified Bit-Sliced Symbolic Quantum State (`SymState n`) & Soundness Proof -/

structure SymState (n : Nat) where
  bits  : BTree (BitVec (2 ^ n))
  masks : BTree (BitVec n)

def SymState.balanced (st : SymState n) : Prop :=
  st.bits.balanced 7 ∧ st.masks.balanced 7

/-- Concrete Boolean value of wire `q` represented by symbolic state `st` at `(x, b)`. -/
def SymState.interp (st : SymState n) (x b : BitVec n) (q : Nat) : Bool :=
  xor ((st.bits.get q).getLsbD x.toNat) (parityBV n (b &&& st.masks.get q))

def SymState.matchesScalar (W : Nat) (st : SymState n) (x b : BitVec n) (s : BitVec W) : Prop :=
  ∀ q, q < W → s.getLsbD q = st.interp x b q

/-- Execute one gate symbolically on `st`, enforcing strict wire bounds, `C2` mask linearity,
    and strict `|0⟩`-target pre/postconditions on `gidneyAnd` / `gidneyAndDg`. -/
def stepSym (W : Nat) (pMask : BitVec n) (p : Bool) (st : SymState n) (g : QGate) :
    Option (SymState n) :=
  if !g.wf W then none
  else match g with
  | .x t =>
    strictBV (~~~(st.bits.get t)) fun bt =>
      some { st with bits := st.bits.set t bt }
  | .cnot c t =>
    strictBV (st.bits.get t ^^^ st.bits.get c) fun bt =>
    strictBV (st.masks.get t ^^^ st.masks.get c) fun mt =>
      some {
        bits  := st.bits.set t bt
        masks := st.masks.set t mt
      }
  | .toffoli c1 c2 t =>
    let m1 := st.masks.get c1
    let m2 := st.masks.get c2
    if (m1 == 0#n || m1 == pMask) && (m2 == 0#n || m2 == pMask) then
      let b1 := st.bits.get c1
      let b2 := st.bits.get c2
      let v1 := if m1 == 0#n then b1 else (if p then ~~~b1 else b1)
      let v2 := if m2 == 0#n then b2 else (if p then ~~~b2 else b2)
      strictBV (st.bits.get t ^^^ (v1 &&& v2)) fun bt =>
        some { st with bits := st.bits.set t bt }
    else none
  | .gidneyAnd c1 c2 t =>
    if st.masks.get c1 == 0#n && st.masks.get c2 == 0#n && st.masks.get t == 0#n && st.bits.get t == 0#(2 ^ n) then
      strictBV (st.bits.get c1 &&& st.bits.get c2) fun bt =>
        some { st with bits := st.bits.set t bt }
    else none
  | .gidneyAndDg c1 c2 t =>
    if st.masks.get c1 == 0#n && st.masks.get c2 == 0#n && st.masks.get t == 0#n &&
       (st.bits.get t ^^^ (st.bits.get c1 &&& st.bits.get c2)) == 0#(2 ^ n) then
      some { st with bits := st.bits.set t 0#(2 ^ n) }
    else none

/-- Execute a balanced `QProg` tree symbolically (`O(log |gates|)` recursion depth). -/
def runSymProg (W : Nat) (pMask : BitVec n) (p : Bool) (st : SymState n) :
    QProg → Option (SymState n)
  | .empty => some st
  | .gate g => stepSym W pMask p st g
  | .seq a b =>
    match runSymProg W pMask p st a with
    | none => none
    | some st' => runSymProg W pMask p st' b

private theorem stepSym_balanced {W n : Nat} {pMask : BitVec n} {p : Bool}
    {st st' : SymState n} {g : QGate}
    (hb : st.balanced) (hs : stepSym W pMask p st g = some st') :
    st'.balanced := by
  unfold stepSym at hs
  split at hs
  · cases hs
  · cases g with
    | x t =>
      simp only [strictBV_eq] at hs
      injection hs with hs; subst hs
      exact ⟨BTree.set_balanced hb.1 _ _, hb.2⟩
    | cnot c t =>
      simp only [strictBV_eq] at hs
      injection hs with hs; subst hs
      exact ⟨BTree.set_balanced hb.1 _ _, BTree.set_balanced hb.2 _ _⟩
    | toffoli c1 c2 t =>
      dsimp only at hs
      split at hs
      · simp only [strictBV_eq] at hs
        injection hs with hs; subst hs
        exact ⟨BTree.set_balanced hb.1 _ _, hb.2⟩
      · cases hs
    | gidneyAnd c1 c2 t =>
      dsimp only at hs
      split at hs
      · simp only [strictBV_eq] at hs
        injection hs with hs; subst hs
        exact ⟨BTree.set_balanced hb.1 _ _, hb.2⟩
      · cases hs
    | gidneyAndDg c1 c2 t =>
      dsimp only at hs
      split at hs
      · injection hs with hs; subst hs
        exact ⟨BTree.set_balanced hb.1 _ _, hb.2⟩
      · cases hs

private theorem stepSym_sound {W n : Nat} (hW : W ≤ 128)
    {pMask : BitVec n} {p : Bool} {x b : BitVec n} (hp : parityBV n (b &&& pMask) = p)
    {st st' : SymState n} {s : BitVec W} {g : QGate}
    (hb : st.balanced) (hm : st.matchesScalar W x b s)
    (hs : stepSym W pMask p st g = some st') :
    st'.matchesScalar W x b (evalGateState W g s) ∧
    (match g with
     | .gidneyAnd _ _ t => s.getLsbD t = false
     | .gidneyAndDg _ _ t => (evalGateState W g s).getLsbD t = false
     | _ => True) := by
  have hxlt : x.toNat < 2 ^ n := x.isLt
  have hzero_and : ∀ v : BitVec n, parityBV n (v &&& 0#n) = false := by
    intro v; rw [BitVec.and_zero, parityBV_zero]
  unfold stepSym at hs
  by_cases hwf : g.wf W = true
  · simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    cases g with
    | x t =>
      simp only [QGate.wf, decide_eq_true_eq] at hwf
      simp only [strictBV_eq] at hs
      injection hs with hs; subst hs
      refine ⟨fun q hq => ?_, trivial⟩
      simp only [evalGateState, toggleBit_getLsbD _ _ _ _ hq, SymState.interp]
      by_cases hqt : q = t
      · subst hqt
        rw [BTree.get_set_eq hb.1, BitVec.getLsbD_not, hm q hq, SymState.interp]
        simp only [hxlt, decide_true, Bool.true_and, ↓reduceIte]
        cases (st.bits.get q).getLsbD x.toNat <;> cases parityBV n (b &&& st.masks.get q) <;> rfl
      · rw [BTree.get_set_ne hb.1 q t (by omega) (by omega) hqt, hm q hq, SymState.interp]
        simp [hqt]
    | cnot c t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
      rcases hwf with ⟨⟨hcW, htW⟩, hct⟩
      simp only [strictBV_eq] at hs
      injection hs with hs; subst hs
      refine ⟨fun q hq => ?_, trivial⟩
      simp only [evalGateState, SymState.interp]
      by_cases hqt : q = t
      · subst hqt
        rw [BTree.get_set_eq hb.1, BTree.get_set_eq hb.2, BitVec.getLsbD_xor, parityBV_and_xor]
        have hsc := hm c hcW
        have hst := hm q hq
        simp only [SymState.interp] at hsc hst
        cases hctrl : s.getLsbD c
        · simp only [Bool.false_eq_true, ↓reduceIte, hst]
          rw [hctrl] at hsc
          cases h1 : (st.bits.get q).getLsbD x.toNat <;>
            cases h2 : (st.bits.get c).getLsbD x.toNat <;>
            cases h3 : parityBV n (b &&& st.masks.get q) <;>
            cases h4 : parityBV n (b &&& st.masks.get c) <;>
            simp [h2, h4] at hsc ⊢
        · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hst]
          rw [hctrl] at hsc
          cases h1 : (st.bits.get q).getLsbD x.toNat <;>
            cases h2 : (st.bits.get c).getLsbD x.toNat <;>
            cases h3 : parityBV n (b &&& st.masks.get q) <;>
            cases h4 : parityBV n (b &&& st.masks.get c) <;>
            simp [h2, h4] at hsc ⊢
      · rw [BTree.get_set_ne hb.1 q t (by omega) (by omega) hqt,
            BTree.get_set_ne hb.2 q t (by omega) (by omega) hqt]
        cases s.getLsbD c
        · exact hm q hq
        · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hqt, hm q hq, SymState.interp]
    | toffoli c1 c2 t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
      rcases hwf with ⟨⟨⟨⟨⟨hc1W, hc2W⟩, htW⟩, _⟩, _⟩, _⟩
      dsimp only at hs
      split at hs
      · rename_i hcond
        simp only [strictBV_eq] at hs
        injection hs with hs; subst hs
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
        have hctrl1 : (if st.masks.get c1 == 0#n then st.bits.get c1
            else if p then ~~~st.bits.get c1 else st.bits.get c1).getLsbD x.toNat = s.getLsbD c1 := by
          rw [hm c1 hc1W, SymState.interp]
          rcases hcond.1 with hm0 | hmp
          · simp only [hm0, beq_self_eq_true, ↓reduceIte, hzero_and, Bool.bne_false]
          · by_cases hm0 : st.masks.get c1 = 0#n
            · simp only [hm0, beq_self_eq_true, ↓reduceIte, hzero_and, Bool.bne_false]
            · have hne : (st.masks.get c1 == 0#n) = false := beq_eq_false_iff_ne.mpr hm0
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [hmp, hp]
              cases p <;> simp [hxlt]
        have hctrl2 : (if st.masks.get c2 == 0#n then st.bits.get c2
            else if p then ~~~st.bits.get c2 else st.bits.get c2).getLsbD x.toNat = s.getLsbD c2 := by
          rw [hm c2 hc2W, SymState.interp]
          rcases hcond.2 with hm0 | hmp
          · simp only [hm0, beq_self_eq_true, ↓reduceIte, hzero_and, Bool.bne_false]
          · by_cases hm0 : st.masks.get c2 = 0#n
            · simp only [hm0, beq_self_eq_true, ↓reduceIte, hzero_and, Bool.bne_false]
            · have hne : (st.masks.get c2 == 0#n) = false := beq_eq_false_iff_ne.mpr hm0
              simp only [hne, Bool.false_eq_true, ↓reduceIte]
              rw [hmp, hp]
              cases p <;> simp [hxlt]
        refine ⟨fun q hq => ?_, trivial⟩
        simp only [evalGateState, SymState.interp]
        by_cases hqt : q = t
        · subst hqt
          rw [BTree.get_set_eq hb.1, BitVec.getLsbD_xor, BitVec.getLsbD_and, hctrl1, hctrl2]
          have hst := hm q hq; simp only [SymState.interp] at hst
          cases hs1 : s.getLsbD c1 <;> cases hs2 : s.getLsbD c2
          · simp [hst]
          · simp [hst]
          · simp [hst]
          · simp only [Bool.and_self, ↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hst]
            cases (st.bits.get q).getLsbD x.toNat <;> cases parityBV n (b &&& st.masks.get q) <;> rfl
        · rw [BTree.get_set_ne hb.1 q t (by omega) (by omega) hqt]
          cases (s.getLsbD c1 && s.getLsbD c2)
          · exact hm q hq
          · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hqt, hm q hq, SymState.interp]
      · cases hs
    | gidneyAnd c1 c2 t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
      rcases hwf with ⟨⟨⟨⟨⟨hc1W, hc2W⟩, htW⟩, _⟩, _⟩, _⟩
      dsimp only at hs
      split at hs
      · rename_i hcond
        simp only [strictBV_eq] at hs
        injection hs with hs; subst hs
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hm1, hm2⟩, hmt⟩, hbt⟩
        have hst0 : s.getLsbD t = false := by
          rw [hm t htW, SymState.interp, hmt, hbt, hzero_and, BitVec.getLsbD_zero]; rfl
        have hsc1 : s.getLsbD c1 = (st.bits.get c1).getLsbD x.toNat := by
          rw [hm c1 hc1W, SymState.interp, hm1, hzero_and]; simp
        have hsc2 : s.getLsbD c2 = (st.bits.get c2).getLsbD x.toNat := by
          rw [hm c2 hc2W, SymState.interp, hm2, hzero_and]; simp
        refine ⟨fun q hq => ?_, hst0⟩
        simp only [evalGateState, SymState.interp]
        by_cases hqt : q = t
        · subst hqt
          rw [BTree.get_set_eq hb.1, BitVec.getLsbD_and, hmt, hzero_and, ← hsc1, ← hsc2]
          cases hs1 : s.getLsbD c1 <;> cases hs2 : s.getLsbD c2
          · simp [hst0]
          · simp [hst0]
          · simp [hst0]
          · simp [toggleBit_getLsbD _ _ _ _ hq, hst0]
        · rw [BTree.get_set_ne hb.1 q t (by omega) (by omega) hqt]
          cases (s.getLsbD c1 && s.getLsbD c2)
          · exact hm q hq
          · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hqt, hm q hq, SymState.interp]
      · cases hs
    | gidneyAndDg c1 c2 t =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hwf
      rcases hwf with ⟨⟨⟨⟨⟨hc1W, hc2W⟩, htW⟩, _⟩, _⟩, _⟩
      dsimp only at hs
      split at hs
      · rename_i hcond
        injection hs with hs; subst hs
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hm1, hm2⟩, hmt⟩, hzero⟩
        have hsc1 : s.getLsbD c1 = (st.bits.get c1).getLsbD x.toNat := by
          rw [hm c1 hc1W, SymState.interp, hm1, hzero_and]; simp
        have hsc2 : s.getLsbD c2 = (st.bits.get c2).getLsbD x.toNat := by
          rw [hm c2 hc2W, SymState.interp, hm2, hzero_and]; simp
        have hst : s.getLsbD t = (st.bits.get t).getLsbD x.toNat := by
          rw [hm t htW, SymState.interp, hmt, hzero_and]; simp
        have hbt_eq : (st.bits.get t).getLsbD x.toNat =
            ((st.bits.get c1).getLsbD x.toNat && (st.bits.get c2).getLsbD x.toNat) := by
          have hz := congrArg (fun v => v.getLsbD x.toNat) hzero
          simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hz
          cases h1 : (st.bits.get t).getLsbD x.toNat <;>
            cases h2 : ((st.bits.get c1).getLsbD x.toNat && (st.bits.get c2).getLsbD x.toNat) <;>
            simp_all
        have hst_and : s.getLsbD t = (s.getLsbD c1 && s.getLsbD c2) := by
          rw [hst, hbt_eq, ← hsc1, ← hsc2]
        have hpost0 : (evalGateState W (.gidneyAndDg c1 c2 t) s).getLsbD t = false := by
          simp only [evalGateState]
          cases hprod : (s.getLsbD c1 && s.getLsbD c2)
          · simp only [Bool.false_eq_true, ↓reduceIte, hst_and, hprod]
          · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ htW, hst_and, hprod]
            rfl
        refine ⟨fun q hq => ?_, hpost0⟩
        by_cases hqt : q = t
        · subst hqt
          rw [hpost0, SymState.interp, BTree.get_set_eq hb.1, hmt, hzero_and, BitVec.getLsbD_zero]
          rfl
        · simp only [evalGateState, SymState.interp]
          rw [BTree.get_set_ne hb.1 q t (by omega) (by omega) hqt]
          cases (s.getLsbD c1 && s.getLsbD c2)
          · exact hm q hq
          · simp only [↓reduceIte, toggleBit_getLsbD _ _ _ _ hq, hqt, hm q hq, SymState.interp]
      · cases hs
  · have hwfF : g.wf W = false := by cases h : g.wf W <;> simp_all
    simp [hwfF] at hs

private theorem runSymProg_balanced {W n : Nat} {pMask : BitVec n} {p : Bool}
    {st st' : SymState n} {prog : QProg}
    (hb : st.balanced) (hr : runSymProg W pMask p st prog = some st') :
    st'.balanced := by
  induction prog generalizing st st' with
  | empty =>
    simp only [runSymProg] at hr; injection hr with hr; subst hr; exact hb
  | gate g =>
    exact stepSym_balanced hb hr
  | seq a b iha ihb =>
    simp only [runSymProg] at hr
    cases ha : runSymProg W pMask p st a with
    | none => rw [ha] at hr; cases hr
    | some st1 =>
      rw [ha] at hr
      exact ihb (iha hb ha) hr

/-- **Master Soundness Theorem**: Symbolic execution on a balanced `QProg` proves BOTH exact
    flat-list scalar state equality (`evalGatesState W prog.toList`) AND strict `|0⟩`
    precondition/postcondition validity (`gidneyValidScalar W prog.toList`) on every `AND` / `AND_dg`. -/
theorem runSymProg_sound {W n : Nat} (hW : W ≤ 128)
    {pMask : BitVec n} {p : Bool} {x b : BitVec n} (hp : parityBV n (b &&& pMask) = p)
    {st st' : SymState n} {s : BitVec W} {prog : QProg}
    (hb : st.balanced) (hm : st.matchesScalar W x b s)
    (hr : runSymProg W pMask p st prog = some st') :
    gidneyValidScalar W prog.toList s ∧
    st'.matchesScalar W x b (evalGatesState W prog.toList s) := by
  induction prog generalizing st st' s with
  | empty =>
    simp only [runSymProg] at hr
    injection hr with hr; subst hr
    exact ⟨trivial, hm⟩
  | gate g =>
    have ⟨hm1, hgid⟩ := stepSym_sound hW hp hb hm hr
    refine ⟨?_, hm1⟩
    cases g with
    | gidneyAnd _ _ _ => exact ⟨hgid, trivial⟩
    | gidneyAndDg _ _ _ => exact ⟨hgid, trivial⟩
    | x _ => trivial
    | cnot _ _ => trivial
    | toffoli _ _ _ => trivial
  | seq a b iha ihb =>
    simp only [runSymProg] at hr
    cases ha : runSymProg W pMask p st a with
    | none => rw [ha] at hr; cases hr
    | some st1 =>
      rw [ha] at hr
      have hb1 := runSymProg_balanced hb ha
      have ⟨hvalA, hm1⟩ := iha hb hm ha
      have ⟨hvalB, hfin⟩ := ihb hb1 hm1 hr
      rw [QProg.toList, gidneyValidScalar_append, evalGatesState_append]
      exact ⟨⟨hvalA, hvalB⟩, hfin⟩

/-! ### Initial & Final Symbolic States for 8-Bit AES & 6-Bit Dillon (`C1` and `C2`) -/

/-- Truth-table slice for input bit `j` over `BitVec 8` (`256` inputs). -/
def inputSlice8 (j : Nat) : BitVec 256 :=
  orPow2 256 0 8 (fun k => if k.testBit j then BitVec.ofNat 256 (1 <<< k) else 0#256)

theorem inputSlice8_getLsbD (j : Nat) (hj : j < 8) :
    ∀ x : BitVec 8, (inputSlice8 j).getLsbD x.toNat = x.getLsbD j := by
  have h : allPow2 0 3 (fun bit =>
      let sl := inputSlice8 bit
      allBV 8 (fun x => sl.getLsbD x.toNat == x.getLsbD bit)) = true := by rfl
  intro x
  have hb := allPow2_sound 0 3 _ h j (Nat.zero_le _) (by omega)
  exact beq_iff_eq.mp (allBV_sound 8 _ hb x)

/-- Truth-table slice for input bit `j` over `BitVec 6` (`64` inputs). -/
def inputSlice6 (j : Nat) : BitVec 64 :=
  orPow2 64 0 6 (fun k => if k.testBit j then BitVec.ofNat 64 (1 <<< k) else 0#64)

theorem inputSlice6_getLsbD (j : Nat) (hj : j < 6) :
    ∀ x : BitVec 6, (inputSlice6 j).getLsbD x.toNat = x.getLsbD j := by
  have h : allPow2 0 3 (fun bit =>
      (bit >= 6) || (let sl := inputSlice6 bit
                     allBV 6 (fun x => sl.getLsbD x.toNat == x.getLsbD bit))) = true := by rfl
  intro x
  have hb := allPow2_sound 0 3 _ h j (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hge | hok
  · omega
  · exact beq_iff_eq.mp (allBV_sound 6 _ hok x)

def initSym8 (isC2 : Bool) : SymState 8 :=
  { bits  := BTree.build 7 (fun q => if q < 8 then inputSlice8 q else 0#256)
    masks := BTree.build 7 (fun q =>
      if isC2 && 8 ≤ q && q < 16 then BitVec.ofNat 8 (1 <<< (q - 8)) else 0#8) }

def initSym6 (isC2 : Bool) : SymState 6 :=
  { bits  := BTree.build 7 (fun q => if q < 6 then inputSlice6 q else 0#64)
    masks := BTree.build 7 (fun q =>
      if isC2 && 6 ≤ q && q < 12 then BitVec.ofNat 6 (1 <<< (q - 6)) else 0#6) }

theorem initSym8_balanced (isC2 : Bool) : (initSym8 isC2).balanced :=
  ⟨BTree.build_balanced 7 (fun q => if q < 8 then inputSlice8 q else 0#256),
   BTree.build_balanced 7 (fun q =>
     if isC2 && 8 ≤ q && q < 16 then BitVec.ofNat 8 (1 <<< (q - 8)) else 0#8)⟩

theorem initSym6_balanced (isC2 : Bool) : (initSym6 isC2).balanced :=
  ⟨BTree.build_balanced 7 (fun q => if q < 6 then inputSlice6 q else 0#64),
   BTree.build_balanced 7 (fun q =>
     if isC2 && 6 ≤ q && q < 12 then BitVec.ofNat 6 (1 <<< (q - 6)) else 0#6)⟩

theorem initSym8_matches_c1 {W : Nat} (hW : W ≤ 128) (x : BitVec 8) :
    (initSym8 false).matchesScalar W x 0#8 (packState8 W x 0#8) := by
  intro q hq
  rw [packState8_getLsbD W x 0#8 q hq, SymState.interp]
  simp only [initSym8, BTree.get_build 7 _ q (by omega), Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, BitVec.and_zero, parityBV_zero, Bool.bne_false]
  by_cases h8 : q < 8
  · simp [h8, inputSlice8_getLsbD q h8 x]
  · by_cases h16 : q < 16 <;> simp [h8, h16]

theorem initSym8_matches_c2 {W : Nat} (hW : W ≤ 128) (x b : BitVec 8) :
    (initSym8 true).matchesScalar W x b (packState8 W x b) := by
  intro q hq
  rw [packState8_getLsbD W x b q hq, SymState.interp]
  simp only [initSym8, BTree.get_build 7 _ q (by omega), Bool.true_and]
  by_cases h8 : q < 8
  · have hge : ¬(8 ≤ q) := by omega
    simp [h8, hge, inputSlice8_getLsbD q h8 x, parityBV_zero]
  · have hge : 8 ≤ q := by omega
    by_cases h16 : q < 16
    · simp only [h8, ↓reduceIte, hge, h16, decide_true, Bool.and_self, BitVec.getLsbD_zero,
        Bool.false_bne]
      exact (parityBV_and_single 8 b (q - 8) (by omega)).symm
    · simp [h8, h16, parityBV_zero]

theorem initSym6_matches_c1 {W : Nat} (hW : W ≤ 128) (x : BitVec 6) :
    (initSym6 false).matchesScalar W x 0#6 (packState6 W x 0#6) := by
  intro q hq
  rw [packState6_getLsbD W x 0#6 q hq, SymState.interp]
  simp only [initSym6, BTree.get_build 7 _ q (by omega), Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, BitVec.and_zero, parityBV_zero, Bool.bne_false]
  by_cases h6 : q < 6
  · simp [h6, inputSlice6_getLsbD q h6 x]
  · by_cases h12 : q < 12 <;> simp [h6, h12]

theorem initSym6_matches_c2 {W : Nat} (hW : W ≤ 128) (x b : BitVec 6) :
    (initSym6 true).matchesScalar W x b (packState6 W x b) := by
  intro q hq
  rw [packState6_getLsbD W x b q hq, SymState.interp]
  simp only [initSym6, BTree.get_build 7 _ q (by omega), Bool.true_and]
  by_cases h6 : q < 6
  · have hge : ¬(6 ≤ q) := by omega
    simp [h6, hge, inputSlice6_getLsbD q h6 x, parityBV_zero]
  · have hge : 6 ≤ q := by omega
    by_cases h12 : q < 12
    · simp only [h6, ↓reduceIte, hge, h12, decide_true, Bool.and_self, BitVec.getLsbD_zero,
        Bool.false_bne]
      exact (parityBV_and_single 6 b (q - 6) (by omega)).symm
    · simp [h6, h12, parityBV_zero]

/-- Check final symbolic state matches expected AES S-box output + input preservation + clean ancillas. -/
def checkFinalAes (W : Nat) (isC2 : Bool) (st : SymState 8) : Bool :=
  allPow2 0 7 (fun q =>
    if q ≥ W then true
    else
      let expBits :=
        if q < 8 then inputSlice8 q
        else if q < 16 then aesSboxSlice (q - 8)
        else 0#256
      let expMask :=
        if isC2 && 8 ≤ q && q < 16 then BitVec.ofNat 8 (1 <<< (q - 8)) else 0#8
      (st.bits.get q == expBits) && (st.masks.get q == expMask))

/-- Check final symbolic state matches expected Dillon (2010) S-box output + input preservation + clean ancillas. -/
def checkFinalDillon (W : Nat) (isC2 : Bool) (st : SymState 6) : Bool :=
  allPow2 0 7 (fun q =>
    if q ≥ W then true
    else
      let expBits :=
        if q < 6 then inputSlice6 q
        else if q < 12 then dillon2010Slice (q - 6)
        else 0#64
      let expMask :=
        if isC2 && 6 ≤ q && q < 12 then BitVec.ofNat 6 (1 <<< (q - 6)) else 0#6
      (st.bits.get q == expBits) && (st.masks.get q == expMask))

private theorem checkFinalAes_sound {W : Nat} (hW : W ≤ 128) (isC2 : Bool)
    {st : SymState 8} {x b : BitVec 8} {s : BitVec W}
    (hb0 : isC2 = false → b = 0#8)
    (hm : st.matchesScalar W x b s)
    (hc : checkFinalAes W isC2 st = true) :
    s = packState8 W x (b ^^^ aesSbox x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro q hq
  rw [hm q hq, SymState.interp, packState8_getLsbD W x (b ^^^ aesSbox x) q hq]
  have hq' := allPow2_sound 0 7 _ hc q (Nat.zero_le _) (by omega)
  have hnotge : ¬(q ≥ W) := by omega
  simp only [hnotge, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hq'
  rw [hq'.1, hq'.2]
  by_cases h8 : q < 8
  · have hge : ¬(8 ≤ q) := by omega
    simp [h8, hge, inputSlice8_getLsbD q h8 x, parityBV_zero]
  · have hge : 8 ≤ q := by omega
    by_cases h16 : q < 16
    · cases isC2
      · simp only [h8, ↓reduceIte, h16, BitVec.getLsbD_xor,
          aesSboxSlice_getLsbD (q - 8) (by omega) x, Bool.false_eq_true, false_and,
          BitVec.and_zero, parityBV_zero, hb0 rfl, BitVec.getLsbD_zero, Bool.bne_false,
          Bool.false_bne]
      · simp only [h8, ↓reduceIte, h16, hge, decide_true, and_self, BitVec.getLsbD_xor,
          aesSboxSlice_getLsbD (q - 8) (by omega) x, parityBV_and_single 8 b (q - 8) (by omega)]
        exact Bool.xor_comm _ _
    · simp [h8, h16, parityBV_zero]

private theorem checkFinalDillon_sound {W : Nat} (hW : W ≤ 128) (isC2 : Bool)
    {st : SymState 6} {x b : BitVec 6} {s : BitVec W}
    (hb0 : isC2 = false → b = 0#6)
    (hm : st.matchesScalar W x b s)
    (hc : checkFinalDillon W isC2 st = true) :
    s = packState6 W x (b ^^^ dillon2010Sbox x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro q hq
  rw [hm q hq, SymState.interp, packState6_getLsbD W x (b ^^^ dillon2010Sbox x) q hq]
  have hq' := allPow2_sound 0 7 _ hc q (Nat.zero_le _) (by omega)
  have hnotge : ¬(q ≥ W) := by omega
  simp only [hnotge, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hq'
  rw [hq'.1, hq'.2]
  by_cases h6 : q < 6
  · have hge : ¬(6 ≤ q) := by omega
    simp [h6, hge, inputSlice6_getLsbD q h6 x, parityBV_zero]
  · have hge : 6 ≤ q := by omega
    by_cases h12 : q < 12
    · cases isC2
      · simp only [h6, ↓reduceIte, h12, BitVec.getLsbD_xor,
          dillon2010Slice_getLsbD (q - 6) (by omega) x, Bool.false_eq_true, false_and,
          BitVec.and_zero, parityBV_zero, hb0 rfl, BitVec.getLsbD_zero, Bool.bne_false,
          Bool.false_bne]
      · simp only [h6, ↓reduceIte, h12, hge, decide_true, and_self, BitVec.getLsbD_xor,
          dillon2010Slice_getLsbD (q - 6) (by omega) x, parityBV_and_single 6 b (q - 6) (by omega)]
        exact Bool.xor_comm _ _
    · simp [h6, h12, parityBV_zero]

/-! ### Top-Level Pure-Kernel Decision Procedures & Universal Theorems -/

def verifyAesC1 (c : QCircuit) : Bool :=
  (c.width ≤ 128) &&
  match runSymProg c.width 0#8 false (initSym8 false) c.prog with
  | none => false
  | some st' => checkFinalAes c.width false st'

def verifyAesC2 (c : QCircuit) (pMask : BitVec 8) : Bool :=
  (c.width ≤ 128) &&
  (match runSymProg c.width pMask false (initSym8 true) c.prog with
   | none => false
   | some st' => checkFinalAes c.width true st') &&
  (if pMask == 0#8 then true
   else match runSymProg c.width pMask true (initSym8 true) c.prog with
   | none => false
   | some st' => checkFinalAes c.width true st')

def verifyDillonC1 (c : QCircuit) : Bool :=
  (c.width ≤ 128) &&
  match runSymProg c.width 0#6 false (initSym6 false) c.prog with
  | none => false
  | some st' => checkFinalDillon c.width false st'

def verifyDillonC2 (c : QCircuit) (pMask : BitVec 6) : Bool :=
  (c.width ≤ 128) &&
  (match runSymProg c.width pMask false (initSym6 true) c.prog with
   | none => false
   | some st' => checkFinalDillon c.width true st') &&
  (if pMask == 0#6 then true
   else match runSymProg c.width pMask true (initSym6 true) c.prog with
   | none => false
   | some st' => checkFinalDillon c.width true st')

/-- **Universal `C1` AES Soundness Theorem**:
    Proves for ALL `x : BitVec 8` that the quantum circuit preserves `x`, computes
    exact `aesSbox x` on wires `8..15`, leaves ALL ancillas `16..W-1` strictly `|0⟩`,
    and satisfies strict `|0⟩`-target pre/postconditions on every `AND` / `AND_dg`. -/
theorem verifyAesC1_sound (c : QCircuit) (h : verifyAesC1 c = true) :
    ∀ x : BitVec 8,
      gidneyValidScalar c.width c.prog.toList (packState8 c.width x 0#8) ∧
      evalGatesState c.width c.prog.toList (packState8 c.width x 0#8) =
        packState8 c.width x (aesSbox x) := by
  unfold verifyAesC1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hW, hrun⟩
  cases hr : runSymProg c.width 0#8 false (initSym8 false) c.prog with
  | none => rw [hr] at hrun; cases hrun
  | some st' =>
    rw [hr] at hrun
    intro x
    have hp : parityBV 8 (0#8 &&& 0#8) = false := by
      rw [BitVec.and_zero, parityBV_zero]
    have ⟨hval, hm⟩ := runSymProg_sound hW hp (initSym8_balanced false) (initSym8_matches_c1 hW x) hr
    have heq := checkFinalAes_sound hW false (fun _ => rfl) hm hrun
    simp only [BitVec.zero_xor] at heq
    exact ⟨hval, heq⟩

/-- **Universal `C2` AES Soundness Theorem (ALL `65,536` pairs `(x, b)`)**:
    Proves for ALL `x, b : BitVec 8` that the quantum circuit maps
    `|x⟩|b⟩|0^a⟩ ↦ |x⟩|b ⊕ aesSbox(x)⟩|0^a⟩` with 100% clean ancillas and strict
    `|0⟩`-target pre/postconditions on every `AND` / `AND_dg`. -/
theorem verifyAesC2_sound (c : QCircuit) (pMask : BitVec 8) (h : verifyAesC2 c pMask = true) :
    ∀ x b : BitVec 8,
      gidneyValidScalar c.width c.prog.toList (packState8 c.width x b) ∧
      evalGatesState c.width c.prog.toList (packState8 c.width x b) =
        packState8 c.width x (b ^^^ aesSbox x) := by
  unfold verifyAesC2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hW, hrunF⟩, hrunT⟩
  intro x b
  by_cases hp : parityBV 8 (b &&& pMask) = false
  · cases hr : runSymProg c.width pMask false (initSym8 true) c.prog with
    | none => rw [hr] at hrunF; cases hrunF
    | some st' =>
      rw [hr] at hrunF
      have ⟨hval, hm⟩ := runSymProg_sound hW hp (initSym8_balanced true) (initSym8_matches_c2 hW x b) hr
      exact ⟨hval, checkFinalAes_sound hW true (by intro hc; cases hc) hm hrunF⟩
  · have hpT : parityBV 8 (b &&& pMask) = true := by
      cases hval : parityBV 8 (b &&& pMask) <;> simp_all
    have hpmNe : pMask ≠ 0#8 := by
      intro h0; subst h0; rw [BitVec.and_zero, parityBV_zero] at hpT; cases hpT
    have hpmF : (pMask == 0#8) = false := beq_eq_false_iff_ne.mpr hpmNe
    simp only [hpmF, Bool.false_eq_true, ↓reduceIte] at hrunT
    cases hr : runSymProg c.width pMask true (initSym8 true) c.prog with
    | none => rw [hr] at hrunT; cases hrunT
    | some st' =>
      rw [hr] at hrunT
      have ⟨hval, hm⟩ := runSymProg_sound hW hpT (initSym8_balanced true) (initSym8_matches_c2 hW x b) hr
      exact ⟨hval, checkFinalAes_sound hW true (by intro hc; cases hc) hm hrunT⟩

/-- **Universal `C1` Dillon (2010) 6-Bit APN Soundness Theorem**. -/
theorem verifyDillonC1_sound (c : QCircuit) (h : verifyDillonC1 c = true) :
    ∀ x : BitVec 6,
      gidneyValidScalar c.width c.prog.toList (packState6 c.width x 0#6) ∧
      evalGatesState c.width c.prog.toList (packState6 c.width x 0#6) =
        packState6 c.width x (dillon2010Sbox x) := by
  unfold verifyDillonC1 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hW, hrun⟩
  cases hr : runSymProg c.width 0#6 false (initSym6 false) c.prog with
  | none => rw [hr] at hrun; cases hrun
  | some st' =>
    rw [hr] at hrun
    intro x
    have hp : parityBV 6 (0#6 &&& 0#6) = false := by
      rw [BitVec.and_zero, parityBV_zero]
    have ⟨hval, hm⟩ := runSymProg_sound hW hp (initSym6_balanced false) (initSym6_matches_c1 hW x) hr
    have heq := checkFinalDillon_sound hW false (fun _ => rfl) hm hrun
    simp only [BitVec.zero_xor] at heq
    exact ⟨hval, heq⟩

/-- **Universal `C2` Dillon (2010) 6-Bit APN Soundness Theorem (ALL `4,096` pairs `(x, b)`)**. -/
theorem verifyDillonC2_sound (c : QCircuit) (pMask : BitVec 6) (h : verifyDillonC2 c pMask = true) :
    ∀ x b : BitVec 6,
      gidneyValidScalar c.width c.prog.toList (packState6 c.width x b) ∧
      evalGatesState c.width c.prog.toList (packState6 c.width x b) =
        packState6 c.width x (b ^^^ dillon2010Sbox x) := by
  unfold verifyDillonC2 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hW, hrunF⟩, hrunT⟩
  intro x b
  by_cases hp : parityBV 6 (b &&& pMask) = false
  · cases hr : runSymProg c.width pMask false (initSym6 true) c.prog with
    | none => rw [hr] at hrunF; cases hrunF
    | some st' =>
      rw [hr] at hrunF
      have ⟨hval, hm⟩ := runSymProg_sound hW hp (initSym6_balanced true) (initSym6_matches_c2 hW x b) hr
      exact ⟨hval, checkFinalDillon_sound hW true (by intro hc; cases hc) hm hrunF⟩
  · have hpT : parityBV 6 (b &&& pMask) = true := by
      cases hval : parityBV 6 (b &&& pMask) <;> simp_all
    have hpmNe : pMask ≠ 0#6 := by
      intro h0; subst h0; rw [BitVec.and_zero, parityBV_zero] at hpT; cases hpT
    have hpmF : (pMask == 0#6) = false := beq_eq_false_iff_ne.mpr hpmNe
    simp only [hpmF, Bool.false_eq_true, ↓reduceIte] at hrunT
    cases hr : runSymProg c.width pMask true (initSym6 true) c.prog with
    | none => rw [hr] at hrunT; cases hrunT
    | some st' =>
      rw [hr] at hrunT
      have ⟨hval, hm⟩ := runSymProg_sound hW hpT (initSym6_balanced true) (initSym6_matches_c2 hW x b) hr
      exact ⟨hval, checkFinalDillon_sound hW true (by intro hc; cases hc) hm hrunT⟩

/-! ### Exact Resource Counters & Gidney Physical Clifford+T Width `W_CT` -/

def QCircuit.countX (c : QCircuit) : Nat :=
  c.prog.sum fun g => match g with | .x _ => 1 | _ => 0

def QCircuit.countCNOT (c : QCircuit) : Nat :=
  c.prog.sum fun g => match g with | .cnot _ _ => 1 | _ => 0

def QCircuit.countToffoli (c : QCircuit) : Nat :=
  c.prog.sum fun g => match g with | .toffoli _ _ _ => 1 | _ => 0

def QCircuit.countAnd (c : QCircuit) : Nat :=
  c.prog.sum fun g => match g with | .gidneyAnd _ _ _ => 1 | _ => 0

def QCircuit.countAndDg (c : QCircuit) : Nat :=
  c.prog.sum fun g => match g with | .gidneyAndDg _ _ _ => 1 | _ => 0

def QCircuit.gidneyTCount (c : QCircuit) : Nat := 4 * c.countAnd

private def btreeMax (d : Nat) (t : BTree Nat) : Nat :=
  match d, t with
  | 0, .leaf v => v
  | d' + 1, .node l r => Nat.max (btreeMax d' l) (btreeMax d' r)
  | _, _ => 0

private def QProg.foldBTree (f : BTree α → QGate → BTree α) (acc : BTree α) : QProg → BTree α
  | .empty => acc
  | .gate g => f acc g
  | .seq a b =>
    match a.foldBTree f acc with
    | .leaf v => b.foldBTree f (.leaf v)
    | .node l r => b.foldBTree f (.node l r)

/-- Exact parallel Toffoli / AND depth (`CNOT`, `X`, and `AND_dg` have depth `0`). -/
def QCircuit.toffoliDepth (c : QCircuit) : Nat :=
  let init := BTree.build 7 (fun _ => 0)
  let fin := c.prog.foldBTree (fun dp g =>
    match g with
    | .x _ => dp
    | .cnot a b =>
      strictNat (Nat.max (dp.get a) (dp.get b)) fun d =>
        (dp.set a d).set b d
    | .toffoli a b t | .gidneyAnd a b t =>
      strictNat (Nat.max (dp.get a) (Nat.max (dp.get b) (dp.get t)) + 1) fun d =>
        ((dp.set a d).set b d).set t d
    | .gidneyAndDg a b t =>
      strictNat (Nat.max (dp.get a) (Nat.max (dp.get b) (dp.get t))) fun d =>
        ((dp.set a d).set b d).set t d) init
  btreeMax 7 fin

/-- Exact full parallel gate depth across all gates. -/
def QCircuit.fullDepth (c : QCircuit) : Nat :=
  let init := BTree.build 7 (fun _ => 0)
  let fin := c.prog.foldBTree (fun dp g =>
    match g with
    | .x t =>
      strictNat (dp.get t + 1) fun d => dp.set t d
    | .cnot a b =>
      strictNat (Nat.max (dp.get a) (dp.get b) + 1) fun d =>
        (dp.set a d).set b d
    | .toffoli a b t | .gidneyAnd a b t | .gidneyAndDg a b t =>
      strictNat (Nat.max (dp.get a) (Nat.max (dp.get b) (dp.get t)) + 1) fun d =>
        ((dp.set a d).set b d).set t d) init
  btreeMax 7 fin

/-- Count zero bits in the low `W` bits of `mask` (balanced depth-7 tree). -/
private def countZeroBits (W : Nat) (mask : Nat) : Nat :=
  sumPow2 0 7 (fun q => if q < W && !mask.testBit q then 1 else 0)

/-- Per-layer Gidney AND accumulator: `(andCount, touchedBitmask, nonzeroBitmask)`. -/
private structure LayerAcc where
  cnt     : Nat
  touched : Nat
  nonzero : Nat

private structure GidneyAcc (n : Nat) where
  bits   : BTree (BitVec (2 ^ n))
  masks  : BTree (BitVec n)
  nzMask : Nat
  tLayer : BTree Nat
  layers : List LayerAcc

private def strictLayerAcc (l : LayerAcc) (k : LayerAcc → α) : α :=
  match l with
  | ⟨c, t, nz⟩ =>
    strictNat c fun c' =>
    strictNat t fun t' =>
    strictNat nz fun nz' =>
      k ⟨c', t', nz'⟩

private def strictLayers (ls : List LayerAcc) (k : List LayerAcc → α) : α :=
  match ls with
  | [] => k []
  | h :: tl =>
    strictLayerAcc h fun h' =>
    strictLayers tl fun tl' =>
      k (h' :: tl')

private def updateLayer (layers : List LayerAcc) (idx c1 c2 t nzMask : Nat) : List LayerAcc :=
  let bit := (1 <<< c1) ||| (1 <<< c2) ||| (1 <<< t)
  match layers, idx with
  | [], 0 => [{ cnt := 1, touched := bit, nonzero := nzMask }]
  | [], k + 1 => { cnt := 0, touched := 0, nonzero := 0 } :: updateLayer [] k c1 c2 t nzMask
  | h :: tl, 0 =>
    strictNat (h.cnt + 1) fun c' =>
    strictNat (h.touched ||| bit) fun t' =>
    strictNat (h.nonzero ||| nzMask) fun nz' =>
      { cnt := c', touched := t', nonzero := nz' } :: tl
  | h :: tl, k + 1 => h :: updateLayer tl k c1 c2 t nzMask

private def strictBTree (t : BTree α) (k : BTree α → β) : β :=
  match t with
  | .leaf v => k (.leaf v)
  | .node l r => k (.node l r)

private def stepGidneyAcc (n : Nat) : GidneyAcc n → QGate → GidneyAcc n
  | ⟨bits, masks, nzMask, tLayer, layers⟩, g =>
    match g with
    | .x t =>
      strictBV (~~~(bits.get t)) fun bt =>
      let isNz := (bt != 0) || (masks.get t != 0)
      strictNat (if isNz then nzMask ||| (1 <<< t) else nzMask &&& (nzMask ^^^ (1 <<< t))) fun nz' =>
      strictBTree (bits.set t bt) fun bits' =>
        ⟨bits', masks, nz', tLayer, layers⟩
    | .cnot a b =>
      strictBV (bits.get b ^^^ bits.get a) fun bb =>
      strictBV (masks.get b ^^^ masks.get a) fun mb =>
      let isNz := (bb != 0) || (mb != 0)
      strictNat (if isNz then nzMask ||| (1 <<< b) else nzMask &&& (nzMask ^^^ (1 <<< b))) fun nz' =>
      strictNat (Nat.max (tLayer.get a) (tLayer.get b)) fun d =>
      strictBTree (bits.set b bb) fun bits' =>
      strictBTree (masks.set b mb) fun masks' =>
      strictBTree ((tLayer.set a d).set b d) fun tl' =>
        ⟨bits', masks', nz', tl', layers⟩
    | .gidneyAnd c1 c2 t =>
      strictNat (Nat.max (tLayer.get c1) (Nat.max (tLayer.get c2) (tLayer.get t)) + 1) fun d =>
      strictLayers (updateLayer layers (d - 1) c1 c2 t nzMask) fun layers' =>
      strictBV (bits.get c1 &&& bits.get c2) fun bt =>
      let isNz := (bt != 0) || (masks.get t != 0)
      strictNat (if isNz then nzMask ||| (1 <<< t) else nzMask &&& (nzMask ^^^ (1 <<< t))) fun nz' =>
      strictBTree (bits.set t bt) fun bits' =>
      strictBTree (((tLayer.set c1 d).set c2 d).set t d) fun tl' =>
        ⟨bits', masks, nz', tl', layers'⟩
    | .gidneyAndDg c1 c2 t =>
      strictNat (Nat.max (tLayer.get c1) (Nat.max (tLayer.get c2) (tLayer.get t))) fun d =>
      strictBV (bits.get t ^^^ (bits.get c1 &&& bits.get c2)) fun bt =>
      let isNz := (bt != 0) || (masks.get t != 0)
      strictNat (if isNz then nzMask ||| (1 <<< t) else nzMask &&& (nzMask ^^^ (1 <<< t))) fun nz' =>
      strictBTree (bits.set t bt) fun bits' =>
      strictBTree (((tLayer.set c1 d).set c2 d).set t d) fun tl' =>
        ⟨bits', masks, nz', tl', layers⟩
    | .toffoli _ _ _ => ⟨bits, masks, nzMask, tLayer, layers⟩

private def runGidneyAcc (n : Nat) (acc : GidneyAcc n) : QProg → GidneyAcc n
  | .empty => acc
  | .gate g => stepGidneyAcc n acc g
  | .seq a b =>
    match runGidneyAcc n acc a with
    | ⟨bits, masks, nz, tl, ls⟩ => runGidneyAcc n ⟨bits, masks, nz, tl, ls⟩ b

/-- Compute exact `(tDepth, maxParallelAnd, cliffordTWidth)` for a Gidney `AND`/`AND_dg` circuit,
    counting only wires that are strictly idle AND provably `|0⟩` across all `2^n` inputs
    (and all `b` when `isC2 = true`) as reusable temporary Gidney `aux` qubits. -/
def gidneyCliffordTMetrics (n : Nat) (c : QCircuit)
    (initBits : BTree (BitVec (2 ^ n))) (initMasks : BTree (BitVec n)) : Nat × Nat × Nat :=
  let initNz : Nat :=
    sumPow2 0 7 (fun q =>
      if q < c.width && ((initBits.get q != 0) || (initMasks.get q != 0)) then 1 <<< q else 0)
  let initAcc : GidneyAcc n :=
    { bits := initBits, masks := initMasks, nzMask := initNz,
      tLayer := BTree.build 7 (fun _ => 0), layers := [] }
  let fin := runGidneyAcc n initAcc c.prog
  let tDepth := fin.layers.length
  let maxPar := fin.layers.foldl (fun m l => Nat.max m l.cnt) 0
  let maxExtra := fin.layers.foldl (fun m l =>
    let busy := l.touched ||| l.nonzero
    let freeClean := countZeroBits c.width busy
    let extra := if l.cnt > freeClean then l.cnt - freeClean else 0
    Nat.max m extra) 0
  (tDepth, maxPar, c.width + maxExtra)

def aesGidneyMetrics (c : QCircuit) (isC2 : Bool) : Nat × Nat × Nat :=
  let st := initSym8 isC2
  gidneyCliffordTMetrics 8 c st.bits st.masks

def dillonGidneyMetrics (c : QCircuit) (isC2 : Bool) : Nat × Nat × Nat :=
  let st := initSym6 isC2
  gidneyCliffordTMetrics 6 c st.bits st.masks

/-! ### List-Based Depth Equivalence for Algebraic Lower Bounds -/

/-- Step function for parallel Toffoli / Gidney-`AND` depth on a depth map `Nat → Nat`. -/
def stepDepthFn (dp : Nat → Nat) (g : QGate) : Nat → Nat :=
  match g with
  | .x _ => dp
  | .cnot a b =>
    let d := Nat.max (dp a) (dp b)
    fun q => if q == a || q == b then d else dp q
  | .toffoli a b t | .gidneyAnd a b t =>
    let d := Nat.max (dp a) (Nat.max (dp b) (dp t)) + 1
    fun q => if q == a || q == b || q == t then d else dp q
  | .gidneyAndDg a b t =>
    let d := Nat.max (dp a) (Nat.max (dp b) (dp t))
    fun q => if q == a || q == b || q == t then d else dp q

/-- Execute `stepDepthFn` across a flat gate list. -/
def evalDepthList : List QGate → (Nat → Nat) → (Nat → Nat)
  | [], dp => dp
  | g :: gs, dp => evalDepthList gs (stepDepthFn dp g)

private theorem evalDepthList_append (l1 l2 : List QGate) (dp : Nat → Nat) :
    evalDepthList (l1 ++ l2) dp = evalDepthList l2 (evalDepthList l1 dp) := by
  induction l1 generalizing dp with
  | nil => rfl
  | cons g gs ih => exact ih (stepDepthFn dp g)

private theorem strictNat_eq (n : Nat) (k : Nat → α) : strictNat n k = k n := by
  cases n <;> rfl

private theorem btreeMax_ge (d : Nat) (t : BTree Nat) (hb : t.balanced d) (q : Nat) (hq : q < 2 ^ d) :
    t.get q ≤ btreeMax d t := by
  induction d generalizing t q with
  | zero =>
    cases t with
    | leaf v => simp [BTree.get, btreeMax]
    | node _ _ => exact False.elim hb
  | succ k ih =>
    cases t with
    | leaf _ => exact False.elim hb
    | node l r =>
      rw [Nat.pow_succ] at hq
      simp only [BTree.get, btreeMax]
      split
      · exact Nat.le_trans (ih l hb.1 (q / 2) (by omega)) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih r hb.2 (q / 2) (by omega)) (Nat.le_max_right _ _)

/-- Every wire's depth computed by `evalDepthList` on a well-formed circuit (`W ≤ 128`)
    is bounded above by `c.toffoliDepth`. -/
theorem evalDepthList_le_toffoliDepth (c : QCircuit) (hW : c.width ≤ 128) (hwf : c.wf = true) :
    ∀ q, q < c.width → evalDepthList c.prog.toList (fun _ => 0) q ≤ c.toffoliDepth := by
  let stepT : BTree Nat → QGate → BTree Nat := fun dp g =>
    match g with
    | .x _ => dp
    | .cnot a b =>
      strictNat (Nat.max (dp.get a) (dp.get b)) fun d =>
        (dp.set a d).set b d
    | .toffoli a b t | .gidneyAnd a b t =>
      strictNat (Nat.max (dp.get a) (Nat.max (dp.get b) (dp.get t)) + 1) fun d =>
        ((dp.set a d).set b d).set t d
    | .gidneyAndDg a b t =>
      strictNat (Nat.max (dp.get a) (Nat.max (dp.get b) (dp.get t))) fun d =>
        ((dp.set a d).set b d).set t d
  have hstep_bal : ∀ (t : BTree Nat) (g : QGate), t.balanced 7 → (stepT t g).balanced 7 := by
    intro t g hb
    cases g <;> simp only [stepT, strictNat_eq]
    · exact hb
    · exact BTree.set_balanced (BTree.set_balanced hb _ _) _ _
    · exact BTree.set_balanced (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) _ _
    · exact BTree.set_balanced (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) _ _
    · exact BTree.set_balanced (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) _ _
  have hstep_eq : ∀ (t : BTree Nat) (dp : Nat → Nat) (g : QGate),
      t.balanced 7 → g.wf c.width = true → (∀ q, q < c.width → t.get q = dp q) →
      ∀ q, q < c.width → (stepT t g).get q = stepDepthFn dp g q := by
    intro t dp g hb hg heq q hq
    cases g with
    | x _ => exact heq q hq
    | cnot a b =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
      rcases hg with ⟨⟨ha, hb'⟩, _⟩
      simp only [stepT, strictNat_eq, stepDepthFn, heq a ha, heq b hb']
      by_cases hqb : q = b
      · subst hqb; simp [BTree.get_set_eq (BTree.set_balanced hb _ _)]
      · rw [BTree.get_set_ne (BTree.set_balanced hb _ _) q b (by omega) (by omega) hqb]
        by_cases hqa : q = a
        · subst hqa; simp [BTree.get_set_eq hb]
        · rw [BTree.get_set_ne hb q a (by omega) (by omega) hqa, heq q hq]
          simp [hqa, hqb]
    | toffoli a b u =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
      rcases hg with ⟨⟨⟨⟨⟨ha, hb'⟩, hu⟩, _⟩, _⟩, _⟩
      simp only [stepT, strictNat_eq, stepDepthFn, heq a ha, heq b hb', heq u hu]
      by_cases hqu : q = u
      · subst hqu; simp [BTree.get_set_eq (BTree.set_balanced (BTree.set_balanced hb _ _) _ _)]
      · rw [BTree.get_set_ne (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) q u (by omega) (by omega) hqu]
        by_cases hqb : q = b
        · subst hqb; simp [BTree.get_set_eq (BTree.set_balanced hb _ _)]
        · rw [BTree.get_set_ne (BTree.set_balanced hb _ _) q b (by omega) (by omega) hqb]
          by_cases hqa : q = a
          · subst hqa; simp [BTree.get_set_eq hb]
          · rw [BTree.get_set_ne hb q a (by omega) (by omega) hqa, heq q hq]
            simp [hqa, hqb, hqu]
    | gidneyAnd a b u =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
      rcases hg with ⟨⟨⟨⟨⟨ha, hb'⟩, hu⟩, _⟩, _⟩, _⟩
      simp only [stepT, strictNat_eq, stepDepthFn, heq a ha, heq b hb', heq u hu]
      by_cases hqu : q = u
      · subst hqu; simp [BTree.get_set_eq (BTree.set_balanced (BTree.set_balanced hb _ _) _ _)]
      · rw [BTree.get_set_ne (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) q u (by omega) (by omega) hqu]
        by_cases hqb : q = b
        · subst hqb; simp [BTree.get_set_eq (BTree.set_balanced hb _ _)]
        · rw [BTree.get_set_ne (BTree.set_balanced hb _ _) q b (by omega) (by omega) hqb]
          by_cases hqa : q = a
          · subst hqa; simp [BTree.get_set_eq hb]
          · rw [BTree.get_set_ne hb q a (by omega) (by omega) hqa, heq q hq]
            simp [hqa, hqb, hqu]
    | gidneyAndDg a b u =>
      simp only [QGate.wf, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hg
      rcases hg with ⟨⟨⟨⟨⟨ha, hb'⟩, hu⟩, _⟩, _⟩, _⟩
      simp only [stepT, strictNat_eq, stepDepthFn, heq a ha, heq b hb', heq u hu]
      by_cases hqu : q = u
      · subst hqu; simp [BTree.get_set_eq (BTree.set_balanced (BTree.set_balanced hb _ _) _ _)]
      · rw [BTree.get_set_ne (BTree.set_balanced (BTree.set_balanced hb _ _) _ _) q u (by omega) (by omega) hqu]
        by_cases hqb : q = b
        · subst hqb; simp [BTree.get_set_eq (BTree.set_balanced hb _ _)]
        · rw [BTree.get_set_ne (BTree.set_balanced hb _ _) q b (by omega) (by omega) hqb]
          by_cases hqa : q = a
          · subst hqa; simp [BTree.get_set_eq hb]
          · rw [BTree.get_set_ne hb q a (by omega) (by omega) hqa, heq q hq]
            simp [hqa, hqb, hqu]
  have hprog : ∀ (p : QProg) (t : BTree Nat) (dp : Nat → Nat),
      t.balanced 7 → p.all (QGate.wf c.width) = true →
      (∀ q, q < c.width → t.get q = dp q) →
      (p.foldBTree stepT t).balanced 7 ∧
      ∀ q, q < c.width → (p.foldBTree stepT t).get q = evalDepthList p.toList dp q := by
    intro p
    induction p with
    | empty =>
      intro t dp hb _ heq; exact ⟨hb, heq⟩
    | gate g =>
      intro t dp hb hg heq
      exact ⟨hstep_bal t g hb, hstep_eq t dp g hb hg heq⟩
    | seq a b iha ihb =>
      intro t dp hb hab heq
      simp only [QProg.all, Bool.and_eq_true] at hab
      have ⟨hba, heqa⟩ := iha t dp hb hab.1 heq
      have ⟨hbb, heqb⟩ := ihb (a.foldBTree stepT t) (evalDepthList a.toList dp) hba hab.2 heqa
      have hfold : (QProg.seq a b).foldBTree stepT t = b.foldBTree stepT (a.foldBTree stepT t) := by
        simp only [QProg.foldBTree]
        cases a.foldBTree stepT t <;> rfl
      rw [hfold, QProg.toList, evalDepthList_append]
      exact ⟨hbb, heqb⟩
  have hinit_bal : (BTree.build 7 (fun _ => 0)).balanced 7 := BTree.build_balanced 7 _
  have hinit_eq : ∀ q, q < c.width → (BTree.build 7 (fun _ => 0)).get q = 0 :=
    fun q hq => BTree.get_build 7 _ q (by omega)
  have ⟨hfin_bal, hfin_eq⟩ := hprog c.prog (BTree.build 7 (fun _ => 0)) (fun _ => 0) hinit_bal hwf hinit_eq
  intro q hq
  rw [← hfin_eq q hq]
  exact btreeMax_ge 7 _ hfin_bal q (by omega)

end QuantumAES
