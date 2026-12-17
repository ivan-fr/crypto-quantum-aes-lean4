import QuantumAES.QuantumSemantics
import QuantumAES.LowerBounds
import QuantumAES.Records.AesGidneyTD3C1
import QuantumAES.Records.AesGidneyTD3C2
import QuantumAES.Records.AesGidneyTD4W76C1
import QuantumAES.Records.AesGidneyTD4W84C2
import QuantumAES.Records.AesGidneyTD4_33AndC1
import QuantumAES.Records.AesGidneyTD4_33AndC2
import QuantumAES.Records.AesGidneyTD6C1
import QuantumAES.Records.AesGidneyTD6C2
import QuantumAES.Records.AesGidneyTD5_32AndC1
import QuantumAES.Records.AesGidneyTD7_32AndC1
import QuantumAES.Records.AesNctW20C1
import QuantumAES.Records.AesNctW20C2
import QuantumAES.Records.AesNctW21C1
import QuantumAES.Records.AesNctW25_46ToffC1
import QuantumAES.Records.AesNctW26_48ToffC1
import QuantumAES.Records.AesNctW30_TD18C1
import QuantumAES.Records.AesNctTD6C1
import QuantumAES.Records.Dillon2010GidneyTD3C1
import QuantumAES.Records.Dillon2010GidneyTD3C2

/-!
# Master Index of All 19 Formally Verified Quantum S-Box Circuits (v1.2.0)

Aggregates:
1. All 17 FIPS-197 AES S-box reversible quantum circuits (Gidney `AND`/`AND_dg`
   `T-depth = 3..7` and Unitary NCT `W = 20..76`) and both Dillon (2010) 6-bit APN
   (`11` forward ANDs, `T = 44`, `T-depth = 3`) quantum circuits.
2. Full complex-amplitude, relative-phase, and measurement-based quantum superposition
   lifting theorems over $\mathbb{Z}[\omega][1/2]$ (`QuantumSemantics.lean`) instantiated
   for ALL 19 circuits (`*_quantum_superposition_exact`).
3. Formal algebraic-degree (`deg = 7` for AES, `deg = 4` for Dillon) and **width-unbounded**
   model-specific multiplicative/`AND`-depth lower bounds (`LowerBounds.lean`:
   `aes_listToffoliDepth_ge_3` for ALL `W ≥ 16` and `dillon2010_listToffoliDepth_ge_2` for
   ALL `W ≥ 12`, zero upper width cap!), plus their `BTree`-specialized `c.toffoliDepth`
   corollaries (`W ≤ 128`), proving `aesGidneyTD3C1` and `aesGidneyTD3C2` match the exact
   `{X, CNOT, Toffoli, AND, AND_dg}` lower bound `TD ≥ 3` over arbitrary width `W : Nat`.
-/

namespace QuantumAES

/-! ### Computational-Basis Summary Theorems -/

/-- Master summary theorem certifying every single Gidney `T-depth = 3..7` AES flagship circuit. -/
theorem aes_gidney_frontier_certified :
    (∀ x : BitVec 8,
      gidneyValidScalar 68 aesGidneyTD3C1.prog.toList (packState8 68 x 0#8) ∧
      evalGatesState 68 aesGidneyTD3C1.prog.toList (packState8 68 x 0#8) = packState8 68 x (aesSbox x)) ∧
    (∀ x b : BitVec 8,
      gidneyValidScalar 76 aesGidneyTD3C2.prog.toList (packState8 76 x b) ∧
      evalGatesState 76 aesGidneyTD3C2.prog.toList (packState8 76 x b) = packState8 76 x (b ^^^ aesSbox x)) ∧
    (∀ x : BitVec 8,
      gidneyValidScalar 64 aesGidneyTD4W76C1.prog.toList (packState8 64 x 0#8) ∧
      evalGatesState 64 aesGidneyTD4W76C1.prog.toList (packState8 64 x 0#8) = packState8 64 x (aesSbox x)) ∧
    (∀ x b : BitVec 8,
      gidneyValidScalar 72 aesGidneyTD4W84C2.prog.toList (packState8 72 x b) ∧
      evalGatesState 72 aesGidneyTD4W84C2.prog.toList (packState8 72 x b) = packState8 72 x (b ^^^ aesSbox x)) ∧
    (∀ x : BitVec 8,
      gidneyValidScalar 65 aesGidneyTD4_33AndC1.prog.toList (packState8 65 x 0#8) ∧
      evalGatesState 65 aesGidneyTD4_33AndC1.prog.toList (packState8 65 x 0#8) = packState8 65 x (aesSbox x)) ∧
    (∀ x b : BitVec 8,
      gidneyValidScalar 73 aesGidneyTD4_33AndC2.prog.toList (packState8 73 x b) ∧
      evalGatesState 73 aesGidneyTD4_33AndC2.prog.toList (packState8 73 x b) = packState8 73 x (b ^^^ aesSbox x)) ∧
    (∀ x : BitVec 8,
      gidneyValidScalar 41 aesGidneyTD6C1.prog.toList (packState8 41 x 0#8) ∧
      evalGatesState 41 aesGidneyTD6C1.prog.toList (packState8 41 x 0#8) = packState8 41 x (aesSbox x)) ∧
    (∀ x b : BitVec 8,
      gidneyValidScalar 41 aesGidneyTD6C2.prog.toList (packState8 41 x b) ∧
      evalGatesState 41 aesGidneyTD6C2.prog.toList (packState8 41 x b) = packState8 41 x (b ^^^ aesSbox x)) ∧
    (∀ x : BitVec 8,
      gidneyValidScalar 52 aesGidneyTD5_32AndC1.prog.toList (packState8 52 x 0#8) ∧
      evalGatesState 52 aesGidneyTD5_32AndC1.prog.toList (packState8 52 x 0#8) = packState8 52 x (aesSbox x)) ∧
    (∀ x : BitVec 8,
      gidneyValidScalar 40 aesGidneyTD7_32AndC1.prog.toList (packState8 40 x 0#8) ∧
      evalGatesState 40 aesGidneyTD7_32AndC1.prog.toList (packState8 40 x 0#8) = packState8 40 x (aesSbox x)) :=
  ⟨aesGidneyTD3C1_correct, aesGidneyTD3C2_correct,
   aesGidneyTD4W76C1_correct, aesGidneyTD4W84C2_correct,
   aesGidneyTD4_33AndC1_correct, aesGidneyTD4_33AndC2_correct,
   aesGidneyTD6C1_correct, aesGidneyTD6C2_correct,
   aesGidneyTD5_32AndC1_correct, aesGidneyTD7_32AndC1_correct⟩

/-- Master summary theorem certifying every single Unitary NCT AES circuit (`W = 20..76`). -/
theorem aes_nct_frontier_certified :
    (∀ x : BitVec 8,
      evalGatesState 20 aesNctW20C1.prog.toList (packState8 20 x 0#8) = packState8 20 x (aesSbox x)) ∧
    (∀ x b : BitVec 8,
      evalGatesState 20 aesNctW20C2.prog.toList (packState8 20 x b) = packState8 20 x (b ^^^ aesSbox x)) ∧
    (∀ x : BitVec 8,
      evalGatesState 21 aesNctW21C1.prog.toList (packState8 21 x 0#8) = packState8 21 x (aesSbox x)) ∧
    (∀ x : BitVec 8,
      evalGatesState 25 aesNctW25_46ToffC1.prog.toList (packState8 25 x 0#8) = packState8 25 x (aesSbox x)) ∧
    (∀ x : BitVec 8,
      evalGatesState 26 aesNctW26_48ToffC1.prog.toList (packState8 26 x 0#8) = packState8 26 x (aesSbox x)) ∧
    (∀ x : BitVec 8,
      evalGatesState 30 aesNctW30_TD18C1.prog.toList (packState8 30 x 0#8) = packState8 30 x (aesSbox x)) ∧
    (∀ x : BitVec 8,
      evalGatesState 76 aesNctTD6C1.prog.toList (packState8 76 x 0#8) = packState8 76 x (aesSbox x)) :=
  ⟨fun x => (aesNctW20C1_correct x).2,
   fun x b => (aesNctW20C2_correct x b).2,
   fun x => (aesNctW21C1_correct x).2,
   fun x => (aesNctW25_46ToffC1_correct x).2,
   fun x => (aesNctW26_48ToffC1_correct x).2,
   fun x => (aesNctW30_TD18C1_correct x).2,
   fun x => (aesNctTD6C1_correct x).2⟩

/-- Master summary theorem certifying both Dillon (2010) 6-bit APN quantum circuits (`T=44, TD=3`),
    the exact Dillon (2010) <-> FIDES (CHES 2013) affine equivalence, and APN property (`δ = 2`). -/
theorem dillon2010_quantum_certified :
    (∀ x : BitVec 6,
      gidneyValidScalar 27 dillon2010GidneyTD3C1.prog.toList (packState6 27 x 0#6) ∧
      evalGatesState 27 dillon2010GidneyTD3C1.prog.toList (packState6 27 x 0#6) = packState6 27 x (dillon2010Sbox x)) ∧
    (∀ x b : BitVec 6,
      gidneyValidScalar 27 dillon2010GidneyTD3C2.prog.toList (packState6 27 x b) ∧
      evalGatesState 27 dillon2010GidneyTD3C2.prog.toList (packState6 27 x b) = packState6 27 x (b ^^^ dillon2010Sbox x)) ∧
    (∀ x : BitVec 6, dillon2010Sbox x = fides2013Sbox (dillonToFidesInput x)) ∧
    (∀ dx dy : BitVec 6, dx ≠ 0#6 → ddtCount6 dillon2010Sbox dx dy ≤ 2) :=
  ⟨dillon2010GidneyTD3C1_correct, dillon2010GidneyTD3C2_correct,
   dillon2010_eq_fides2013_affine, dillon2010_apn⟩

/-! ### Full Complex-Amplitude, Relative-Phase & Measurement-Based Superposition Theorems (All 19 Circuits) -/

theorem aesGidneyTD3C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 68)
    (hsupp : SupportedOn 68 (isC1Subspace8 68) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 68 aesGidneyTD3C1.prog.toList ms ψ (packState8 68 x (aesSbox x)) = ψ (packState8 68 x 0#8)) ∧
    (∀ s' : BitVec 68, (∀ x : BitVec 8, s' ≠ packState8 68 x (aesSbox x)) → evalGatesQuantum 68 aesGidneyTD3C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 68 aesGidneyTD3C1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD3C1 aesGidneyTD3C1_wf aesGidneyTD3C1_correct ms ψ hsupp

theorem aesGidneyTD3C2_quantum_superposition_exact (ms : List Bool) (ψ : QState 76)
    (hsupp : SupportedOn 76 (isC2Subspace8 76) ψ) :
    (∀ x b : BitVec 8, evalGatesQuantum 76 aesGidneyTD3C2.prog.toList ms ψ (packState8 76 x (b ^^^ aesSbox x)) = ψ (packState8 76 x b)) ∧
    (∀ s' : BitVec 76, (∀ x b : BitVec 8, s' ≠ packState8 76 x b) → evalGatesQuantum 76 aesGidneyTD3C2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 76 aesGidneyTD3C2.prog.toList ms ψ :=
  liftAesC2_quantum aesGidneyTD3C2 aesGidneyTD3C2_wf aesGidneyTD3C2_correct ms ψ hsupp

theorem aesGidneyTD4W76C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 64)
    (hsupp : SupportedOn 64 (isC1Subspace8 64) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 64 aesGidneyTD4W76C1.prog.toList ms ψ (packState8 64 x (aesSbox x)) = ψ (packState8 64 x 0#8)) ∧
    (∀ s' : BitVec 64, (∀ x : BitVec 8, s' ≠ packState8 64 x (aesSbox x)) → evalGatesQuantum 64 aesGidneyTD4W76C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 64 aesGidneyTD4W76C1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD4W76C1 aesGidneyTD4W76C1_wf aesGidneyTD4W76C1_correct ms ψ hsupp

theorem aesGidneyTD4W84C2_quantum_superposition_exact (ms : List Bool) (ψ : QState 72)
    (hsupp : SupportedOn 72 (isC2Subspace8 72) ψ) :
    (∀ x b : BitVec 8, evalGatesQuantum 72 aesGidneyTD4W84C2.prog.toList ms ψ (packState8 72 x (b ^^^ aesSbox x)) = ψ (packState8 72 x b)) ∧
    (∀ s' : BitVec 72, (∀ x b : BitVec 8, s' ≠ packState8 72 x b) → evalGatesQuantum 72 aesGidneyTD4W84C2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 72 aesGidneyTD4W84C2.prog.toList ms ψ :=
  liftAesC2_quantum aesGidneyTD4W84C2 aesGidneyTD4W84C2_wf aesGidneyTD4W84C2_correct ms ψ hsupp

theorem aesGidneyTD4_33AndC1_quantum_superposition_exact (ms : List Bool) (ψ : QState 65)
    (hsupp : SupportedOn 65 (isC1Subspace8 65) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 65 aesGidneyTD4_33AndC1.prog.toList ms ψ (packState8 65 x (aesSbox x)) = ψ (packState8 65 x 0#8)) ∧
    (∀ s' : BitVec 65, (∀ x : BitVec 8, s' ≠ packState8 65 x (aesSbox x)) → evalGatesQuantum 65 aesGidneyTD4_33AndC1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 65 aesGidneyTD4_33AndC1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD4_33AndC1 aesGidneyTD4_33AndC1_wf aesGidneyTD4_33AndC1_correct ms ψ hsupp

theorem aesGidneyTD4_33AndC2_quantum_superposition_exact (ms : List Bool) (ψ : QState 73)
    (hsupp : SupportedOn 73 (isC2Subspace8 73) ψ) :
    (∀ x b : BitVec 8, evalGatesQuantum 73 aesGidneyTD4_33AndC2.prog.toList ms ψ (packState8 73 x (b ^^^ aesSbox x)) = ψ (packState8 73 x b)) ∧
    (∀ s' : BitVec 73, (∀ x b : BitVec 8, s' ≠ packState8 73 x b) → evalGatesQuantum 73 aesGidneyTD4_33AndC2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 73 aesGidneyTD4_33AndC2.prog.toList ms ψ :=
  liftAesC2_quantum aesGidneyTD4_33AndC2 aesGidneyTD4_33AndC2_wf aesGidneyTD4_33AndC2_correct ms ψ hsupp

theorem aesGidneyTD6C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 41)
    (hsupp : SupportedOn 41 (isC1Subspace8 41) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 41 aesGidneyTD6C1.prog.toList ms ψ (packState8 41 x (aesSbox x)) = ψ (packState8 41 x 0#8)) ∧
    (∀ s' : BitVec 41, (∀ x : BitVec 8, s' ≠ packState8 41 x (aesSbox x)) → evalGatesQuantum 41 aesGidneyTD6C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 41 aesGidneyTD6C1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD6C1 aesGidneyTD6C1_wf aesGidneyTD6C1_correct ms ψ hsupp

theorem aesGidneyTD6C2_quantum_superposition_exact (ms : List Bool) (ψ : QState 41)
    (hsupp : SupportedOn 41 (isC2Subspace8 41) ψ) :
    (∀ x b : BitVec 8, evalGatesQuantum 41 aesGidneyTD6C2.prog.toList ms ψ (packState8 41 x (b ^^^ aesSbox x)) = ψ (packState8 41 x b)) ∧
    (∀ s' : BitVec 41, (∀ x b : BitVec 8, s' ≠ packState8 41 x b) → evalGatesQuantum 41 aesGidneyTD6C2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 41 aesGidneyTD6C2.prog.toList ms ψ :=
  liftAesC2_quantum aesGidneyTD6C2 aesGidneyTD6C2_wf aesGidneyTD6C2_correct ms ψ hsupp

theorem aesGidneyTD5_32AndC1_quantum_superposition_exact (ms : List Bool) (ψ : QState 52)
    (hsupp : SupportedOn 52 (isC1Subspace8 52) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 52 aesGidneyTD5_32AndC1.prog.toList ms ψ (packState8 52 x (aesSbox x)) = ψ (packState8 52 x 0#8)) ∧
    (∀ s' : BitVec 52, (∀ x : BitVec 8, s' ≠ packState8 52 x (aesSbox x)) → evalGatesQuantum 52 aesGidneyTD5_32AndC1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 52 aesGidneyTD5_32AndC1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD5_32AndC1 aesGidneyTD5_32AndC1_wf aesGidneyTD5_32AndC1_correct ms ψ hsupp

theorem aesGidneyTD7_32AndC1_quantum_superposition_exact (ms : List Bool) (ψ : QState 40)
    (hsupp : SupportedOn 40 (isC1Subspace8 40) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 40 aesGidneyTD7_32AndC1.prog.toList ms ψ (packState8 40 x (aesSbox x)) = ψ (packState8 40 x 0#8)) ∧
    (∀ s' : BitVec 40, (∀ x : BitVec 8, s' ≠ packState8 40 x (aesSbox x)) → evalGatesQuantum 40 aesGidneyTD7_32AndC1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 40 aesGidneyTD7_32AndC1.prog.toList ms ψ :=
  liftAesC1_quantum aesGidneyTD7_32AndC1 aesGidneyTD7_32AndC1_wf aesGidneyTD7_32AndC1_correct ms ψ hsupp

theorem aesNctW20C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 20)
    (hsupp : SupportedOn 20 (isC1Subspace8 20) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 20 aesNctW20C1.prog.toList ms ψ (packState8 20 x (aesSbox x)) = ψ (packState8 20 x 0#8)) ∧
    (∀ s' : BitVec 20, (∀ x : BitVec 8, s' ≠ packState8 20 x (aesSbox x)) → evalGatesQuantum 20 aesNctW20C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 20 aesNctW20C1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctW20C1 aesNctW20C1_wf aesNctW20C1_correct ms ψ hsupp

theorem aesNctW20C2_quantum_superposition_exact (ms : List Bool) (ψ : QState 20)
    (hsupp : SupportedOn 20 (isC2Subspace8 20) ψ) :
    (∀ x b : BitVec 8, evalGatesQuantum 20 aesNctW20C2.prog.toList ms ψ (packState8 20 x (b ^^^ aesSbox x)) = ψ (packState8 20 x b)) ∧
    (∀ s' : BitVec 20, (∀ x b : BitVec 8, s' ≠ packState8 20 x b) → evalGatesQuantum 20 aesNctW20C2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 20 aesNctW20C2.prog.toList ms ψ :=
  liftAesC2_quantum aesNctW20C2 aesNctW20C2_wf aesNctW20C2_correct ms ψ hsupp

theorem aesNctW21C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 21)
    (hsupp : SupportedOn 21 (isC1Subspace8 21) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 21 aesNctW21C1.prog.toList ms ψ (packState8 21 x (aesSbox x)) = ψ (packState8 21 x 0#8)) ∧
    (∀ s' : BitVec 21, (∀ x : BitVec 8, s' ≠ packState8 21 x (aesSbox x)) → evalGatesQuantum 21 aesNctW21C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 21 aesNctW21C1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctW21C1 aesNctW21C1_wf aesNctW21C1_correct ms ψ hsupp

theorem aesNctW25_46ToffC1_quantum_superposition_exact (ms : List Bool) (ψ : QState 25)
    (hsupp : SupportedOn 25 (isC1Subspace8 25) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 25 aesNctW25_46ToffC1.prog.toList ms ψ (packState8 25 x (aesSbox x)) = ψ (packState8 25 x 0#8)) ∧
    (∀ s' : BitVec 25, (∀ x : BitVec 8, s' ≠ packState8 25 x (aesSbox x)) → evalGatesQuantum 25 aesNctW25_46ToffC1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 25 aesNctW25_46ToffC1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctW25_46ToffC1 aesNctW25_46ToffC1_wf aesNctW25_46ToffC1_correct ms ψ hsupp

theorem aesNctW26_48ToffC1_quantum_superposition_exact (ms : List Bool) (ψ : QState 26)
    (hsupp : SupportedOn 26 (isC1Subspace8 26) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 26 aesNctW26_48ToffC1.prog.toList ms ψ (packState8 26 x (aesSbox x)) = ψ (packState8 26 x 0#8)) ∧
    (∀ s' : BitVec 26, (∀ x : BitVec 8, s' ≠ packState8 26 x (aesSbox x)) → evalGatesQuantum 26 aesNctW26_48ToffC1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 26 aesNctW26_48ToffC1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctW26_48ToffC1 aesNctW26_48ToffC1_wf aesNctW26_48ToffC1_correct ms ψ hsupp

theorem aesNctW30_TD18C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 30)
    (hsupp : SupportedOn 30 (isC1Subspace8 30) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 30 aesNctW30_TD18C1.prog.toList ms ψ (packState8 30 x (aesSbox x)) = ψ (packState8 30 x 0#8)) ∧
    (∀ s' : BitVec 30, (∀ x : BitVec 8, s' ≠ packState8 30 x (aesSbox x)) → evalGatesQuantum 30 aesNctW30_TD18C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 30 aesNctW30_TD18C1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctW30_TD18C1 aesNctW30_TD18C1_wf aesNctW30_TD18C1_correct ms ψ hsupp

theorem aesNctTD6C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 76)
    (hsupp : SupportedOn 76 (isC1Subspace8 76) ψ) :
    (∀ x : BitVec 8, evalGatesQuantum 76 aesNctTD6C1.prog.toList ms ψ (packState8 76 x (aesSbox x)) = ψ (packState8 76 x 0#8)) ∧
    (∀ s' : BitVec 76, (∀ x : BitVec 8, s' ≠ packState8 76 x (aesSbox x)) → evalGatesQuantum 76 aesNctTD6C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 76 aesNctTD6C1.prog.toList ms ψ :=
  liftAesC1_quantum aesNctTD6C1 aesNctTD6C1_wf aesNctTD6C1_correct ms ψ hsupp

theorem dillon2010GidneyTD3C1_quantum_superposition_exact (ms : List Bool) (ψ : QState 27)
    (hsupp : SupportedOn 27 (isC1Subspace6 27) ψ) :
    (∀ x : BitVec 6, evalGatesQuantum 27 dillon2010GidneyTD3C1.prog.toList ms ψ (packState6 27 x (dillon2010Sbox x)) = ψ (packState6 27 x 0#6)) ∧
    (∀ s' : BitVec 27, (∀ x : BitVec 6, s' ≠ packState6 27 x (dillon2010Sbox x)) → evalGatesQuantum 27 dillon2010GidneyTD3C1.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 27 dillon2010GidneyTD3C1.prog.toList ms ψ :=
  liftDillonC1_quantum dillon2010GidneyTD3C1 dillon2010GidneyTD3C1_wf dillon2010GidneyTD3C1_correct ms ψ hsupp

theorem dillon2010GidneyTD3C2_quantum_superposition_exact (ms : List Bool) (ψ : QState 27)
    (hsupp : SupportedOn 27 (isC2Subspace6 27) ψ) :
    (∀ x b : BitVec 6, evalGatesQuantum 27 dillon2010GidneyTD3C2.prog.toList ms ψ (packState6 27 x (b ^^^ dillon2010Sbox x)) = ψ (packState6 27 x b)) ∧
    (∀ s' : BitVec 27, (∀ x b : BitVec 6, s' ≠ packState6 27 x b) → evalGatesQuantum 27 dillon2010GidneyTD3C2.prog.toList ms ψ s' = 0) ∧
    allMeasurementsBornHalf 27 dillon2010GidneyTD3C2.prog.toList ms ψ :=
  liftDillonC2_quantum dillon2010GidneyTD3C2 dillon2010GidneyTD3C2_wf dillon2010GidneyTD3C2_correct ms ψ hsupp

/-! ### Formal Width-Unbounded Model-Specific Depth-Optimality Tightness Theorem -/

/-- Re-exported width-unbounded AES and Dillon (2010) lower bounds (arbitrary `W : Nat`,
    zero upper width cap) together with tightness of `aesGidneyTD3C1` and `aesGidneyTD3C2`
    (`listToffoliDepth = toffoliDepth = 3`) inside `{X, CNOT, Toffoli, AND, AND_dg}`. -/
theorem aes_gidney_td3_matches_model_lower_bound :
    (∀ (W : Nat) (gs : List QGate), 16 ≤ W → (∀ g ∈ gs, g.wf W = true) →
      (∀ x : BitVec 8,
        gidneyValidScalar W gs (packState8 W x 0#8) ∧
        evalGatesState W gs (packState8 W x 0#8) = packState8 W x (aesSbox x)) →
      3 ≤ listToffoliDepth W gs) ∧
    (∀ (W : Nat) (gs : List QGate), 12 ≤ W → (∀ g ∈ gs, g.wf W = true) →
      (∀ x : BitVec 6,
        gidneyValidScalar W gs (packState6 W x 0#6) ∧
        evalGatesState W gs (packState6 W x 0#6) = packState6 W x (dillon2010Sbox x)) →
      2 ≤ listToffoliDepth W gs) ∧
    listToffoliDepth 68 aesGidneyTD3C1.prog.toList = 3 ∧
    listToffoliDepth 76 aesGidneyTD3C2.prog.toList = 3 ∧
    aesGidneyTD3C1.toffoliDepth = 3 ∧
    aesGidneyTD3C2.toffoliDepth = 3 := by
  have htd1 : aesGidneyTD3C1.toffoliDepth = 3 := aesGidneyTD3C1_metrics.2.2.2.2.2.2.2.1
  have htd2 : aesGidneyTD3C2.toffoliDepth = 3 := aesGidneyTD3C2_metrics.2.2.2.2.2.2.2.1
  have hlo1 : 3 ≤ listToffoliDepth 68 aesGidneyTD3C1.prog.toList :=
    aes_listToffoliDepth_ge_3 68 aesGidneyTD3C1.prog.toList (by omega)
      (QProg.all_toList_lb (QGate.wf 68) aesGidneyTD3C1.prog aesGidneyTD3C1_wf)
      aesGidneyTD3C1_correct
  have hhi1 : listToffoliDepth 68 aesGidneyTD3C1.prog.toList ≤ aesGidneyTD3C1.toffoliDepth :=
    listToffoliDepth_le_toffoliDepth aesGidneyTD3C1 (by decide) aesGidneyTD3C1_wf
  have hcorr2 : ∀ x : BitVec 8,
      gidneyValidScalar 76 aesGidneyTD3C2.prog.toList (packState8 76 x 0#8) ∧
      evalGatesState 76 aesGidneyTD3C2.prog.toList (packState8 76 x 0#8) =
        packState8 76 x (aesSbox x) := by
    intro x
    have h := aesGidneyTD3C2_correct x 0#8
    simpa [BitVec.zero_xor] using h
  have hlo2 : 3 ≤ listToffoliDepth 76 aesGidneyTD3C2.prog.toList :=
    aes_listToffoliDepth_ge_3 76 aesGidneyTD3C2.prog.toList (by omega)
      (QProg.all_toList_lb (QGate.wf 76) aesGidneyTD3C2.prog aesGidneyTD3C2_wf)
      hcorr2
  have hhi2 : listToffoliDepth 76 aesGidneyTD3C2.prog.toList ≤ aesGidneyTD3C2.toffoliDepth :=
    listToffoliDepth_le_toffoliDepth aesGidneyTD3C2 (by decide) aesGidneyTD3C2_wf
  exact ⟨aes_listToffoliDepth_ge_3, dillon2010_listToffoliDepth_ge_2,
         by omega, by omega, htd1, htd2⟩

end QuantumAES
