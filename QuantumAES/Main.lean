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
# Master Index of All 19 Formally Verified Quantum S-Box Circuits

Aggregates all 17 FIPS-197 AES S-box reversible quantum circuits (Gidney `AND`/`AND_dg`
`T-depth = 3..7` and Unitary NCT `W = 20..76`) and both Dillon (2010) 6-bit APN
(`11` forward ANDs, `T = 44`, `T-depth = 3`) quantum circuits, together with the
exact Dillon (2010) <-> FIDES (CHES 2013) affine equivalence and APN certification.
-/

namespace QuantumAES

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

end QuantumAES
