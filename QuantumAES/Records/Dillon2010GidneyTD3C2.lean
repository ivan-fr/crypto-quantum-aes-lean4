import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `dillon_2010_gidney_td3_11and_c2.json`

- Model: `gidney_and`, Mapping: `C2_out_of_place_xor`
- Auto-generated directly from `data/dillon_2010_gidney_td3_11and_c2.json` (zero manual transcription).
-/

namespace QuantumAES

private def dillon2010GidneyTD3C2_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 0 2))) (.seq (.gate (.cnot 0 15)) (.gate (.cnot 1 16)))) (.seq (.seq (.gate (.cnot 2 17)) (.gate (.gidneyAnd 0 1 12))) (.seq (.gate (.gidneyAnd 15 2 13)) (.gate (.gidneyAnd 16 17 14)))))
private def dillon2010GidneyTD3C2_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 17)) (.gate (.cnot 1 16))) (.seq (.gate (.cnot 0 15)) (.gate (.cnot 0 2)))) (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 14 2)) (.gate (.cnot 4 2)))))
private def dillon2010GidneyTD3C2_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 13 1)) (.gate (.cnot 12 1))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 13 0)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 1 0))) (.seq (.gate (.cnot 2 18)) (.gate (.cnot 1 19)))))
private def dillon2010GidneyTD3C2_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 20)) (.gate (.gidneyAnd 2 1 15))) (.seq (.gate (.gidneyAnd 18 0 16)) (.gate (.gidneyAnd 19 20 17)))) (.seq (.seq (.gate (.cnot 0 20)) (.gate (.cnot 1 19))) (.seq (.gate (.cnot 2 18)) (.gate (.cnot 1 0)))))
private def dillon2010GidneyTD3C2_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 13 0))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 12 1)))) (.seq (.seq (.gate (.cnot 13 1)) (.gate (.cnot 4 2))) (.seq (.gate (.cnot 14 2)) (.gate (.cnot 16 5)))))
private def dillon2010GidneyTD3C2_b5 : QProg := (.seq (.seq (.seq (.gate (.cnot 15 5)) (.gate (.cnot 13 5))) (.seq (.gate (.cnot 12 5)) (.gate (.cnot 17 4)))) (.seq (.seq (.gate (.cnot 16 4)) (.gate (.cnot 14 4))) (.seq (.gate (.cnot 16 3)) (.gate (.cnot 13 3)))))
private def dillon2010GidneyTD3C2_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 3)) (.gate (.cnot 1 2))) (.seq (.gate (.cnot 3 4)) (.gate (.cnot 3 2)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 23)) (.gate (.cnot 1 23)))))
private def dillon2010GidneyTD3C2_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 23)) (.gate (.cnot 4 23))) (.seq (.gate (.cnot 1 24)) (.gate (.cnot 2 24)))) (.seq (.seq (.gate (.cnot 3 24)) (.gate (.cnot 5 24))) (.seq (.gate (.cnot 1 25)) (.gate (.cnot 2 25)))))
private def dillon2010GidneyTD3C2_b8 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 25)) (.gate (.cnot 4 25))) (.seq (.gate (.cnot 5 26)) (.gate (.gidneyAnd 23 2 18)))) (.seq (.seq (.gate (.gidneyAnd 0 24 19)) (.gate (.gidneyAnd 25 5 20))) (.seq (.gate (.gidneyAnd 1 26 21)) (.gate (.gidneyAnd 4 3 22)))))
private def dillon2010GidneyTD3C2_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 26)) (.gate (.cnot 4 25))) (.seq (.gate (.cnot 3 25)) (.gate (.cnot 2 25)))) (.seq (.seq (.gate (.cnot 1 25)) (.gate (.cnot 5 24))) (.seq (.gate (.cnot 3 24)) (.gate (.cnot 2 24)))))
private def dillon2010GidneyTD3C2_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 24)) (.gate (.cnot 4 23))) (.seq (.gate (.cnot 2 23)) (.gate (.cnot 1 23)))) (.seq (.seq (.gate (.cnot 0 23)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 3 2)))))
private def dillon2010GidneyTD3C2_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 4)) (.gate (.cnot 1 2))) (.seq (.gate (.cnot 2 0)) (.gate (.cnot 2 3)))) (.seq (.seq (.gate (.cnot 13 3)) (.gate (.cnot 16 3))) (.seq (.gate (.cnot 14 4)) (.gate (.cnot 16 4)))))
private def dillon2010GidneyTD3C2_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 17 4)) (.gate (.cnot 12 5))) (.seq (.gate (.cnot 13 5)) (.gate (.cnot 15 5)))) (.seq (.seq (.gate (.cnot 16 5)) (.gate (.cnot 21 6))) (.seq (.gate (.cnot 22 6)) (.gate (.cnot 18 7)))))
private def dillon2010GidneyTD3C2_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 7)) (.gate (.cnot 18 9))) (.seq (.gate (.cnot 19 9)) (.gate (.cnot 19 11)))) (.seq (.seq (.gate (.cnot 20 11)) (.gate (.cnot 21 11))) (.seq (.gate (.cnot 22 11)) (.gate (.cnot 1 6)))))
private def dillon2010GidneyTD3C2_b14 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 6)) (.gate (.cnot 4 6))) (.seq (.gate (.cnot 14 6)) (.gate (.cnot 16 6)))) (.seq (.seq (.gate (.cnot 17 6)) (.gate (.cnot 0 7))) (.seq (.gate (.cnot 3 7)) (.gate (.cnot 4 7)))))
private def dillon2010GidneyTD3C2_b15 : QProg := (.seq (.seq (.seq (.gate (.cnot 13 7)) (.gate (.cnot 14 7))) (.seq (.gate (.cnot 17 7)) (.gate (.cnot 5 8)))) (.seq (.seq (.gate (.cnot 12 8)) (.gate (.cnot 13 8))) (.seq (.gate (.cnot 15 8)) (.gate (.cnot 16 8)))))
private def dillon2010GidneyTD3C2_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 9)) (.gate (.cnot 4 9))) (.seq (.gate (.cnot 5 9)) (.gate (.cnot 12 9)))) (.seq (.seq (.gate (.cnot 13 9)) (.gate (.cnot 14 9))) (.seq (.gate (.cnot 15 9)) (.gate (.cnot 17 9)))))
private def dillon2010GidneyTD3C2_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 10)) (.gate (.cnot 2 10))) (.seq (.gate (.cnot 3 10)) (.gate (.cnot 4 10)))) (.seq (.seq (.gate (.cnot 5 10)) (.gate (.cnot 12 10))) (.seq (.gate (.cnot 14 10)) (.gate (.cnot 15 10)))))
private def dillon2010GidneyTD3C2_b18 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 10)) (.gate (.cnot 17 10))) (.seq (.gate (.cnot 1 11)) (.gate (.cnot 2 11)))) (.seq (.seq (.gate (.cnot 3 11)) (.gate (.cnot 4 11))) (.seq (.gate (.cnot 5 11)) (.gate (.cnot 14 11)))))
private def dillon2010GidneyTD3C2_b19 : QProg := (.seq (.seq (.seq (.gate (.cnot 15 11)) (.gate (.cnot 16 11))) (.seq (.gate (.cnot 17 11)) (.gate (.cnot 17 2)))) (.seq (.seq (.gate (.cnot 16 2)) (.gate (.cnot 14 2))) (.seq (.gate (.cnot 4 2)) (.gate (.cnot 16 1)))))
private def dillon2010GidneyTD3C2_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 13 1)) (.gate (.cnot 3 1))) (.seq (.gate (.cnot 1 2)) (.gate (.gidneyAndDg 2 1 18)))) (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 3 1))) (.seq (.gate (.cnot 13 1)) (.gate (.cnot 16 1)))))
private def dillon2010GidneyTD3C2_b21 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 2)) (.gate (.cnot 14 2))) (.seq (.gate (.cnot 16 2)) (.gate (.cnot 17 2)))) (.seq (.seq (.gate (.cnot 1 0)) (.gate (.cnot 15 1))) (.seq (.gate (.cnot 12 1)) (.gate (.cnot 5 1)))))
private def dillon2010GidneyTD3C2_b22 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 0)) (.gate (.cnot 13 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.cnot 2 0)) (.gate (.gidneyAndDg 0 1 19))) (.seq (.gate (.cnot 2 0)) (.gate (.cnot 3 0)))))
private def dillon2010GidneyTD3C2_b23 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 16 0))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 12 1)))) (.seq (.seq (.gate (.cnot 15 1)) (.gate (.cnot 1 0))) (.seq (.gate (.cnot 16 5)) (.gate (.cnot 15 5)))))
private def dillon2010GidneyTD3C2_b24 : QProg := (.seq (.seq (.seq (.gate (.cnot 13 5)) (.gate (.cnot 12 5))) (.seq (.gate (.cnot 17 0)) (.gate (.cnot 14 0)))) (.seq (.seq (.gate (.cnot 4 0)) (.gate (.cnot 3 0))) (.seq (.gate (.cnot 2 0)) (.gate (.gidneyAndDg 0 5 20)))))
private def dillon2010GidneyTD3C2_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 4 0))) (.seq (.gate (.cnot 13 0)) (.gate (.cnot 14 0)))) (.seq (.seq (.gate (.cnot 17 0)) (.gate (.cnot 1 0))) (.seq (.gate (.gidneyAndDg 0 5 21)) (.gate (.cnot 1 0)))))
private def dillon2010GidneyTD3C2_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 0)) (.gate (.cnot 12 5))) (.seq (.gate (.cnot 13 5)) (.gate (.cnot 15 5)))) (.seq (.seq (.gate (.cnot 16 5)) (.gate (.cnot 17 4))) (.seq (.gate (.cnot 16 4)) (.gate (.cnot 14 4)))))
private def dillon2010GidneyTD3C2_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 2)) (.gate (.cnot 13 2))) (.seq (.gate (.cnot 3 2)) (.gate (.cnot 2 4)))) (.seq (.seq (.gate (.gidneyAndDg 4 2 22)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 3 2)) (.gate (.cnot 13 2)))))
private def dillon2010GidneyTD3C2_b28 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 2)) (.gate (.cnot 14 4))) (.seq (.gate (.cnot 16 4)) (.gate (.cnot 17 4)))) (.seq (.seq (.gate (.cnot 14 2)) (.gate (.cnot 4 2))) (.seq (.gate (.cnot 13 1)) (.gate (.cnot 12 1)))))
private def dillon2010GidneyTD3C2_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 1)) (.gate (.gidneyAndDg 2 1 15))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 12 1)))) (.seq (.seq (.gate (.cnot 13 1)) (.gate (.cnot 4 2))) (.seq (.gate (.cnot 14 2)) (.gate (.cnot 2 0)))))
private def dillon2010GidneyTD3C2_b30 : QProg := (.seq (.seq (.seq (.gate (.cnot 14 2)) (.gate (.cnot 4 2))) (.seq (.gate (.cnot 12 0)) (.gate (.cnot 5 0)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 1 0))) (.seq (.gate (.gidneyAndDg 2 0 16)) (.gate (.cnot 1 0)))))
private def dillon2010GidneyTD3C2_b31 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 0)) (.gate (.cnot 12 0))) (.seq (.gate (.cnot 4 2)) (.gate (.cnot 14 2)))) (.seq (.seq (.gate (.cnot 13 1)) (.gate (.cnot 12 1))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 13 0)))))
private def dillon2010GidneyTD3C2_b32 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 0)) (.gate (.gidneyAndDg 1 0 17))) (.seq (.gate (.cnot 1 0)) (.gate (.cnot 2 0)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 13 0))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 12 1)))))
private def dillon2010GidneyTD3C2_b33 : QProg := (.seq (.seq (.seq (.gate (.cnot 13 1)) (.gate (.gidneyAndDg 0 1 12))) (.seq (.gate (.cnot 2 1)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.gidneyAndDg 0 1 13)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 2 1)) (.gate (.cnot 2 0)))))
private def dillon2010GidneyTD3C2_b34 : QProg := (.seq (.seq (.gate (.cnot 1 0)) (.gate (.gidneyAndDg 1 0 14))) (.seq (.gate (.cnot 1 0)) (.gate (.cnot 2 0))))

def dillon2010GidneyTD3C2 : QCircuit :=
  { width := 27
    prog  := (.seq (.seq (.seq (.seq (.seq dillon2010GidneyTD3C2_b0 dillon2010GidneyTD3C2_b1) (.seq dillon2010GidneyTD3C2_b2 dillon2010GidneyTD3C2_b3)) (.seq (.seq dillon2010GidneyTD3C2_b4 dillon2010GidneyTD3C2_b5) (.seq dillon2010GidneyTD3C2_b6 dillon2010GidneyTD3C2_b7))) (.seq (.seq (.seq dillon2010GidneyTD3C2_b8 dillon2010GidneyTD3C2_b9) (.seq dillon2010GidneyTD3C2_b10 dillon2010GidneyTD3C2_b11)) (.seq (.seq dillon2010GidneyTD3C2_b12 dillon2010GidneyTD3C2_b13) (.seq dillon2010GidneyTD3C2_b14 (.seq dillon2010GidneyTD3C2_b15 dillon2010GidneyTD3C2_b16))))) (.seq (.seq (.seq (.seq dillon2010GidneyTD3C2_b17 dillon2010GidneyTD3C2_b18) (.seq dillon2010GidneyTD3C2_b19 dillon2010GidneyTD3C2_b20)) (.seq (.seq dillon2010GidneyTD3C2_b21 dillon2010GidneyTD3C2_b22) (.seq dillon2010GidneyTD3C2_b23 (.seq dillon2010GidneyTD3C2_b24 dillon2010GidneyTD3C2_b25)))) (.seq (.seq (.seq dillon2010GidneyTD3C2_b26 dillon2010GidneyTD3C2_b27) (.seq dillon2010GidneyTD3C2_b28 dillon2010GidneyTD3C2_b29)) (.seq (.seq dillon2010GidneyTD3C2_b30 dillon2010GidneyTD3C2_b31) (.seq dillon2010GidneyTD3C2_b32 (.seq dillon2010GidneyTD3C2_b33 dillon2010GidneyTD3C2_b34)))))) }

theorem dillon2010GidneyTD3C2_wf : dillon2010GidneyTD3C2.wf = true := rfl

theorem dillon2010GidneyTD3C2_model : dillon2010GidneyTD3C2.isGidneyAnd = true := rfl

theorem dillon2010GidneyTD3C2_correct :
    ∀ x b : BitVec 6,
      gidneyValidScalar 27 dillon2010GidneyTD3C2.prog.toList (packState6 27 x b) ∧
      evalGatesState 27 dillon2010GidneyTD3C2.prog.toList (packState6 27 x b) =
        packState6 27 x (b ^^^ dillon2010Sbox x) :=
  verifyDillonC2_sound dillon2010GidneyTD3C2 0#6 rfl

private theorem dillon2010GidneyTD3C2_gmet : dillonGidneyMetrics dillon2010GidneyTD3C2 true = (3, 5, 32) := rfl

theorem dillon2010GidneyTD3C2_metrics :
    dillon2010GidneyTD3C2.width = 27 ∧
    dillon2010GidneyTD3C2.countX = 0 ∧
    dillon2010GidneyTD3C2.countCNOT = 254 ∧
    dillon2010GidneyTD3C2.countToffoli = 0 ∧
    dillon2010GidneyTD3C2.countAnd = 11 ∧
    dillon2010GidneyTD3C2.countAndDg = 11 ∧
    dillon2010GidneyTD3C2.gidneyTCount = 44 ∧
    dillon2010GidneyTD3C2.toffoliDepth = 3 ∧
    dillon2010GidneyTD3C2.fullDepth = 148 ∧
    dillonGidneyMetrics dillon2010GidneyTD3C2 true = (3, 5, 32) ∧
    3 * 32 = 96 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, dillon2010GidneyTD3C2_gmet, rfl⟩

end QuantumAES
