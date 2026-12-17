import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `aes_nct_w20_c2.json`

- Model: `unitary_nct`, Mapping: `C2_out_of_place_xor`
- Auto-generated directly from `data/aes_nct_w20_c2.json` (zero manual transcription).
-/

namespace QuantumAES

private def aesNctW20C2_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 7)) (.gate (.cnot 4 7))) (.seq (.gate (.cnot 1 7)) (.gate (.cnot 5 2)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 6 5))) (.seq (.gate (.cnot 1 2)) (.gate (.cnot 0 4)))))
private def aesNctW20C2_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 1)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 7 4)) (.gate (.cnot 2 3)))) (.seq (.seq (.gate (.cnot 9 8)) (.gate (.cnot 13 9))) (.seq (.gate (.cnot 15 14)) (.gate (.cnot 11 15)))))
private def aesNctW20C2_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 12)) (.gate (.cnot 15 13))) (.seq (.gate (.cnot 8 15)) (.gate (.cnot 14 10)))) (.seq (.seq (.gate (.toffoli 2 0 16)) (.gate (.toffoli 6 7 17))) (.seq (.gate (.cnot 6 2)) (.gate (.cnot 7 0)))))
private def aesNctW20C2_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 17)) (.gate (.toffoli 2 0 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 6 2)))) (.seq (.seq (.gate (.cnot 7 0)) (.gate (.toffoli 1 3 18))) (.seq (.gate (.toffoli 4 5 19)) (.gate (.cnot 4 1)))))
private def aesNctW20C2_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 3)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 1 3 18)) (.gate (.cnot 18 19)))) (.seq (.seq (.gate (.cnot 4 1)) (.gate (.cnot 5 3))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 16 17)))))
private def aesNctW20C2_b5 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 16)) (.gate (.cnot 19 17))) (.seq (.gate (.cnot 1 2)) (.gate (.cnot 4 6)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 7))) (.seq (.gate (.toffoli 2 0 18)) (.gate (.toffoli 6 7 19)))))
private def aesNctW20C2_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.cnot 7 0))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 0 18)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 6 2))) (.seq (.gate (.cnot 7 0)) (.gate (.cnot 5 7)))))
private def aesNctW20C2_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 4 6))) (.seq (.gate (.cnot 1 2)) (.gate (.cnot 1 3)))) (.seq (.seq (.gate (.cnot 4 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 6 7)) (.gate (.cnot 3 18)))))
private def aesNctW20C2_b8 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 18)) (.gate (.cnot 5 19))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 0 17)))) (.seq (.seq (.gate (.cnot 0 19)) (.gate (.cnot 7 17))) (.seq (.gate (.cnot 7 18)) (.gate (.cnot 1 3)))))
private def aesNctW20C2_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 6 7)) (.gate (.toffoli 16 19 17)))) (.seq (.seq (.gate (.toffoli 17 18 19)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 17 19)))))
private def aesNctW20C2_b10 : QProg := (.seq (.seq (.seq (.gate (.toffoli 19 17 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 16 19)) (.gate (.toffoli 16 18 19)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 17 19))) (.seq (.gate (.cnot 19 16)) (.gate (.toffoli 17 19 8)))))
private def aesNctW20C2_b11 : QProg := (.seq (.seq (.seq (.gate (.toffoli 18 8 16)) (.gate (.toffoli 17 19 8))) (.seq (.gate (.toffoli 18 8 16)) (.gate (.cnot 18 17)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 18 19)) (.gate (.cnot 13 10)))))
private def aesNctW20C2_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 10 11)) (.gate (.cnot 11 10))) (.seq (.gate (.cnot 8 12)) (.gate (.cnot 15 14)))) (.seq (.seq (.gate (.cnot 14 12)) (.gate (.cnot 12 14))) (.seq (.gate (.toffoli 18 2 10)) (.gate (.toffoli 19 6 11)))))
private def aesNctW20C2_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 2))) (.seq (.gate (.cnot 10 11)) (.gate (.toffoli 18 2 10)))) (.seq (.seq (.gate (.cnot 10 11)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 16 3 15)))))
private def aesNctW20C2_b14 : QProg := (.seq (.seq (.seq (.gate (.toffoli 17 5 8)) (.gate (.cnot 17 16))) (.seq (.gate (.cnot 5 3)) (.gate (.cnot 15 8)))) (.seq (.seq (.gate (.toffoli 16 3 15)) (.gate (.cnot 15 8))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 5 3)))))
private def aesNctW20C2_b15 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 1 13)) (.gate (.toffoli 17 4 9))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 4 1)))) (.seq (.seq (.gate (.cnot 13 9)) (.gate (.toffoli 16 1 13))) (.seq (.gate (.cnot 13 9)) (.gate (.cnot 17 16)))))
private def aesNctW20C2_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 1)) (.gate (.toffoli 18 0 14))) (.seq (.gate (.toffoli 19 7 12)) (.gate (.cnot 19 18)))) (.seq (.seq (.gate (.cnot 7 0)) (.gate (.cnot 14 12))) (.seq (.gate (.toffoli 18 0 14)) (.gate (.cnot 14 12)))))
private def aesNctW20C2_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 7 0))) (.seq (.gate (.cnot 11 10)) (.gate (.cnot 10 11)))) (.seq (.seq (.gate (.cnot 13 10)) (.gate (.cnot 9 11))) (.seq (.gate (.cnot 12 14)) (.gate (.cnot 14 12)))))
private def aesNctW20C2_b18 : QProg := (.seq (.seq (.seq (.gate (.cnot 15 14)) (.gate (.cnot 8 12))) (.seq (.gate (.cnot 16 18)) (.gate (.cnot 17 19)))) (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 4 6))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 7)))))
private def aesNctW20C2_b19 : QProg := (.seq (.seq (.seq (.gate (.toffoli 18 2 13)) (.gate (.toffoli 19 6 9))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 2)))) (.seq (.seq (.gate (.cnot 13 9)) (.gate (.toffoli 18 2 13))) (.seq (.gate (.toffoli 19 7 8)) (.gate (.cnot 13 9)))))
private def aesNctW20C2_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 8 15)) (.gate (.cnot 18 19)))) (.seq (.seq (.gate (.cnot 0 7)) (.gate (.toffoli 18 0 15))) (.seq (.gate (.toffoli 19 7 8)) (.gate (.cnot 8 15)))))
private def aesNctW20C2_b21 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 7)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 5 7)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.cnot 4 6)) (.gate (.cnot 1 2))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 16 18)))))
private def aesNctW20C2_b22 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 19 17)) (.gate (.toffoli 17 18 19))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 19 18)))) (.seq (.seq (.gate (.cnot 17 19)) (.gate (.toffoli 19 17 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 16 19)))))
private def aesNctW20C2_b23 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 18 19)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 19 16)))) (.seq (.seq (.gate (.toffoli 17 19 8)) (.gate (.toffoli 18 8 16))) (.seq (.gate (.toffoli 17 19 8)) (.gate (.toffoli 18 8 16)))))
private def aesNctW20C2_b24 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 17)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 18 19)))) (.seq (.seq (.gate (.cnot 6 7)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 4 5)) (.gate (.cnot 1 3)))))
private def aesNctW20C2_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 18)) (.gate (.cnot 7 17))) (.seq (.gate (.cnot 0 19)) (.gate (.cnot 0 17)))) (.seq (.seq (.gate (.cnot 0 16)) (.gate (.cnot 5 19))) (.seq (.gate (.cnot 5 18)) (.gate (.cnot 3 18)))))
private def aesNctW20C2_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 7)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 4 5)) (.gate (.cnot 1 3)))) (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 4 6))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 7)))))
private def aesNctW20C2_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 0)) (.gate (.cnot 6 2))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 0 18)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 7 0))) (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 6 7 19)))))
private def aesNctW20C2_b28 : QProg := (.seq (.seq (.seq (.gate (.toffoli 2 0 18)) (.gate (.cnot 5 7))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 4 6)))) (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 19 17))) (.seq (.gate (.cnot 18 16)) (.gate (.cnot 16 17)))))
private def aesNctW20C2_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 17 16)) (.gate (.cnot 5 3))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 18 19)))) (.seq (.seq (.gate (.toffoli 1 3 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 5 3)) (.gate (.cnot 4 1)))))
private def aesNctW20C2_b30 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 5 19)) (.gate (.toffoli 1 3 18))) (.seq (.gate (.cnot 7 0)) (.gate (.cnot 6 2)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.toffoli 2 0 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 7 0)))))
private def aesNctW20C2_b31 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 6 7 17))) (.seq (.gate (.toffoli 2 0 16)) (.gate (.cnot 2 3)))) (.seq (.seq (.gate (.cnot 7 4)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 6 1)) (.gate (.cnot 0 4)))))
private def aesNctW20C2_b32 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 2)) (.gate (.cnot 6 5))) (.seq (.gate (.cnot 0 5)) (.gate (.cnot 5 2)))) (.seq (.seq (.gate (.cnot 1 7)) (.gate (.cnot 4 7))) (.seq (.gate (.cnot 3 7)) (.gate (.cnot 14 10)))))
private def aesNctW20C2_b33 : QProg := (.seq (.seq (.seq (.gate (.cnot 9 11)) (.gate (.cnot 8 15))) (.seq (.gate (.cnot 15 13)) (.gate (.cnot 11 12)))) (.seq (.seq (.gate (.cnot 11 15)) (.gate (.cnot 15 14))) (.seq (.gate (.cnot 13 9)) (.gate (.cnot 9 8)))))
private def aesNctW20C2_b34 : QProg := (.seq (.seq (.gate (.x 8)) (.gate (.x 9))) (.seq (.gate (.x 13)) (.gate (.x 14))))

def aesNctW20C2 : QCircuit :=
  { width := 20
    prog  := (.seq (.seq (.seq (.seq (.seq aesNctW20C2_b0 aesNctW20C2_b1) (.seq aesNctW20C2_b2 aesNctW20C2_b3)) (.seq (.seq aesNctW20C2_b4 aesNctW20C2_b5) (.seq aesNctW20C2_b6 aesNctW20C2_b7))) (.seq (.seq (.seq aesNctW20C2_b8 aesNctW20C2_b9) (.seq aesNctW20C2_b10 aesNctW20C2_b11)) (.seq (.seq aesNctW20C2_b12 aesNctW20C2_b13) (.seq aesNctW20C2_b14 (.seq aesNctW20C2_b15 aesNctW20C2_b16))))) (.seq (.seq (.seq (.seq aesNctW20C2_b17 aesNctW20C2_b18) (.seq aesNctW20C2_b19 aesNctW20C2_b20)) (.seq (.seq aesNctW20C2_b21 aesNctW20C2_b22) (.seq aesNctW20C2_b23 (.seq aesNctW20C2_b24 aesNctW20C2_b25)))) (.seq (.seq (.seq aesNctW20C2_b26 aesNctW20C2_b27) (.seq aesNctW20C2_b28 aesNctW20C2_b29)) (.seq (.seq aesNctW20C2_b30 aesNctW20C2_b31) (.seq aesNctW20C2_b32 (.seq aesNctW20C2_b33 aesNctW20C2_b34)))))) }

theorem aesNctW20C2_wf : aesNctW20C2.wf = true := rfl

theorem aesNctW20C2_model : aesNctW20C2.isUnitaryNCT = true := rfl

theorem aesNctW20C2_correct :
    ∀ x b : BitVec 8,
      gidneyValidScalar 20 aesNctW20C2.prog.toList (packState8 20 x b) ∧
      evalGatesState 20 aesNctW20C2.prog.toList (packState8 20 x b) =
        packState8 20 x (b ^^^ aesSbox x) :=
  verifyAesC2_sound aesNctW20C2 3#8 rfl

theorem aesNctW20C2_metrics :
    aesNctW20C2.width = 20 ∧
    aesNctW20C2.countX = 4 ∧
    aesNctW20C2.countCNOT = 220 ∧
    aesNctW20C2.countToffoli = 52 ∧
    aesNctW20C2.countAnd = 0 ∧
    aesNctW20C2.countAndDg = 0 ∧
    aesNctW20C2.toffoliDepth = 31 ∧
    aesNctW20C2.fullDepth = 103 ∧
    31 * 20 = 620 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAES
