import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `aes_nct_w20_c1.json`

- Model: `unitary_nct`, Mapping: `C1_out_of_place_zero`
- Auto-generated directly from `data/aes_nct_w20_c1.json` (zero manual transcription).
-/

namespace QuantumAES

private def aesNctW20C1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 6 1))) (.seq (.gate (.cnot 5 6)) (.gate (.cnot 3 4)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 5 7)))))
private def aesNctW20C1_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.toffoli 6 0 17)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 16 17))) (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 16 17)))))
private def aesNctW20C1_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.toffoli 7 3 19)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW20C1_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 18 16))) (.seq (.gate (.cnot 19 17)) (.gate (.cnot 2 4)))))
private def aesNctW20C1_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 3 0)) (.gate (.toffoli 4 1 18)))) (.seq (.seq (.gate (.toffoli 6 0 19)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 18 19)))))
private def aesNctW20C1_b5 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4)))))
private def aesNctW20C1_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 5)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 5 17)) (.gate (.cnot 5 18))) (.seq (.gate (.cnot 3 16)) (.gate (.cnot 3 18)))))
private def aesNctW20C1_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 19)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 2 5)))) (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 6 0)) (.gate (.toffoli 16 19 17)))))
private def aesNctW20C1_b8 : QProg := (.seq (.seq (.seq (.gate (.toffoli 17 18 19)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 17 19)))) (.seq (.seq (.gate (.toffoli 19 17 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 16 19)) (.gate (.toffoli 16 18 19)))))
private def aesNctW20C1_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 17 19))) (.seq (.gate (.cnot 19 16)) (.gate (.toffoli 17 19 8)))) (.seq (.seq (.gate (.toffoli 18 8 16)) (.gate (.toffoli 17 19 8))) (.seq (.gate (.cnot 18 17)) (.gate (.cnot 18 19)))))
private def aesNctW20C1_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 18 4 9)) (.gate (.toffoli 19 6 15)))) (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 9 15)) (.gate (.toffoli 18 4 9)))))
private def aesNctW20C1_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 9 15)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 16 5 8)))) (.seq (.seq (.gate (.toffoli 17 3 12)) (.gate (.cnot 17 16))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 8 12)))))
private def aesNctW20C1_b12 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 5 8)) (.gate (.cnot 8 12))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 3 5)))) (.seq (.seq (.gate (.toffoli 16 2 11)) (.gate (.toffoli 17 7 13))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 7 2)))))
private def aesNctW20C1_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 16 2 11))) (.seq (.gate (.cnot 11 13)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.toffoli 18 1 10))) (.seq (.gate (.toffoli 19 0 14)) (.gate (.cnot 19 18)))))
private def aesNctW20C1_b14 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 10 14))) (.seq (.gate (.toffoli 18 1 10)) (.gate (.cnot 10 14)))) (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 15 9)) (.gate (.cnot 9 15)))))
private def aesNctW20C1_b15 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 9)) (.gate (.cnot 13 15))) (.seq (.gate (.cnot 14 10)) (.gate (.cnot 10 14)))) (.seq (.seq (.gate (.cnot 8 10)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 16 18)) (.gate (.cnot 17 19)))))
private def aesNctW20C1_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.toffoli 18 4 11)) (.gate (.toffoli 19 6 13))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 4)))))
private def aesNctW20C1_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 18 4 11))) (.seq (.gate (.toffoli 19 0 12)) (.gate (.cnot 11 13)))) (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 12 8)) (.gate (.cnot 18 19)))))
private def aesNctW20C1_b18 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 0)) (.gate (.toffoli 18 1 8))) (.seq (.gate (.toffoli 19 0 12)) (.gate (.cnot 12 8)))) (.seq (.seq (.gate (.cnot 1 0)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1)))))
private def aesNctW20C1_b19 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 16 18)))) (.seq (.seq (.gate (.toffoli 16 19 17)) (.gate (.toffoli 17 18 19))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 19 18)))))
private def aesNctW20C1_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 17 19)) (.gate (.toffoli 19 17 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 16 19)))) (.seq (.seq (.gate (.toffoli 16 18 19)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 19 16)))))
private def aesNctW20C1_b21 : QProg := (.seq (.seq (.seq (.gate (.toffoli 17 19 8)) (.gate (.toffoli 18 8 16))) (.seq (.gate (.toffoli 17 19 8)) (.gate (.toffoli 18 8 16)))) (.seq (.seq (.gate (.cnot 18 17)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 18 19)))))
private def aesNctW20C1_b22 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 0)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 7 3)) (.gate (.cnot 2 5)))) (.seq (.seq (.gate (.cnot 0 16)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 3 19)) (.gate (.cnot 3 18)))))
private def aesNctW20C1_b23 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 16)) (.gate (.cnot 5 18))) (.seq (.gate (.cnot 5 17)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 4 1)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 2 5)) (.gate (.cnot 2 4)))))
private def aesNctW20C1_b24 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 18 19)))))
private def aesNctW20C1_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4))) (.seq (.gate (.toffoli 6 0 19)) (.gate (.toffoli 4 1 18)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4)))))
private def aesNctW20C1_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 17)) (.gate (.cnot 18 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 3 5)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW20C1_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 7 2)) (.gate (.toffoli 7 3 19)))) (.seq (.seq (.gate (.toffoli 2 5 18)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 16 17)))))
private def aesNctW20C1_b28 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.toffoli 6 0 17)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.cnot 6 2)) (.gate (.cnot 5 7)))))
private def aesNctW20C1_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 5)) (.gate (.cnot 3 4)))) (.seq (.seq (.gate (.cnot 5 6)) (.gate (.cnot 6 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 11 12)))))
private def aesNctW20C1_b30 : QProg := (.seq (.seq (.seq (.gate (.cnot 15 14)) (.gate (.cnot 14 9))) (.seq (.gate (.cnot 8 15)) (.gate (.cnot 15 10)))) (.seq (.seq (.gate (.cnot 13 15)) (.gate (.cnot 9 10))) (.seq (.gate (.cnot 10 8)) (.gate (.cnot 8 11)))))
private def aesNctW20C1_b31 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 14)) (.gate (.cnot 12 10))) (.seq (.gate (.cnot 15 11)) (.gate (.cnot 13 8)))) (.seq (.seq (.gate (.x 8)) (.gate (.x 9))) (.seq (.gate (.x 13)) (.gate (.x 14)))))

def aesNctW20C1 : QCircuit :=
  { width := 20
    prog  := (.seq (.seq (.seq (.seq (.seq aesNctW20C1_b0 aesNctW20C1_b1) (.seq aesNctW20C1_b2 aesNctW20C1_b3)) (.seq (.seq aesNctW20C1_b4 aesNctW20C1_b5) (.seq aesNctW20C1_b6 aesNctW20C1_b7))) (.seq (.seq (.seq aesNctW20C1_b8 aesNctW20C1_b9) (.seq aesNctW20C1_b10 aesNctW20C1_b11)) (.seq (.seq aesNctW20C1_b12 aesNctW20C1_b13) (.seq aesNctW20C1_b14 aesNctW20C1_b15)))) (.seq (.seq (.seq (.seq aesNctW20C1_b16 aesNctW20C1_b17) (.seq aesNctW20C1_b18 aesNctW20C1_b19)) (.seq (.seq aesNctW20C1_b20 aesNctW20C1_b21) (.seq aesNctW20C1_b22 aesNctW20C1_b23))) (.seq (.seq (.seq aesNctW20C1_b24 aesNctW20C1_b25) (.seq aesNctW20C1_b26 aesNctW20C1_b27)) (.seq (.seq aesNctW20C1_b28 aesNctW20C1_b29) (.seq aesNctW20C1_b30 aesNctW20C1_b31))))) }

theorem aesNctW20C1_wf : aesNctW20C1.wf = true := rfl

theorem aesNctW20C1_model : aesNctW20C1.isUnitaryNCT = true := rfl

theorem aesNctW20C1_correct :
    ∀ x : BitVec 8,
      gidneyValidScalar 20 aesNctW20C1.prog.toList (packState8 20 x 0#8) ∧
      evalGatesState 20 aesNctW20C1.prog.toList (packState8 20 x 0#8) =
        packState8 20 x (aesSbox x) :=
  verifyAesC1_sound aesNctW20C1 rfl

theorem aesNctW20C1_metrics :
    aesNctW20C1.width = 20 ∧
    aesNctW20C1.countX = 4 ∧
    aesNctW20C1.countCNOT = 201 ∧
    aesNctW20C1.countToffoli = 51 ∧
    aesNctW20C1.countAnd = 0 ∧
    aesNctW20C1.countAndDg = 0 ∧
    aesNctW20C1.toffoliDepth = 30 ∧
    aesNctW20C1.fullDepth = 100 ∧
    30 * 20 = 600 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAES
