import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `aes_nct_w21_c1.json`

- Model: `unitary_nct`, Mapping: `C1_out_of_place_zero`
- Auto-generated directly from `data/aes_nct_w21_c1.json` (zero manual transcription).
-/

namespace QuantumAES

private def aesNctW21C1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 6 1))) (.seq (.gate (.cnot 5 6)) (.gate (.cnot 3 4)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 5 7)))))
private def aesNctW21C1_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.toffoli 6 0 17)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 16 17))) (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 16 17)))))
private def aesNctW21C1_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.toffoli 7 3 19)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW21C1_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 18 16))) (.seq (.gate (.cnot 19 17)) (.gate (.cnot 2 4)))))
private def aesNctW21C1_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 3 0)) (.gate (.toffoli 4 1 18)))) (.seq (.seq (.gate (.toffoli 6 0 19)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 18 19)))))
private def aesNctW21C1_b5 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4)))))
private def aesNctW21C1_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 5)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 5 17)) (.gate (.cnot 5 18))) (.seq (.gate (.cnot 3 16)) (.gate (.cnot 3 18)))))
private def aesNctW21C1_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 19)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 2 5)))) (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 6 0)) (.gate (.toffoli 16 19 17)))))
private def aesNctW21C1_b8 : QProg := (.seq (.seq (.seq (.gate (.toffoli 17 18 19)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 17 19)))) (.seq (.seq (.gate (.toffoli 19 17 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 16 19)) (.gate (.toffoli 16 18 19)))))
private def aesNctW21C1_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 17 19))) (.seq (.gate (.cnot 19 16)) (.gate (.toffoli 17 19 20)))) (.seq (.seq (.gate (.toffoli 18 20 16)) (.gate (.toffoli 17 19 20))) (.seq (.gate (.cnot 18 17)) (.gate (.cnot 18 19)))))
private def aesNctW21C1_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 18 4 9)) (.gate (.toffoli 19 6 15)))) (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 9 15)) (.gate (.toffoli 18 4 9)))))
private def aesNctW21C1_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 9 15)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 16 5 8)))) (.seq (.seq (.gate (.toffoli 17 3 12)) (.gate (.cnot 17 16))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 8 12)))))
private def aesNctW21C1_b12 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 5 8)) (.gate (.cnot 8 12))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 3 5)))) (.seq (.seq (.gate (.toffoli 16 2 11)) (.gate (.toffoli 17 7 13))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 7 2)))))
private def aesNctW21C1_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 16 2 11))) (.seq (.gate (.cnot 11 13)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.toffoli 18 1 10))) (.seq (.gate (.toffoli 19 0 14)) (.gate (.cnot 19 18)))))
private def aesNctW21C1_b14 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 10 14))) (.seq (.gate (.toffoli 18 1 10)) (.gate (.cnot 10 14)))) (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 15 9)) (.gate (.cnot 9 15)))))
private def aesNctW21C1_b15 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 9)) (.gate (.cnot 13 15))) (.seq (.gate (.cnot 14 10)) (.gate (.cnot 10 14)))) (.seq (.seq (.gate (.cnot 8 10)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 16 18)) (.gate (.cnot 17 19)))))
private def aesNctW21C1_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.toffoli 18 4 11)) (.gate (.toffoli 19 6 13))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 6 4)))))
private def aesNctW21C1_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 18 4 11))) (.seq (.gate (.toffoli 19 0 12)) (.gate (.cnot 11 13)))) (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 12 8)) (.gate (.cnot 18 19)))))
private def aesNctW21C1_b18 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 0)) (.gate (.toffoli 18 1 8))) (.seq (.gate (.toffoli 19 0 12)) (.gate (.cnot 12 8)))) (.seq (.seq (.gate (.cnot 1 0)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1)))))
private def aesNctW21C1_b19 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 16 18)))) (.seq (.seq (.gate (.toffoli 16 19 17)) (.gate (.toffoli 17 18 19))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 19 18)))))
private def aesNctW21C1_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 17 19)) (.gate (.toffoli 19 17 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 16 19)))) (.seq (.seq (.gate (.toffoli 16 18 19)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 19 16)))))
private def aesNctW21C1_b21 : QProg := (.seq (.seq (.seq (.gate (.toffoli 17 19 20)) (.gate (.toffoli 18 20 16))) (.seq (.gate (.toffoli 17 19 20)) (.gate (.cnot 18 17)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 18 19)) (.gate (.cnot 6 0)))))
private def aesNctW21C1_b22 : QProg := (.seq (.seq (.seq (.gate (.cnot 4 1)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 2 5)) (.gate (.cnot 0 16)))) (.seq (.seq (.gate (.cnot 1 17)) (.gate (.cnot 3 19))) (.seq (.gate (.cnot 3 18)) (.gate (.cnot 3 16)))))
private def aesNctW21C1_b23 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 18)) (.gate (.cnot 5 17))) (.seq (.gate (.cnot 6 0)) (.gate (.cnot 4 1)))) (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 2 5))) (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6)))))
private def aesNctW21C1_b24 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 4 1 18))) (.seq (.gate (.cnot 18 19)) (.gate (.cnot 0 1)))))
private def aesNctW21C1_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 19))) (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 2 4)) (.gate (.cnot 19 17)))))
private def aesNctW21C1_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 3 5)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.cnot 18 19)))))
private def aesNctW21C1_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 5)) (.gate (.cnot 7 2))) (.seq (.gate (.toffoli 7 3 19)) (.gate (.toffoli 2 5 18)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 16 17)) (.gate (.toffoli 4 1 16)))))
private def aesNctW21C1_b28 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 17)))) (.seq (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 6 2))) (.seq (.gate (.cnot 5 7)) (.gate (.cnot 0 1)))))
private def aesNctW21C1_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 0)) (.gate (.cnot 0 5))) (.seq (.gate (.cnot 3 4)) (.gate (.cnot 5 6)))) (.seq (.seq (.gate (.cnot 6 1)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 11 12)) (.gate (.cnot 15 14)))))
private def aesNctW21C1_b30 : QProg := (.seq (.seq (.seq (.gate (.cnot 14 9)) (.gate (.cnot 8 15))) (.seq (.gate (.cnot 15 10)) (.gate (.cnot 13 15)))) (.seq (.seq (.gate (.cnot 9 10)) (.gate (.cnot 10 8))) (.seq (.gate (.cnot 8 11)) (.gate (.cnot 11 14)))))
private def aesNctW21C1_b31 : QProg := (.seq (.seq (.gate (.cnot 12 10)) (.seq (.gate (.cnot 15 11)) (.gate (.cnot 13 8)))) (.seq (.seq (.gate (.x 8)) (.gate (.x 9))) (.seq (.gate (.x 13)) (.gate (.x 14)))))

def aesNctW21C1 : QCircuit :=
  { width := 21
    prog  := (.seq (.seq (.seq (.seq (.seq aesNctW21C1_b0 aesNctW21C1_b1) (.seq aesNctW21C1_b2 aesNctW21C1_b3)) (.seq (.seq aesNctW21C1_b4 aesNctW21C1_b5) (.seq aesNctW21C1_b6 aesNctW21C1_b7))) (.seq (.seq (.seq aesNctW21C1_b8 aesNctW21C1_b9) (.seq aesNctW21C1_b10 aesNctW21C1_b11)) (.seq (.seq aesNctW21C1_b12 aesNctW21C1_b13) (.seq aesNctW21C1_b14 aesNctW21C1_b15)))) (.seq (.seq (.seq (.seq aesNctW21C1_b16 aesNctW21C1_b17) (.seq aesNctW21C1_b18 aesNctW21C1_b19)) (.seq (.seq aesNctW21C1_b20 aesNctW21C1_b21) (.seq aesNctW21C1_b22 aesNctW21C1_b23))) (.seq (.seq (.seq aesNctW21C1_b24 aesNctW21C1_b25) (.seq aesNctW21C1_b26 aesNctW21C1_b27)) (.seq (.seq aesNctW21C1_b28 aesNctW21C1_b29) (.seq aesNctW21C1_b30 aesNctW21C1_b31))))) }

theorem aesNctW21C1_wf : aesNctW21C1.wf = true := rfl

theorem aesNctW21C1_model : aesNctW21C1.isUnitaryNCT = true := rfl

theorem aesNctW21C1_correct :
    ∀ x : BitVec 8,
      gidneyValidScalar 21 aesNctW21C1.prog.toList (packState8 21 x 0#8) ∧
      evalGatesState 21 aesNctW21C1.prog.toList (packState8 21 x 0#8) =
        packState8 21 x (aesSbox x) :=
  verifyAesC1_sound aesNctW21C1 rfl

theorem aesNctW21C1_metrics :
    aesNctW21C1.width = 21 ∧
    aesNctW21C1.countX = 4 ∧
    aesNctW21C1.countCNOT = 201 ∧
    aesNctW21C1.countToffoli = 50 ∧
    aesNctW21C1.countAnd = 0 ∧
    aesNctW21C1.countAndDg = 0 ∧
    aesNctW21C1.toffoliDepth = 29 ∧
    aesNctW21C1.fullDepth = 99 ∧
    29 * 21 = 609 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAES
