import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `aes_nct_w30_48toff_par_c1.json`

- Model: `unitary_nct`, Mapping: `C1_out_of_place_zero`
- Auto-generated directly from `data/aes_nct_w30_48toff_par_c1.json` (zero manual transcription).
-/

namespace QuantumAES

private def aesNctW30_TD18C1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 6 1))) (.seq (.gate (.cnot 5 6)) (.gate (.cnot 3 4)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 5 7)))))
private def aesNctW30_TD18C1_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.toffoli 6 0 17)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 16 17))) (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 16 17)))))
private def aesNctW30_TD18C1_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.toffoli 7 3 19)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW30_TD18C1_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 18 16))) (.seq (.gate (.cnot 19 17)) (.gate (.cnot 2 4)))))
private def aesNctW30_TD18C1_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 3 0)) (.gate (.toffoli 4 1 18)))) (.seq (.seq (.gate (.toffoli 6 0 19)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 18 19)))))
private def aesNctW30_TD18C1_b5 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4)))))
private def aesNctW30_TD18C1_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 5)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 5 17)) (.gate (.cnot 5 18))) (.seq (.gate (.cnot 3 16)) (.gate (.cnot 3 18)))))
private def aesNctW30_TD18C1_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 19)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 2 5)))) (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 6 0)) (.gate (.cnot 17 19)))))
private def aesNctW30_TD18C1_b8 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 18)) (.gate (.toffoli 16 18 24))) (.seq (.gate (.toffoli 17 19 25)) (.gate (.cnot 24 16)))) (.seq (.seq (.gate (.cnot 24 18)) (.gate (.toffoli 19 16 21))) (.seq (.gate (.toffoli 17 18 23)) (.gate (.cnot 24 16)))))
private def aesNctW30_TD18C1_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 24 18)) (.gate (.cnot 18 21))) (.seq (.gate (.cnot 19 21)) (.gate (.cnot 25 21)))) (.seq (.seq (.gate (.cnot 16 23)) (.gate (.cnot 17 23))) (.seq (.gate (.cnot 25 23)) (.gate (.cnot 18 20)))))
private def aesNctW30_TD18C1_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 22)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 18 19)) (.gate (.cnot 25 16)))) (.seq (.seq (.gate (.cnot 25 18)) (.gate (.toffoli 19 16 20))) (.seq (.gate (.toffoli 17 18 22)) (.gate (.cnot 21 23)))))
private def aesNctW30_TD18C1_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 20 22)) (.gate (.cnot 20 26))) (.seq (.gate (.cnot 21 27)) (.gate (.cnot 22 28)))) (.seq (.seq (.gate (.cnot 23 29)) (.gate (.toffoli 22 4 9))) (.seq (.gate (.toffoli 23 6 15)) (.gate (.cnot 23 22)))))
private def aesNctW30_TD18C1_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 9 15))) (.seq (.gate (.toffoli 22 4 9)) (.gate (.cnot 9 15)))) (.seq (.seq (.gate (.cnot 23 22)) (.gate (.cnot 6 4))) (.seq (.gate (.toffoli 20 2 11)) (.gate (.toffoli 21 7 13)))))
private def aesNctW30_TD18C1_b13 : QProg := (.seq (.seq (.seq (.gate (.cnot 21 20)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 20 2 11)))) (.seq (.seq (.gate (.cnot 11 13)) (.gate (.cnot 21 20))) (.seq (.gate (.cnot 7 2)) (.gate (.cnot 15 9)))))
private def aesNctW30_TD18C1_b14 : QProg := (.seq (.seq (.seq (.gate (.cnot 9 15)) (.gate (.cnot 11 9))) (.seq (.gate (.cnot 13 15)) (.gate (.cnot 20 22)))) (.seq (.seq (.gate (.cnot 21 23)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 7 6)) (.gate (.toffoli 22 4 11)))))
private def aesNctW30_TD18C1_b15 : QProg := (.seq (.seq (.seq (.gate (.toffoli 23 6 13)) (.gate (.cnot 23 22))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 11 13)))) (.seq (.seq (.gate (.toffoli 22 4 11)) (.gate (.cnot 11 13))) (.seq (.gate (.cnot 23 22)) (.gate (.cnot 6 4)))))
private def aesNctW30_TD18C1_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 21 23)) (.gate (.cnot 20 22)))) (.seq (.seq (.gate (.toffoli 28 1 10)) (.gate (.toffoli 29 0 14))) (.seq (.gate (.cnot 29 28)) (.gate (.cnot 0 1)))))
private def aesNctW30_TD18C1_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 10 14)) (.gate (.toffoli 28 1 10))) (.seq (.gate (.cnot 10 14)) (.gate (.cnot 29 28)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.toffoli 26 5 8))) (.seq (.gate (.toffoli 27 3 12)) (.gate (.cnot 27 26)))))
private def aesNctW30_TD18C1_b18 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 5)) (.gate (.cnot 8 12))) (.seq (.gate (.toffoli 26 5 8)) (.gate (.cnot 8 12)))) (.seq (.seq (.gate (.cnot 27 26)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 14 10)) (.gate (.cnot 10 14)))))
private def aesNctW30_TD18C1_b19 : QProg := (.seq (.seq (.seq (.gate (.cnot 8 10)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 26 28)) (.gate (.cnot 27 29)))) (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0))) (.seq (.gate (.toffoli 28 1 8)) (.gate (.toffoli 29 0 12)))))
private def aesNctW30_TD18C1_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 29 28)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 8 12)) (.gate (.toffoli 28 1 8)))) (.seq (.seq (.gate (.cnot 8 12)) (.gate (.cnot 29 28))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 3 0)))))
private def aesNctW30_TD18C1_b21 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 27 29))) (.seq (.gate (.cnot 26 28)) (.gate (.cnot 20 26)))) (.seq (.seq (.gate (.cnot 21 27)) (.gate (.cnot 22 28))) (.seq (.gate (.cnot 23 29)) (.gate (.cnot 20 22)))))
private def aesNctW30_TD18C1_b22 : QProg := (.seq (.seq (.seq (.gate (.cnot 21 23)) (.gate (.toffoli 17 18 22))) (.seq (.gate (.toffoli 19 16 20)) (.gate (.cnot 25 18)))) (.seq (.seq (.gate (.cnot 25 16)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 16 22)))))
private def aesNctW30_TD18C1_b23 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 20)) (.gate (.cnot 25 23))) (.seq (.gate (.cnot 17 23)) (.gate (.cnot 16 23)))) (.seq (.seq (.gate (.cnot 25 21)) (.gate (.cnot 19 21))) (.seq (.gate (.cnot 18 21)) (.gate (.cnot 24 18)))))
private def aesNctW30_TD18C1_b24 : QProg := (.seq (.seq (.seq (.gate (.cnot 24 16)) (.gate (.toffoli 17 18 23))) (.seq (.gate (.toffoli 19 16 21)) (.gate (.cnot 24 18)))) (.seq (.seq (.gate (.cnot 24 16)) (.gate (.toffoli 17 19 25))) (.seq (.gate (.toffoli 16 18 24)) (.gate (.cnot 16 18)))))
private def aesNctW30_TD18C1_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 17 19)) (.gate (.cnot 6 0))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 7 3)))) (.seq (.seq (.gate (.cnot 2 5)) (.gate (.cnot 0 16))) (.seq (.gate (.cnot 1 17)) (.gate (.cnot 3 19)))))
private def aesNctW30_TD18C1_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 18)) (.gate (.cnot 3 16))) (.seq (.gate (.cnot 5 18)) (.gate (.cnot 5 17)))) (.seq (.seq (.gate (.cnot 6 0)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 7 3)) (.gate (.cnot 2 5)))))
private def aesNctW30_TD18C1_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 4 1 18)))))
private def aesNctW30_TD18C1_b28 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 19)))) (.seq (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 3 0))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 7 6)))))
private def aesNctW30_TD18C1_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 4)) (.gate (.cnot 19 17))) (.seq (.gate (.cnot 18 16)) (.gate (.cnot 16 17)))) (.seq (.seq (.gate (.cnot 17 16)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 7 2)) (.gate (.cnot 18 19)))))
private def aesNctW30_TD18C1_b30 : QProg := (.seq (.seq (.seq (.gate (.toffoli 2 5 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 7 2)))) (.seq (.seq (.gate (.toffoli 7 3 19)) (.gate (.toffoli 2 5 18))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4)))))
private def aesNctW30_TD18C1_b31 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 17)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.cnot 16 17)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 17))) (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 6 2)))))
private def aesNctW30_TD18C1_b32 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 7)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 2 0)) (.gate (.cnot 0 5)))) (.seq (.seq (.gate (.cnot 3 4)) (.gate (.cnot 5 6))) (.seq (.gate (.cnot 6 1)) (.gate (.cnot 7 6)))))
private def aesNctW30_TD18C1_b33 : QProg := (.seq (.seq (.seq (.gate (.cnot 11 12)) (.gate (.cnot 15 14))) (.seq (.gate (.cnot 14 9)) (.gate (.cnot 8 15)))) (.seq (.seq (.gate (.cnot 15 10)) (.gate (.cnot 13 15))) (.seq (.gate (.cnot 9 10)) (.gate (.cnot 10 8)))))
private def aesNctW30_TD18C1_b34 : QProg := (.seq (.seq (.seq (.gate (.cnot 8 11)) (.gate (.cnot 11 14))) (.seq (.gate (.cnot 12 10)) (.gate (.cnot 15 11)))) (.seq (.seq (.gate (.cnot 13 8)) (.gate (.x 8))) (.seq (.gate (.x 9)) (.gate (.x 13)))))
private def aesNctW30_TD18C1_b35 : QProg := (.gate (.x 14))

def aesNctW30_TD18C1 : QCircuit :=
  { width := 30
    prog  := (.seq (.seq (.seq (.seq (.seq aesNctW30_TD18C1_b0 aesNctW30_TD18C1_b1) (.seq aesNctW30_TD18C1_b2 aesNctW30_TD18C1_b3)) (.seq (.seq aesNctW30_TD18C1_b4 aesNctW30_TD18C1_b5) (.seq aesNctW30_TD18C1_b6 (.seq aesNctW30_TD18C1_b7 aesNctW30_TD18C1_b8)))) (.seq (.seq (.seq aesNctW30_TD18C1_b9 aesNctW30_TD18C1_b10) (.seq aesNctW30_TD18C1_b11 aesNctW30_TD18C1_b12)) (.seq (.seq aesNctW30_TD18C1_b13 aesNctW30_TD18C1_b14) (.seq aesNctW30_TD18C1_b15 (.seq aesNctW30_TD18C1_b16 aesNctW30_TD18C1_b17))))) (.seq (.seq (.seq (.seq aesNctW30_TD18C1_b18 aesNctW30_TD18C1_b19) (.seq aesNctW30_TD18C1_b20 aesNctW30_TD18C1_b21)) (.seq (.seq aesNctW30_TD18C1_b22 aesNctW30_TD18C1_b23) (.seq aesNctW30_TD18C1_b24 (.seq aesNctW30_TD18C1_b25 aesNctW30_TD18C1_b26)))) (.seq (.seq (.seq aesNctW30_TD18C1_b27 aesNctW30_TD18C1_b28) (.seq aesNctW30_TD18C1_b29 aesNctW30_TD18C1_b30)) (.seq (.seq aesNctW30_TD18C1_b31 aesNctW30_TD18C1_b32) (.seq aesNctW30_TD18C1_b33 (.seq aesNctW30_TD18C1_b34 aesNctW30_TD18C1_b35)))))) }

theorem aesNctW30_TD18C1_wf : aesNctW30_TD18C1.wf = true := rfl

theorem aesNctW30_TD18C1_model : aesNctW30_TD18C1.isUnitaryNCT = true := rfl

theorem aesNctW30_TD18C1_correct :
    ∀ x : BitVec 8,
      gidneyValidScalar 30 aesNctW30_TD18C1.prog.toList (packState8 30 x 0#8) ∧
      evalGatesState 30 aesNctW30_TD18C1.prog.toList (packState8 30 x 0#8) =
        packState8 30 x (aesSbox x) :=
  verifyAesC1_sound aesNctW30_TD18C1 rfl

theorem aesNctW30_TD18C1_metrics :
    aesNctW30_TD18C1.width = 30 ∧
    aesNctW30_TD18C1.countX = 4 ∧
    aesNctW30_TD18C1.countCNOT = 229 ∧
    aesNctW30_TD18C1.countToffoli = 48 ∧
    aesNctW30_TD18C1.countAnd = 0 ∧
    aesNctW30_TD18C1.countAndDg = 0 ∧
    aesNctW30_TD18C1.toffoliDepth = 18 ∧
    aesNctW30_TD18C1.fullDepth = 86 ∧
    18 * 30 = 540 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAES
