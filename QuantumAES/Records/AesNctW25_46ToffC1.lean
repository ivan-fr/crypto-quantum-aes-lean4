import QuantumAES.QCircuit

/-!
# Verified Quantum Circuit Witness: `aes_nct_w25_46toff_c1.json`

- Model: `unitary_nct`, Mapping: `C1_out_of_place_zero`
- Auto-generated directly from `data/aes_nct_w25_46toff_c1.json` (zero manual transcription).
-/

namespace QuantumAES

private def aesNctW25_46ToffC1_b0 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 6 1))) (.seq (.gate (.cnot 5 6)) (.gate (.cnot 3 4)))) (.seq (.seq (.gate (.cnot 0 5)) (.gate (.cnot 2 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 5 7)))))
private def aesNctW25_46ToffC1_b1 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 2)) (.gate (.toffoli 4 1 16))) (.seq (.gate (.toffoli 6 0 17)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 16 17))) (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 16 17)))))
private def aesNctW25_46ToffC1_b2 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.toffoli 7 3 19)))) (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 3 5))) (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW25_46ToffC1_b3 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.cnot 7 2))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 18 16))) (.seq (.gate (.cnot 19 17)) (.gate (.cnot 2 4)))))
private def aesNctW25_46ToffC1_b4 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 3 0)) (.gate (.toffoli 4 1 18)))) (.seq (.seq (.gate (.toffoli 6 0 19)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 18 19)))))
private def aesNctW25_46ToffC1_b5 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 18 19))) (.seq (.gate (.cnot 6 4)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1))) (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4)))))
private def aesNctW25_46ToffC1_b6 : QProg := (.seq (.seq (.seq (.gate (.cnot 2 5)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 4 1)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 5 17)) (.gate (.cnot 5 18))) (.seq (.gate (.cnot 3 16)) (.gate (.cnot 3 18)))))
private def aesNctW25_46ToffC1_b7 : QProg := (.seq (.seq (.seq (.gate (.cnot 3 19)) (.gate (.cnot 1 17))) (.seq (.gate (.cnot 0 16)) (.gate (.cnot 2 5)))) (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 4 1))) (.seq (.gate (.cnot 6 0)) (.gate (.cnot 17 19)))))
private def aesNctW25_46ToffC1_b8 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 18)) (.gate (.toffoli 16 18 24))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 24 16)))) (.seq (.seq (.gate (.toffoli 19 16 21)) (.gate (.cnot 24 16))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 19 18)))))
private def aesNctW25_46ToffC1_b9 : QProg := (.seq (.seq (.seq (.gate (.cnot 21 24)) (.gate (.toffoli 18 24 20))) (.seq (.gate (.cnot 21 24)) (.gate (.cnot 19 18)))) (.seq (.seq (.gate (.cnot 24 17)) (.gate (.cnot 21 18))) (.seq (.gate (.toffoli 17 18 22)) (.gate (.cnot 21 18)))))
private def aesNctW25_46ToffC1_b10 : QProg := (.seq (.seq (.seq (.gate (.cnot 24 17)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 24 18)) (.gate (.toffoli 17 18 23)))) (.seq (.seq (.gate (.cnot 24 18)) (.gate (.cnot 19 18))) (.seq (.gate (.cnot 18 20)) (.gate (.cnot 18 21)))))
private def aesNctW25_46ToffC1_b11 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 21)) (.gate (.cnot 16 22))) (.seq (.gate (.cnot 16 23)) (.gate (.cnot 17 23)))) (.seq (.seq (.gate (.cnot 21 23)) (.gate (.cnot 20 22))) (.seq (.gate (.toffoli 22 4 9)) (.gate (.toffoli 23 6 15)))))
private def aesNctW25_46ToffC1_b12 : QProg := (.seq (.seq (.seq (.gate (.cnot 23 22)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 9 15)) (.gate (.toffoli 22 4 9)))) (.seq (.seq (.gate (.cnot 9 15)) (.gate (.cnot 23 22))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 20 5 8)))))
private def aesNctW25_46ToffC1_b13 : QProg := (.seq (.seq (.seq (.gate (.toffoli 21 3 12)) (.gate (.cnot 21 20))) (.seq (.gate (.cnot 3 5)) (.gate (.cnot 8 12)))) (.seq (.seq (.gate (.toffoli 20 5 8)) (.gate (.cnot 8 12))) (.seq (.gate (.cnot 21 20)) (.gate (.cnot 3 5)))))
private def aesNctW25_46ToffC1_b14 : QProg := (.seq (.seq (.seq (.gate (.toffoli 20 2 11)) (.gate (.toffoli 21 7 13))) (.seq (.gate (.cnot 21 20)) (.gate (.cnot 7 2)))) (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 20 2 11))) (.seq (.gate (.cnot 11 13)) (.gate (.cnot 21 20)))))
private def aesNctW25_46ToffC1_b15 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 2)) (.gate (.toffoli 22 1 10))) (.seq (.gate (.toffoli 23 0 14)) (.gate (.cnot 23 22)))) (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 10 14))) (.seq (.gate (.toffoli 22 1 10)) (.gate (.cnot 10 14)))))
private def aesNctW25_46ToffC1_b16 : QProg := (.seq (.seq (.seq (.gate (.cnot 23 22)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 15 9)) (.gate (.cnot 9 15)))) (.seq (.seq (.gate (.cnot 11 9)) (.gate (.cnot 13 15))) (.seq (.gate (.cnot 14 10)) (.gate (.cnot 10 14)))))
private def aesNctW25_46ToffC1_b17 : QProg := (.seq (.seq (.seq (.gate (.cnot 8 10)) (.gate (.cnot 12 14))) (.seq (.gate (.cnot 20 22)) (.gate (.cnot 21 23)))) (.seq (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0)))))
private def aesNctW25_46ToffC1_b18 : QProg := (.seq (.seq (.seq (.gate (.toffoli 22 4 11)) (.gate (.toffoli 23 6 13))) (.seq (.gate (.cnot 23 22)) (.gate (.cnot 6 4)))) (.seq (.seq (.gate (.cnot 11 13)) (.gate (.toffoli 22 4 11))) (.seq (.gate (.toffoli 23 0 12)) (.gate (.cnot 11 13)))))
private def aesNctW25_46ToffC1_b19 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 4)) (.gate (.cnot 23 22))) (.seq (.gate (.cnot 12 8)) (.gate (.cnot 22 23)))) (.seq (.seq (.gate (.cnot 1 0)) (.gate (.toffoli 22 1 8))) (.seq (.gate (.toffoli 23 0 12)) (.gate (.cnot 12 8)))))
private def aesNctW25_46ToffC1_b20 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 0)) (.gate (.cnot 22 23))) (.seq (.gate (.cnot 3 0)) (.gate (.cnot 5 1)))) (.seq (.seq (.gate (.cnot 7 6)) (.gate (.cnot 2 4))) (.seq (.gate (.cnot 17 23)) (.gate (.cnot 16 23)))))
private def aesNctW25_46ToffC1_b21 : QProg := (.seq (.seq (.seq (.gate (.cnot 16 22)) (.gate (.cnot 19 21))) (.seq (.gate (.cnot 18 21)) (.gate (.cnot 18 20)))) (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 24 18))) (.seq (.gate (.toffoli 17 18 23)) (.gate (.cnot 24 18)))))
private def aesNctW25_46ToffC1_b22 : QProg := (.seq (.seq (.seq (.gate (.cnot 19 18)) (.gate (.cnot 24 17))) (.seq (.gate (.cnot 21 18)) (.gate (.toffoli 17 18 22)))) (.seq (.seq (.gate (.cnot 21 18)) (.gate (.cnot 24 17))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 21 24)))))
private def aesNctW25_46ToffC1_b23 : QProg := (.seq (.seq (.seq (.gate (.toffoli 18 24 20)) (.gate (.cnot 21 24))) (.seq (.gate (.cnot 19 18)) (.gate (.cnot 17 16)))) (.seq (.seq (.gate (.cnot 24 16)) (.gate (.toffoli 19 16 21))) (.seq (.gate (.cnot 24 16)) (.gate (.cnot 17 16)))))
private def aesNctW25_46ToffC1_b24 : QProg := (.seq (.seq (.seq (.gate (.toffoli 16 18 24)) (.gate (.cnot 16 18))) (.seq (.gate (.cnot 17 19)) (.gate (.cnot 6 0)))) (.seq (.seq (.gate (.cnot 4 1)) (.gate (.cnot 7 3))) (.seq (.gate (.cnot 2 5)) (.gate (.cnot 0 16)))))
private def aesNctW25_46ToffC1_b25 : QProg := (.seq (.seq (.seq (.gate (.cnot 1 17)) (.gate (.cnot 3 19))) (.seq (.gate (.cnot 3 18)) (.gate (.cnot 3 16)))) (.seq (.seq (.gate (.cnot 5 18)) (.gate (.cnot 5 17))) (.seq (.gate (.cnot 6 0)) (.gate (.cnot 4 1)))))
private def aesNctW25_46ToffC1_b26 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 3)) (.gate (.cnot 2 5))) (.seq (.gate (.cnot 2 4)) (.gate (.cnot 7 6)))) (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 3 0))) (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4)))))
private def aesNctW25_46ToffC1_b27 : QProg := (.seq (.seq (.seq (.gate (.cnot 18 19)) (.gate (.toffoli 4 1 18))) (.seq (.gate (.cnot 18 19)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 19))) (.seq (.gate (.toffoli 4 1 18)) (.gate (.cnot 3 0)))))
private def aesNctW25_46ToffC1_b28 : QProg := (.seq (.seq (.seq (.gate (.cnot 5 1)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 2 4)) (.gate (.cnot 19 17)))) (.seq (.seq (.gate (.cnot 18 16)) (.gate (.cnot 16 17))) (.seq (.gate (.cnot 17 16)) (.gate (.cnot 3 5)))))
private def aesNctW25_46ToffC1_b29 : QProg := (.seq (.seq (.seq (.gate (.cnot 7 2)) (.gate (.cnot 18 19))) (.seq (.gate (.toffoli 2 5 18)) (.gate (.cnot 18 19)))) (.seq (.seq (.gate (.cnot 3 5)) (.gate (.cnot 7 2))) (.seq (.gate (.toffoli 7 3 19)) (.gate (.toffoli 2 5 18)))))
private def aesNctW25_46ToffC1_b30 : QProg := (.seq (.seq (.seq (.gate (.cnot 0 1)) (.gate (.cnot 6 4))) (.seq (.gate (.cnot 16 17)) (.gate (.toffoli 4 1 16)))) (.seq (.seq (.gate (.cnot 16 17)) (.gate (.cnot 0 1))) (.seq (.gate (.cnot 6 4)) (.gate (.toffoli 6 0 17)))))
private def aesNctW25_46ToffC1_b31 : QProg := (.seq (.seq (.seq (.gate (.toffoli 4 1 16)) (.gate (.cnot 6 2))) (.seq (.gate (.cnot 5 7)) (.gate (.cnot 0 1)))) (.seq (.seq (.gate (.cnot 2 0)) (.gate (.cnot 0 5))) (.seq (.gate (.cnot 3 4)) (.gate (.cnot 5 6)))))
private def aesNctW25_46ToffC1_b32 : QProg := (.seq (.seq (.seq (.gate (.cnot 6 1)) (.gate (.cnot 7 6))) (.seq (.gate (.cnot 11 12)) (.gate (.cnot 15 14)))) (.seq (.seq (.gate (.cnot 14 9)) (.gate (.cnot 8 15))) (.seq (.gate (.cnot 15 10)) (.gate (.cnot 13 15)))))
private def aesNctW25_46ToffC1_b33 : QProg := (.seq (.seq (.seq (.gate (.cnot 9 10)) (.gate (.cnot 10 8))) (.seq (.gate (.cnot 8 11)) (.gate (.cnot 11 14)))) (.seq (.seq (.gate (.cnot 12 10)) (.gate (.cnot 15 11))) (.seq (.gate (.cnot 13 8)) (.gate (.x 8)))))
private def aesNctW25_46ToffC1_b34 : QProg := (.seq (.gate (.x 9)) (.seq (.gate (.x 13)) (.gate (.x 14))))

def aesNctW25_46ToffC1 : QCircuit :=
  { width := 25
    prog  := (.seq (.seq (.seq (.seq (.seq aesNctW25_46ToffC1_b0 aesNctW25_46ToffC1_b1) (.seq aesNctW25_46ToffC1_b2 aesNctW25_46ToffC1_b3)) (.seq (.seq aesNctW25_46ToffC1_b4 aesNctW25_46ToffC1_b5) (.seq aesNctW25_46ToffC1_b6 aesNctW25_46ToffC1_b7))) (.seq (.seq (.seq aesNctW25_46ToffC1_b8 aesNctW25_46ToffC1_b9) (.seq aesNctW25_46ToffC1_b10 aesNctW25_46ToffC1_b11)) (.seq (.seq aesNctW25_46ToffC1_b12 aesNctW25_46ToffC1_b13) (.seq aesNctW25_46ToffC1_b14 (.seq aesNctW25_46ToffC1_b15 aesNctW25_46ToffC1_b16))))) (.seq (.seq (.seq (.seq aesNctW25_46ToffC1_b17 aesNctW25_46ToffC1_b18) (.seq aesNctW25_46ToffC1_b19 aesNctW25_46ToffC1_b20)) (.seq (.seq aesNctW25_46ToffC1_b21 aesNctW25_46ToffC1_b22) (.seq aesNctW25_46ToffC1_b23 (.seq aesNctW25_46ToffC1_b24 aesNctW25_46ToffC1_b25)))) (.seq (.seq (.seq aesNctW25_46ToffC1_b26 aesNctW25_46ToffC1_b27) (.seq aesNctW25_46ToffC1_b28 aesNctW25_46ToffC1_b29)) (.seq (.seq aesNctW25_46ToffC1_b30 aesNctW25_46ToffC1_b31) (.seq aesNctW25_46ToffC1_b32 (.seq aesNctW25_46ToffC1_b33 aesNctW25_46ToffC1_b34)))))) }

theorem aesNctW25_46ToffC1_wf : aesNctW25_46ToffC1.wf = true := rfl

theorem aesNctW25_46ToffC1_model : aesNctW25_46ToffC1.isUnitaryNCT = true := rfl

theorem aesNctW25_46ToffC1_correct :
    ∀ x : BitVec 8,
      gidneyValidScalar 25 aesNctW25_46ToffC1.prog.toList (packState8 25 x 0#8) ∧
      evalGatesState 25 aesNctW25_46ToffC1.prog.toList (packState8 25 x 0#8) =
        packState8 25 x (aesSbox x) :=
  verifyAesC1_sound aesNctW25_46ToffC1 rfl

theorem aesNctW25_46ToffC1_metrics :
    aesNctW25_46ToffC1.width = 25 ∧
    aesNctW25_46ToffC1.countX = 4 ∧
    aesNctW25_46ToffC1.countCNOT = 225 ∧
    aesNctW25_46ToffC1.countToffoli = 46 ∧
    aesNctW25_46ToffC1.countAnd = 0 ∧
    aesNctW25_46ToffC1.countAndDg = 0 ∧
    aesNctW25_46ToffC1.toffoliDepth = 25 ∧
    aesNctW25_46ToffC1.fullDepth = 98 ∧
    25 * 25 = 625 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end QuantumAES
