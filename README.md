# Formally Verified Reversible Quantum Circuits for the FIPS-197 AES & Dillon 6-Bit APN S-Boxes in Pure-Kernel Lean 4

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

This repository contains **19 formally verified, zero-garbage reversible quantum circuits** for the **FIPS-197 AES S-box** (17 circuits across both the Gidney `AND`/`AND†` and Unitary NCT models) and the **Dillon (2010) 6-bit APN permutation** (2 circuits, formally proved input-affine equivalent to FIDES CHES 2013), accompanied by:

- **100% Pure-Kernel Lean 4.37.0 Formalization** (`QuantumAES/`, zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `maxHeartbeats`/`maxRecDepth` overrides, zero compiler warnings). All 45 audited theorems depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
- **Triple-Independent Zero-Float Verifiers**: Python 3 stdlib (with SHA-256 manifest + bit-for-bit JSON-to-Lean gate-list sync), strict C99 (`-std=c99 -O2 -Wall -Wextra -Werror`), and pure-stdlib Julia (`--startup-file=no`).
- **Publication-Grade AMS LaTeX Preprint**: [`paper/Quantum_AES_Sbox_Lean4.pdf`](paper/Quantum_AES_Sbox_Lean4.pdf) ([source](paper/Quantum_AES_Sbox_Lean4.tex)) with reproducible quantitative Pareto and qubit-liveness vector plots.

---

## Verified Flagship Results

### 1. Gidney `AND` / `AND†` Model (`4` $T$-Gates per `AND`, `0` $T$-Depth Uncomputation) — FIPS-197 AES S-Box

Every physical width `W_CT` includes every temporary clean `|0⟩` Gidney auxiliary qubit needed to execute all parallel `AND` layers in strict `T-depth = 1`, reusing only wires provably idle and identically `|0⟩` across all valid inputs (and never output wires in `C2`).

| Verified Artifact | Map | `W_and` | **`W_CT`** | **`Anc`** (`W_CT−16`) | `#AND` | `#AND†` | **`T`** | **`TD`** | `#CNOT` | **`TD × W_CT`** | Comparison vs. Prior Art |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Jaques et al. (*EUROCRYPT 2020*) | `C1/C2` | — | 136 | 120 | 34 | 34 | 136 | 6 | — | 816 | EUROCRYPT 2020 baseline |
| Huang & Sun (*ASIACRYPT 2022*) | `C1/C2` | — | 136 | 120 | 34 | 34 | 136 | 4 | — | 544 | ASIACRYPT 2022 baseline |
| Liu et al. (*ASIACRYPT 2023*) | `C1/C2` | — | 99 | 83 | 34 | 34 | 136 | 4 | — | 396 | ASIACRYPT 2023 `TD=4` SOTA |
| `aes_gidney_td3_42and_c1.json` | `C1` | 68 | **89** | **73** | 42 | 34 | 168 | **3** | 747 | **267** | Optimal `TD=3`, `−32.6%` `TD×W_CT` vs. 396 |
| `aes_gidney_td3_42and_c2.json` | `C2` | 76 | **97** | **81** | 42 | 42 | 168 | **3** | 866 | **291** | Optimal `TD=3` (`C2`), fewer qubits than ASIACRYPT '23 at `TD=4` |
| `aes_gidney_td4_b121_42and_c1.json` | `C1` | 64 | **76** | **60** | 42 | 34 | 168 | 4 | 833 | **304** | Minimum `TD=4` width (`−23` ancillas vs. 83) |
| `aes_gidney_td4_b121_42and_c2.json` | `C2` | 72 | **84** | **68** | 42 | 42 | 168 | 4 | 950 | 336 | `TD=4` (`C2`), `−15` ancillas vs. 83 |
| `aes_gidney_td4_33and_c1.json` | `C1` | 65 | **83** | **67** | **33** | 25 | **132** | 4 | 804 | **332** | Strictly dominates ASIACRYPT '23 on every metric (`−16` anc, `−4` `T`) |
| `aes_gidney_td4_33and_c2.json` | `C2` | 73 | **91** | **75** | **33** | 33 | **132** | 4 | 962 | **364** | Strictly dominates ASIACRYPT '23 for `C2` (`−8` anc, `−4` `T`) |
| `aes_gidney_td5_32and_c1.json` | `C1` | 52 | 64 | 48 | **32** | 24 | **128** | 5 | 845 | 320 | Minimum `T=128` (`32` ANDs) at `TD=5` |
| `aes_gidney_td6_33and_c1.json` | `C1` | 41 | **47** | **31** | 33 | 33 | 132 | 6 | 1078 | **282** | Ultra-compact `31` ancillas (`T=132`) |
| `aes_gidney_td6_33and_c2.json` | `C2` | 41 | **47** | **31** | 33 | 33 | 132 | 6 | 1078 | **282** | Ultra-compact `31` ancillas (`C2`, `T=132`) |
| `aes_gidney_td7_32and_c1.json` | `C1` | 40 | **44** | **28** | **32** | 32 | **128** | 7 | 1136 | 308 | Minimum `T=128` in `28` ancillas |

*Note on Clifford overhead:* Serial one-by-one `AND†` uncomputation minimizes `(TD, W_CT, T)` at the cost of higher Clifford `#CNOT` (`747–1136`).

### 2. Unitary NCT Model (`{X, CNOT, Toffoli}`, Zero Measurements) — FIPS-197 AES S-Box

| Verified Artifact | Map | `W` | `#Toffoli` | `TD` | `#CNOT` | `#X` | `FD` | `TD × W` | Comparison vs. Prior Art |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Chen et al. (`arXiv:2503.06097`, 2025) | `C2` | 20 | 52 | 32 | 226 | 4 | — | 640 | 2025 SOTA at `W=20` |
| Chen et al. (`arXiv:2503.06097`, 2025) | `C2` | 21 | 50 | 30 | 226 | 4 | — | 630 | 2025 SOTA at `W=21` |
| `aes_nct_w20_c1.json` | `C1` | **20** | **51** | **30** | **201** | 4 | 100 | **600** | `−1` Toff, `−2` TD, `−25` CNOT, `−40` `TD×W` |
| `aes_nct_w20_c2.json` | `C2` | **20** | 52 | **31** | **220** | 4 | 103 | **620** | `−1` TD, `−6` CNOT, `−20` `TD×W` (`C2` verified over all 65,536 `(x,b)`) |
| `aes_nct_w21_c1.json` | `C1` | **21** | 50 | **29** | **201** | 4 | 99 | **609** | `−1` TD, `−25` CNOT, `−21` `TD×W` |
| `aes_nct_w25_46toff_c1.json` | `C1` | 25 | **46** | 25 | 225 | 4 | 98 | 625 | Formally verified 46-Toffoli witness *(prior art also reached 46 Toff at `W=24`)* |
| `aes_nct_w26_48toff_c1.json` | `C1` | 26 | 48 | **21** | 213 | 4 | 87 | **546** | Low-width `TD×W = 546` |
| `aes_nct_w30_48toff_par_c1.json` | `C1` | 30 | 48 | **18** | 229 | 4 | 86 | **540** | `TD=18`, `48` Toffolis, `TD×W = 540` |
| `aes_nct_td6_42and_c1.json` | `C1` | 76 | 76 | **6** | 671 | 4 | 182 | **456** | Pure unitary NCT `TD=6`, `TD×W = 456` |

### 3. Dillon (2010) 6-Bit APN Permutation (`0 ↦ 0`; Affine Equivalent to FIDES CHES 2013)

| Verified Artifact | Map | `W_and` | **`W_CT`** | **`Anc`** | `#AND` | `#AND†` | **`T`** | **`TD`** | `#CNOT` | **`TD × W_CT`** |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `dillon_2010_gidney_td3_11and_c1.json` | `C1` | 27 | **27** | **15** | **11** | 11 | **44** | **3** | 254 | **81** |
| `dillon_2010_gidney_td3_11and_c2.json` | `C2` | 27 | **32** | **20** | **11** | 11 | **44** | **3** | 254 | **96** |

In Lean 4 (`QuantumAES.dillon2010_eq_fides2013_affine`), we formally certify `S_Dillon2010(x) = S_FIDES2013(1 ⊕ M x)` where `M` has columns `(1, 3, 5, 8, 21, 48)`, so conjugating the 6 input wires by the reversible linear circuit for `A⁻¹` yields exact FIDES (CHES 2013) quantum circuits with the exact same `W_CT`, `T = 44`, and `T-depth = 3`.

---

## Reproducing All 4 Independent Verification Chains

```bash
# 1. Pure-kernel Lean 4.37.0 proof library & strict #print axioms audit
lake build
lake env lean QuantumAES/Audit.lean

# 2. Verifier 1: Python 3 stdlib (SHA-256 + exhaustive simulation + JSON<->Lean bit-for-bit sync)
python3 python/verify_quantum_aes.py

# 3. Verifier 2: Strict C99 (zero floats, zero warnings)
gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_quantum_aes c99/verify_quantum_aes.c
./c99/verify_quantum_aes

# 4. Verifier 3: Pure-stdlib Julia (zero external packages, zero floats)
julia --startup-file=no julia/verify_quantum_aes.jl
```

## Repository Layout

- `data/` — All 19 sanitized quantum circuit JSON artifacts + `SHA256SUMS.txt`
- `QuantumAES/` — Pure-kernel Lean 4.37.0 library (`Standards.lean`, `QCircuit.lean`, `Records/*.lean`, `Main.lean`, `Audit.lean`)
- `python/` — Independent zero-float Python 3 verifier & JSON-to-Lean bit-for-bit sync checker
- `c99/` — Independent zero-float strict C99 verifier
- `julia/` — Independent zero-float pure-stdlib Julia verifier
- `paper/` — AMS LaTeX paper (`Quantum_AES_Sbox_Lean4.tex`, compiled `.pdf`, and `generate_figures.py` + 3 vector PDF plots)
- `.github/workflows/ci.yml` — 5-job GitHub Actions CI (`python`, `c99`, `julia`, `lean`, `paper`)

## License

MIT License — see [`LICENSE`](LICENSE).
