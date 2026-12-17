# Formally Verified Reversible Quantum Circuits for the FIPS-197 AES & Dillon 6-Bit APN S-Boxes in Pure-Kernel Lean 4

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))  
**Version:** `1.2.0`

This repository contains **19 formally verified, zero-garbage reversible quantum circuits** for the **FIPS-197 AES S-box** (17 circuits across both the Gidney `AND`/`AND†` and Unitary NCT models) and the **Dillon (2010) 6-bit APN permutation** (2 circuits, formally proved input-affine equivalent to FIDES CHES 2013), accompanied by:

- **100% Pure-Kernel Lean 4.37.0 Formalization** (`QuantumAES/`, zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `maxHeartbeats`/`maxRecDepth` overrides, zero compiler warnings). All **83 audited theorems** in [`QuantumAES/Audit.lean`](QuantumAES/Audit.lean) depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`, including:
  - **Full Complex-Amplitude, Relative-Phase & Measurement-Based Quantum Semantics** ([`QuantumAES/QuantumSemantics.lean`](QuantumAES/QuantumSemantics.lean)): exact dyadic cyclotomic ring $\mathbb{Z}[\omega][1/2] = \mathbb{Z}[1/\sqrt{2}, i]$, exact unitarity of Clifford+$T$ primitives, exact 7-$T$ Clifford+$T$ Toffoli (`toffoli_cliffordT_exact`), exact 4-$T$ Gidney Fig. 4 `AND` (`gidney_and_cliffordT_exact`), exact 4-qubit $T$-depth-1 parallel Gidney `AND` (`gidney_and_td1_cliffordT_exact`), exact Born-rule $P(m) = 1/2$ measurement invariance (`gidney_and_dg_born_prob_half`) and phase-free post-measurement uncomputation (`gidney_and_dg_post_state_exact`) for Gidney `AND†`, and circuit-level lifting (`evalGatesQuantum_exact`) instantiated for **all 19 circuits** (`*_quantum_superposition_exact`).
  - **Width-Unbounded Formalized Algebraic Degree & Model-Specific Depth Lower Bounds** ([`QuantumAES/LowerBounds.lean`](QuantumAES/LowerBounds.lean)): exact Boolean Möbius transform & inversion (`mobius_inversion`), product degree bound $\deg(f \cdot g) \le \deg(f) + \deg(g)$ (`hasDegAtMost_and`), pure-kernel proofs that every AES S-box coordinate has degree **7** (`aes_alg_degree_eq_7`) and Dillon (2010) has degree **4** (`dillon2010_alg_degree_eq_4`), proving **for arbitrary unbounded width `W : Nat` (zero upper width cap!)** that every well-formed `{X, CNOT, Toffoli, AND, AND†}` gate list satisfies `3 ≤ listToffoliDepth W gs` for AES (`aes_listToffoliDepth_ge_3`, all `W ≥ 16`) and `2 ≤ listToffoliDepth W gs` for Dillon (`dillon2010_listToffoliDepth_ge_2`, all `W ≥ 12`), together with fast `BTree`-specialized corollaries on `QCircuit.toffoliDepth` for `W ≤ 128` (`aes_toffoliDepth_ge_3`, `dillon2010_toffoliDepth_ge_2`).
- **4-Way Genuinely Decoupled Multi-Format Verification & 100% Executable OpenQASM 2.0** (breaking single-format JSON dependence; zero stubbed gates; every external verifier derives both FIPS-197 AES over $\mathbb{F}_{2^8}$ and Dillon 2010 via the $\mathbb{F}_{2^3}$ Open Butterfly algebraically from scratch):
  1. **Lean 4.37.0 pure kernel** (`QuantumAES/Records/*.lean` directly).
  2. **Pure-stdlib Julia** (`julia/verify_quantum_aes.jl` parses `QuantumAES/Records/*.lean` directly — zero JSON reads).
  3. **Strict C99** (`c99/verify_quantum_aes.c`, `-std=c99 -O2 -Wall -Wextra -Werror`, parses 100% executable standard OpenQASM 2.0 `qasm/*.qasm` directly — zero JSON reads, zero floats, rejects any `gidney_and_dg` stub, requires `creg m[1];`, and dynamically executes the parsed 13-gate 4-$T$ `gate gidney_and` Clifford+$T$ body (12/12) and all 354 inline 4-statement `h / measure / if (m == 1) x / if (m == 1) cz` uncomputation blocks inside C99's exact $\mathbb{Z}[\omega][1/2]$ 3-qubit state-vector interpreter).
  4. **Pure Python 3 stdlib** (`python/verify_quantum_aes.py` verifies `data/*.json`, both SHA-256 manifests `data/SHA256SUMS.txt` & `qasm/SHA256SUMS.txt`, **3-way bit-for-bit cross-format equivalence** `data/*.json ≡ QuantumAES/Records/*.lean ≡ qasm/*.qasm`, dynamic $\mathbb{Z}[\omega][1/2]$ execution of all parsed OpenQASM `gate gidney_and` bodies (12/12) and measurement-uncompute blocks (354/354), plus independent exact $\mathbb{Z}[\omega][1/2]$ and IEEE-754 complex 4-qubit gadget unit tests).
- **Publication-Grade AMS LaTeX Preprint**: [`paper/Quantum_AES_Sbox_Lean4.pdf`](paper/Quantum_AES_Sbox_Lean4.pdf) ([source](paper/Quantum_AES_Sbox_Lean4.tex)) with reproducible quantitative Pareto and qubit-liveness vector plots.

---

## Scope of Formal Certification vs. Global Optimality

We strictly distinguish three levels of mathematical claims:

1. **Machine-Checked Constructive Upper Bounds:** All 19 circuits are explicit, self-contained witnesses formally verified in Lean 4.37.0 under exact complex-amplitude Clifford+$T$ + measurement + classical-feedforward semantics over $\mathbb{Z}[\omega][1/2]$ (zero relative phase error, clean `|0⟩` ancillas, exact Born probability $P(m)=1/2$ at every `AND†` measurement, and exact physical resource metrics).
2. **Machine-Checked Model-Specific Lower Bounds:** Within the formalized `{X, CNOT, Toffoli, AND, AND†}` multiplicative-depth model, `LowerBounds.lean` proves **width-unbounded** lower bounds for arbitrary `W : Nat` (`3 ≤ listToffoliDepth W gs` for all `W ≥ 16` for AES, `2 ≤ listToffoliDepth W gs` for all `W ≥ 12` for Dillon, plus `BTree`-specialized `c.toffoliDepth` corollaries for `W ≤ 128`), certifying that our `TD = 3` AES circuits (`aesGidneyTD3C1`, `aesGidneyTD3C2`) achieve the exact minimum possible multiplicative/`AND`-depth *in this model* regardless of ancilla count. **Global optimality over arbitrary unconstrained Clifford+$T$ decompositions** (e.g., non-`AND`-gadget phase-polynomial circuits, arbitrary magic-state syntheses, or alternative gate bases) is **not** proved and remains an open problem.
3. **Comparison with Audited 2020–2026 Literature:** Quantitative comparisons below reflect the **best published constructions to date among audited 2020–2026 references** within the exact same gate model and mapping (`C1`/`C2`), including Jaques et al. (*EUROCRYPT 2020*), Huang & Sun (*ASIACRYPT 2022*), Liu et al. (*ASIACRYPT 2023*), Huang, Zhang & Lin (*EUROCRYPT 2025*, *"Constructing Quantum Implementations with the Minimal T-Depth or Minimal Width and Their Applications"*), and Chen, Cai, Gao & Lin (`ePrint 2025/454` / `arXiv:2503.06097`, 2025). The quantum circuit literature and NIST 2026 benchmarks (including recent 28-AND / 107-gate classical AES benchmarks) continue to evolve.

---

## Verified Flagship Results

### 1. Gidney `AND` / `AND†` Model (`4` $T$-Gates per `AND`, `0` $T$-Depth Uncomputation) — FIPS-197 AES S-Box

Every physical width `W_CT` includes every temporary clean `|0⟩` Gidney auxiliary qubit needed to execute all parallel `AND` layers in strict `T-depth = 1` (formally certified by `gidney_and_td1_cliffordT_exact`), reusing only wires provably idle and identically `|0⟩` across all valid inputs (and never output wires in `C2`).

| Verified Artifact | Map | `W_and` | **`W_CT`** | **`Anc`** (`W_CT−16`) | `#AND` | `#AND†` | **`T`** | **`TD`** | `#CNOT` | **`TD × W_CT`** | Comparison vs. Audited 2020–2026 Prior Art |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Jaques et al. (*EUROCRYPT 2020*) | `C1/C2` | — | 136 | 120 | 34 | 34 | 136 | 6 | — | 816 | EUROCRYPT 2020 baseline |
| Huang & Sun (*ASIACRYPT 2022*) | `C1/C2` | — | 136 | 120 | 34 | 34 | 136 | 4 | — | 544 | ASIACRYPT 2022 baseline |
| Liu et al. (*ASIACRYPT 2023*) | `C1/C2` | — | 99 | 83 | 34 | 34 | 136 | 4 | — | 396 | Audited ASIACRYPT 2023 `TD=4` benchmark |
| `aes_gidney_td3_42and_c1` | `C1` | 68 | **89** | **73** | 42 | 34 | 168 | **3** | 747 | **267** | Matches model lower bound `TD=3`; `−32.6%` `TD×W_CT` vs. 396 |
| `aes_gidney_td3_42and_c2` | `C2` | 76 | **97** | **81** | 42 | 42 | 168 | **3** | 866 | **291** | Matches model lower bound `TD=3` (`C2`); fewer qubits than ASIACRYPT '23 at `TD=4` |
| `aes_gidney_td4_b121_42and_c1` | `C1` | 64 | **76** | **60** | 42 | 34 | 168 | 4 | 833 | **304** | Lowest audited `TD=4` width (`−23` ancillas vs. 83) |
| `aes_gidney_td4_b121_42and_c2` | `C2` | 72 | **84** | **68** | 42 | 42 | 168 | 4 | 950 | 336 | `TD=4` (`C2`), `−15` ancillas vs. 83 |
| `aes_gidney_td4_33and_c1` | `C1` | 65 | **83** | **67** | **33** | 25 | **132** | 4 | 804 | **332** | Strictly dominates ASIACRYPT '23 on every metric (`−16` anc, `−4` `T`) |
| `aes_gidney_td4_33and_c2` | `C2` | 73 | **91** | **75** | **33** | 33 | **132** | 4 | 962 | **364** | Strictly dominates ASIACRYPT '23 for `C2` (`−8` anc, `−4` `T`) |
| `aes_gidney_td5_32and_c1` | `C1` | 52 | 64 | 48 | **32** | 24 | **128** | 5 | 845 | 320 | Low `T=128` (`32` ANDs) at `TD=5` |
| `aes_gidney_td6_33and_c1` | `C1` | 41 | **47** | **31** | 33 | 33 | 132 | 6 | 1078 | **282** | Compact `31` ancillas (`T=132`) |
| `aes_gidney_td6_33and_c2` | `C2` | 41 | **47** | **31** | 33 | 33 | 132 | 6 | 1078 | **282** | Compact `31` ancillas (`C2`, `T=132`) |
| `aes_gidney_td7_32and_c1` | `C1` | 40 | **44** | **28** | **32** | 32 | **128** | 7 | 1136 | 308 | Low `T=128` in `28` ancillas |

*Note on Clifford overhead:* Serial one-by-one `AND†` uncomputation minimizes `(TD, W_CT, T)` at the cost of higher Clifford `#CNOT` (`747–1136`).

### 2. Unitary NCT Model (`{X, CNOT, Toffoli}`, Zero Measurements) — FIPS-197 AES S-Box

| Verified Artifact | Map | `W` | `#Toffoli` | `TD` | `#CNOT` | `#X` | `FD` | `TD × W` | Comparison vs. Audited 2020–2026 Prior Art |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Chen et al. (`ePrint 2025/454`, `arXiv:2503.06097`) | `C2` | 20 | 52 | 32 | 226 | 4 | — | 640 | Audited 2025 benchmark at `W=20` |
| Chen et al. (`ePrint 2025/454`, `arXiv:2503.06097`) | `C2` | 21 | 50 | 30 | 226 | 4 | — | 630 | Audited 2025 benchmark at `W=21` |
| `aes_nct_w20_c1` | `C1` | **20** | **51** | **30** | **201** | 4 | 100 | **600** | `−1` Toff, `−2` TD, `−25` CNOT, `−40` `TD×W` |
| `aes_nct_w20_c2` | `C2` | **20** | 52 | **31** | **220** | 4 | 103 | **620** | `−1` TD, `−6` CNOT, `−20` `TD×W` (`C2` verified over all 65,536 `(x,b)`) |
| `aes_nct_w21_c1` | `C1` | **21** | 50 | **29** | **201** | 4 | 99 | **609** | `−1` TD, `−25` CNOT, `−21` `TD×W` |
| `aes_nct_w25_46toff_c1` | `C1` | 25 | **46** | 25 | 225 | 4 | 98 | 625 | Formally verified 46-Toffoli witness *(prior art also reached 46 Toff at `W=24`)* |
| `aes_nct_w26_48toff_c1` | `C1` | 26 | 48 | **21** | 213 | 4 | 87 | **546** | Low-width `TD×W = 546` |
| `aes_nct_w30_48toff_par_c1` | `C1` | 30 | 48 | **18** | 229 | 4 | 86 | **540** | `TD=18`, `48` Toffolis, `TD×W = 540` |
| `aes_nct_td6_42and_c1` | `C1` | 76 | 76 | **6** | 671 | 4 | 182 | **456** | Pure unitary NCT `TD=6`, `TD×W = 456` |

### 3. Dillon (2010) 6-Bit APN Permutation (`0 ↦ 0`; Affine Equivalent to FIDES CHES 2013)

| Verified Artifact | Map | `W_and` | **`W_CT`** | **`Anc`** | `#AND` | `#AND†` | **`T`** | **`TD`** | `#CNOT` | **`TD × W_CT`** |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `dillon_2010_gidney_td3_11and_c1` | `C1` | 27 | **27** | **15** | **11** | 11 | **44** | **3** | 254 | **81** |
| `dillon_2010_gidney_td3_11and_c2` | `C2` | 27 | **32** | **20** | **11** | 11 | **44** | **3** | 254 | **96** |

In Lean 4 (`QuantumAES.dillon2010_eq_fides2013_affine`), we formally certify `S_Dillon2010(x) = S_FIDES2013(1 ⊕ M x)` where `M` has columns `(1, 3, 5, 8, 21, 48)`, so conjugating the 6 input wires by the reversible linear circuit for `A⁻¹` yields exact FIDES (CHES 2013) quantum circuits with the exact same `W_CT`, `T = 44`, and `T-depth = 3`.

---

## Reproducing All 4 Decoupled Multi-Format Verification Chains

```bash
# 1. Pure-kernel Lean 4.37.0 proof library & strict 83-theorem #print axioms audit (← QuantumAES/Records/*.lean)
lake build
lake env lean QuantumAES/Audit.lean

# 2. Verifier 1: Python 3 stdlib (← data/*.json + SHA-256 + 3-way .json/.lean/.qasm sync + dynamic QASM Z[omega][1/2] execution)
python3 python/verify_quantum_aes.py

# 3. Verifier 2: Strict C99 (← executable qasm/*.qasm directly, zero JSON, zero floats, dynamic Z[omega][1/2] QASM interpreter)
gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_quantum_aes c99/verify_quantum_aes.c
./c99/verify_quantum_aes

# 4. Verifier 3: Pure-stdlib Julia (← QuantumAES/Records/*.lean directly, zero JSON, from-scratch algebraic standards)
julia --startup-file=no julia/verify_quantum_aes.jl
```

## Repository Layout

- `QuantumAES/` — Pure-kernel Lean 4.37.0 library (`Standards.lean`, `QCircuit.lean`, `QuantumSemantics.lean`, `LowerBounds.lean`, `Records/*.lean`, `Main.lean`, `Audit.lean`)
- `data/` — All 19 sanitized quantum circuit JSON artifacts + `SHA256SUMS.txt`
- `qasm/` — All 19 100% executable standard OpenQASM 2.0 circuit exports (`gate gidney_and` 4-$T$ Clifford+$T$ expansion + `creg m[1];` + inline `h / measure / if (m == 1) x / if (m == 1) cz` uncomputation; zero stubs) + `SHA256SUMS.txt`
- `python/` — Independent Python 3 stdlib verifier (`← data/*.json`, 3-way cross-format sync, dynamic $\mathbb{Z}[\omega][1/2]$ execution of parsed QASM gate bodies & measurement blocks, complex gadget tests)
- `c99/` — Independent strict C99 verifier (`← qasm/*.qasm` directly, zero JSON, zero floats, dynamic $\mathbb{Z}[\omega][1/2]$ execution of parsed QASM gate bodies & measurement blocks)
- `julia/` — Independent pure-stdlib Julia verifier (`← QuantumAES/Records/*.lean` directly, zero JSON, zero floats)
- `paper/` — AMS LaTeX paper (`Quantum_AES_Sbox_Lean4.tex`, compiled `.pdf`, and `generate_figures.py` + 3 vector PDF plots)
- `.github/workflows/ci.yml` — 5-job GitHub Actions CI (`python`, `c99`, `julia`, `lean`, `paper`)

## License

MIT License — see [`LICENSE`](LICENSE).
