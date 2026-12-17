import QuantumAES.Main

/-! # Strict Pure-Kernel Axiom Audit (`#print axioms` on all 83 master, semantic, lower-bound & record theorems) -/

-- Algebraic standards & computational-basis master theorems (7)
#print axioms QuantumAES.aesMul_inv
#print axioms QuantumAES.aesSbox_eq_fips197Table
#print axioms QuantumAES.dillon2010_eq_fides2013_affine
#print axioms QuantumAES.dillon2010_apn
#print axioms QuantumAES.aes_gidney_frontier_certified
#print axioms QuantumAES.aes_nct_frontier_certified
#print axioms QuantumAES.dillon2010_quantum_certified

-- Full complex-amplitude, relative-phase & measurement-based quantum semantics theorems (10)
#print axioms QuantumAES.toffoli_cliffordT_exact
#print axioms QuantumAES.gidney_and_cliffordT_exact
#print axioms QuantumAES.gidney_and_td1_cliffordT_exact
#print axioms QuantumAES.gidney_and_dg_born_prob_half
#print axioms QuantumAES.gidney_and_dg_post_state_exact
#print axioms QuantumAES.evalGatesQuantum_exact
#print axioms QuantumAES.liftAesC1_quantum
#print axioms QuantumAES.liftAesC2_quantum
#print axioms QuantumAES.liftDillonC1_quantum
#print axioms QuantumAES.liftDillonC2_quantum

-- Formal algebraic degree & multiplicative/AND-depth lower bound theorems (9: unbounded-width + BTree-specialized)
#print axioms QuantumAES.mobius_inversion
#print axioms QuantumAES.hasDegAtMost_and
#print axioms QuantumAES.aes_alg_degree_eq_7
#print axioms QuantumAES.dillon2010_alg_degree_eq_4
#print axioms QuantumAES.aes_listToffoliDepth_ge_3
#print axioms QuantumAES.dillon2010_listToffoliDepth_ge_2
#print axioms QuantumAES.aes_toffoliDepth_ge_3
#print axioms QuantumAES.dillon2010_toffoliDepth_ge_2
#print axioms QuantumAES.aes_gidney_td3_matches_model_lower_bound

-- All 19 circuits: computational-basis correctness, resource metrics & full complex-superposition theorems (57)
#print axioms QuantumAES.aesGidneyTD3C1_correct
#print axioms QuantumAES.aesGidneyTD3C1_metrics
#print axioms QuantumAES.aesGidneyTD3C1_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD3C2_correct
#print axioms QuantumAES.aesGidneyTD3C2_metrics
#print axioms QuantumAES.aesGidneyTD3C2_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD4W76C1_correct
#print axioms QuantumAES.aesGidneyTD4W76C1_metrics
#print axioms QuantumAES.aesGidneyTD4W76C1_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD4W84C2_correct
#print axioms QuantumAES.aesGidneyTD4W84C2_metrics
#print axioms QuantumAES.aesGidneyTD4W84C2_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD4_33AndC1_correct
#print axioms QuantumAES.aesGidneyTD4_33AndC1_metrics
#print axioms QuantumAES.aesGidneyTD4_33AndC1_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD4_33AndC2_correct
#print axioms QuantumAES.aesGidneyTD4_33AndC2_metrics
#print axioms QuantumAES.aesGidneyTD4_33AndC2_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD6C1_correct
#print axioms QuantumAES.aesGidneyTD6C1_metrics
#print axioms QuantumAES.aesGidneyTD6C1_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD6C2_correct
#print axioms QuantumAES.aesGidneyTD6C2_metrics
#print axioms QuantumAES.aesGidneyTD6C2_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD5_32AndC1_correct
#print axioms QuantumAES.aesGidneyTD5_32AndC1_metrics
#print axioms QuantumAES.aesGidneyTD5_32AndC1_quantum_superposition_exact
#print axioms QuantumAES.aesGidneyTD7_32AndC1_correct
#print axioms QuantumAES.aesGidneyTD7_32AndC1_metrics
#print axioms QuantumAES.aesGidneyTD7_32AndC1_quantum_superposition_exact
#print axioms QuantumAES.aesNctW20C1_correct
#print axioms QuantumAES.aesNctW20C1_metrics
#print axioms QuantumAES.aesNctW20C1_quantum_superposition_exact
#print axioms QuantumAES.aesNctW20C2_correct
#print axioms QuantumAES.aesNctW20C2_metrics
#print axioms QuantumAES.aesNctW20C2_quantum_superposition_exact
#print axioms QuantumAES.aesNctW21C1_correct
#print axioms QuantumAES.aesNctW21C1_metrics
#print axioms QuantumAES.aesNctW21C1_quantum_superposition_exact
#print axioms QuantumAES.aesNctW25_46ToffC1_correct
#print axioms QuantumAES.aesNctW25_46ToffC1_metrics
#print axioms QuantumAES.aesNctW25_46ToffC1_quantum_superposition_exact
#print axioms QuantumAES.aesNctW26_48ToffC1_correct
#print axioms QuantumAES.aesNctW26_48ToffC1_metrics
#print axioms QuantumAES.aesNctW26_48ToffC1_quantum_superposition_exact
#print axioms QuantumAES.aesNctW30_TD18C1_correct
#print axioms QuantumAES.aesNctW30_TD18C1_metrics
#print axioms QuantumAES.aesNctW30_TD18C1_quantum_superposition_exact
#print axioms QuantumAES.aesNctTD6C1_correct
#print axioms QuantumAES.aesNctTD6C1_metrics
#print axioms QuantumAES.aesNctTD6C1_quantum_superposition_exact
#print axioms QuantumAES.dillon2010GidneyTD3C1_correct
#print axioms QuantumAES.dillon2010GidneyTD3C1_metrics
#print axioms QuantumAES.dillon2010GidneyTD3C1_quantum_superposition_exact
#print axioms QuantumAES.dillon2010GidneyTD3C2_correct
#print axioms QuantumAES.dillon2010GidneyTD3C2_metrics
#print axioms QuantumAES.dillon2010GidneyTD3C2_quantum_superposition_exact
