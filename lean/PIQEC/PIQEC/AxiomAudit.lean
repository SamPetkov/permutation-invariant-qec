import PIQEC

/-!
# Complete Public Axiom Audit (343 declarations: 120 theorems, 223 lemmas)

Audits every public 	heorem and non-private lemma across all library modules in PIQEC.
-/

-- === PIQEC.lean (2) ===
#print axioms PIQEC.d6_sdp3_infeasible_le_26
#print axioms PIQEC.d8_sdp3_infeasible_le_42

-- === PIQEC/Basic.lean (12) ===
#print axioms PIQEC.metricWeight_pos
#print axioms PIQEC.diagDInv_mul_diagD
#print axioms PIQEC.diagD_mul_diagDInv
#print axioms PIQEC.matQtoC_mul
#print axioms PIQEC.matQtoC_sub
#print axioms PIQEC.matQtoC_one
#print axioms PIQEC.JpOrth_mul_diagD
#print axioms PIQEC.JmOrth_mul_diagD
#print axioms PIQEC.JpOrth_pow_mul_diagD
#print axioms PIQEC.iterComm_mul_diagD
#print axioms PIQEC.sphTensorOrth_mul_diagD
#print axioms PIQEC.innerC_diagD_sphTensor

-- === PIQEC/DualLP.lean (51) ===
#print axioms PIQEC.DualLP.lpCert_1_valid
#print axioms PIQEC.DualLP.lpCert_2_valid
#print axioms PIQEC.DualLP.lpCert_3_valid
#print axioms PIQEC.DualLP.lpCert_4_valid
#print axioms PIQEC.DualLP.lpCert_5_valid
#print axioms PIQEC.DualLP.lpCert_6_valid
#print axioms PIQEC.DualLP.lpCert_7_valid
#print axioms PIQEC.DualLP.lpCert_8_valid
#print axioms PIQEC.DualLP.lpCert_9_valid
#print axioms PIQEC.DualLP.lpCert_10_valid
#print axioms PIQEC.DualLP.lpCert_11_valid
#print axioms PIQEC.DualLP.lpCert_12_valid
#print axioms PIQEC.DualLP.lpCert_13_valid
#print axioms PIQEC.DualLP.lpCert_14_valid
#print axioms PIQEC.DualLP.lpCert_15_valid
#print axioms PIQEC.DualLP.lpCert_16_valid
#print axioms PIQEC.DualLP.lpCert_17_valid
#print axioms PIQEC.DualLP.lpCert_18_valid
#print axioms PIQEC.DualLP.lpCert_19_valid
#print axioms PIQEC.DualLP.lpCert_20_valid
#print axioms PIQEC.DualLP.lpCert_21_valid
#print axioms PIQEC.DualLP.lpCert_22_valid
#print axioms PIQEC.DualLP.lpCert_23_valid
#print axioms PIQEC.DualLP.lpCert_24_valid
#print axioms PIQEC.DualLP.lpCert_25_valid
#print axioms PIQEC.DualLP.lp_infeasible_d6_n1
#print axioms PIQEC.DualLP.lp_infeasible_d6_n2
#print axioms PIQEC.DualLP.lp_infeasible_d6_n3
#print axioms PIQEC.DualLP.lp_infeasible_d6_n4
#print axioms PIQEC.DualLP.lp_infeasible_d6_n5
#print axioms PIQEC.DualLP.lp_infeasible_d6_n6
#print axioms PIQEC.DualLP.lp_infeasible_d6_n7
#print axioms PIQEC.DualLP.lp_infeasible_d6_n8
#print axioms PIQEC.DualLP.lp_infeasible_d6_n9
#print axioms PIQEC.DualLP.lp_infeasible_d6_n10
#print axioms PIQEC.DualLP.lp_infeasible_d6_n11
#print axioms PIQEC.DualLP.lp_infeasible_d6_n12
#print axioms PIQEC.DualLP.lp_infeasible_d6_n13
#print axioms PIQEC.DualLP.lp_infeasible_d6_n14
#print axioms PIQEC.DualLP.lp_infeasible_d6_n15
#print axioms PIQEC.DualLP.lp_infeasible_d6_n16
#print axioms PIQEC.DualLP.lp_infeasible_d6_n17
#print axioms PIQEC.DualLP.lp_infeasible_d6_n18
#print axioms PIQEC.DualLP.lp_infeasible_d6_n19
#print axioms PIQEC.DualLP.lp_infeasible_d6_n20
#print axioms PIQEC.DualLP.lp_infeasible_d6_n21
#print axioms PIQEC.DualLP.lp_infeasible_d6_n22
#print axioms PIQEC.DualLP.lp_infeasible_d6_n23
#print axioms PIQEC.DualLP.lp_infeasible_d6_n24
#print axioms PIQEC.DualLP.lp_infeasible_d6_n25
#print axioms PIQEC.DualLP.lp_infeasible_d6_le_25

-- === PIQEC/DualLP8.lean (1) ===
#print axioms PIQEC.DualLP8.lp_infeasible_d8_le_42

-- === PIQEC/DualLP8A.lean (40) ===
#print axioms PIQEC.DualLP8A.lpCert8_1_valid
#print axioms PIQEC.DualLP8A.lpCert8_2_valid
#print axioms PIQEC.DualLP8A.lpCert8_3_valid
#print axioms PIQEC.DualLP8A.lpCert8_4_valid
#print axioms PIQEC.DualLP8A.lpCert8_5_valid
#print axioms PIQEC.DualLP8A.lpCert8_6_valid
#print axioms PIQEC.DualLP8A.lpCert8_7_valid
#print axioms PIQEC.DualLP8A.lpCert8_8_valid
#print axioms PIQEC.DualLP8A.lpCert8_9_valid
#print axioms PIQEC.DualLP8A.lpCert8_10_valid
#print axioms PIQEC.DualLP8A.lpCert8_11_valid
#print axioms PIQEC.DualLP8A.lpCert8_12_valid
#print axioms PIQEC.DualLP8A.lpCert8_13_valid
#print axioms PIQEC.DualLP8A.lpCert8_14_valid
#print axioms PIQEC.DualLP8A.lpCert8_15_valid
#print axioms PIQEC.DualLP8A.lpCert8_16_valid
#print axioms PIQEC.DualLP8A.lpCert8_17_valid
#print axioms PIQEC.DualLP8A.lpCert8_18_valid
#print axioms PIQEC.DualLP8A.lpCert8_19_valid
#print axioms PIQEC.DualLP8A.lpCert8_20_valid
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n1
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n2
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n3
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n4
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n5
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n6
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n7
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n8
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n9
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n10
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n11
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n12
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n13
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n14
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n15
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n16
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n17
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n18
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n19
#print axioms PIQEC.DualLP8A.lp_infeasible_d8_n20

-- === PIQEC/DualLP8B.lean (16) ===
#print axioms PIQEC.DualLP8B.lpCert8_21_valid
#print axioms PIQEC.DualLP8B.lpCert8_22_valid
#print axioms PIQEC.DualLP8B.lpCert8_23_valid
#print axioms PIQEC.DualLP8B.lpCert8_24_valid
#print axioms PIQEC.DualLP8B.lpCert8_25_valid
#print axioms PIQEC.DualLP8B.lpCert8_26_valid
#print axioms PIQEC.DualLP8B.lpCert8_27_valid
#print axioms PIQEC.DualLP8B.lpCert8_28_valid
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n21
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n22
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n23
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n24
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n25
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n26
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n27
#print axioms PIQEC.DualLP8B.lp_infeasible_d8_n28

-- === PIQEC/DualLP8C.lean (10) ===
#print axioms PIQEC.DualLP8C.lpCert8_29_valid
#print axioms PIQEC.DualLP8C.lpCert8_30_valid
#print axioms PIQEC.DualLP8C.lpCert8_31_valid
#print axioms PIQEC.DualLP8C.lpCert8_32_valid
#print axioms PIQEC.DualLP8C.lpCert8_33_valid
#print axioms PIQEC.DualLP8C.lp_infeasible_d8_n29
#print axioms PIQEC.DualLP8C.lp_infeasible_d8_n30
#print axioms PIQEC.DualLP8C.lp_infeasible_d8_n31
#print axioms PIQEC.DualLP8C.lp_infeasible_d8_n32
#print axioms PIQEC.DualLP8C.lp_infeasible_d8_n33

-- === PIQEC/DualLP8D.lean (8) ===
#print axioms PIQEC.DualLP8D.lpCert8_34_valid
#print axioms PIQEC.DualLP8D.lpCert8_35_valid
#print axioms PIQEC.DualLP8D.lpCert8_36_valid
#print axioms PIQEC.DualLP8D.lpCert8_37_valid
#print axioms PIQEC.DualLP8D.lp_infeasible_d8_n34
#print axioms PIQEC.DualLP8D.lp_infeasible_d8_n35
#print axioms PIQEC.DualLP8D.lp_infeasible_d8_n36
#print axioms PIQEC.DualLP8D.lp_infeasible_d8_n37

-- === PIQEC/DualLP8E.lean (6) ===
#print axioms PIQEC.DualLP8E.lpCert8_38_valid
#print axioms PIQEC.DualLP8E.lpCert8_39_valid
#print axioms PIQEC.DualLP8E.lpCert8_40_valid
#print axioms PIQEC.DualLP8E.lp_infeasible_d8_n38
#print axioms PIQEC.DualLP8E.lp_infeasible_d8_n39
#print axioms PIQEC.DualLP8E.lp_infeasible_d8_n40

-- === PIQEC/DualLP8F.lean (4) ===
#print axioms PIQEC.DualLP8F.lpCert8_41_valid
#print axioms PIQEC.DualLP8F.lpCert8_42_valid
#print axioms PIQEC.DualLP8F.lp_infeasible_d8_n41
#print axioms PIQEC.DualLP8F.lp_infeasible_d8_n42

-- === PIQEC/DualLPCore.lean (1) ===
#print axioms PIQEC.DualLP.checkLPFarkasCert_sound

-- === PIQEC/DualLPFast.lean (14) ===
#print axioms PIQEC.DualLPFast.factList_eq
#print axioms PIQEC.DualLPFast.getNat_factList
#print axioms PIQEC.DualLPFast.exactDInv_spec
#print axioms PIQEC.DualLPFast.exactRacahInt_toReal
#print axioms PIQEC.DualLPFast.lam2Fast_toReal
#print axioms PIQEC.DualLPFast.lamTable_toReal
#print axioms PIQEC.DualLPFast.vecAddScaled_len
#print axioms PIQEC.DualLPFast.vecSubScaled_len
#print axioms PIQEC.DualLPFast.getQR_vecAddScaled
#print axioms PIQEC.DualLPFast.getQR_vecSubScaled
#print axioms PIQEC.DualLPFast.shadowRowFast_spec
#print axioms PIQEC.DualLPFast.lpEqRowFast_spec
#print axioms PIQEC.DualLPFast.lpGeRowFast_spec
#print axioms PIQEC.DualLPFast.checkLPFarkasCertFast_sound

-- === PIQEC/Existence28.lean (31) ===
#print axioms PIQEC.Existence28.A_q_pos
#print axioms PIQEC.Existence28.disc_q_pos
#print axioms PIQEC.Existence28.t_real_pos
#print axioms PIQEC.Existence28.w2_real_sq
#print axioms PIQEC.Existence28.w2_real_minpoly
#print axioms PIQEC.Existence28.A2_q_cast
#print axioms PIQEC.Existence28.c4_0_cast
#print axioms PIQEC.Existence28.c4_2_cast
#print axioms PIQEC.Existence28.c6_0_cast
#print axioms PIQEC.Existence28.c6_2_cast
#print axioms PIQEC.Existence28.evalR_zero
#print axioms PIQEC.Existence28.evalR_of_z4IsZero
#print axioms PIQEC.Existence28.evalR_add
#print axioms PIQEC.Existence28.evalR_sub
#print axioms PIQEC.Existence28.evalR_scale
#print axioms PIQEC.Existence28.evalR_eq_of_z4Eq
#print axioms PIQEC.Existence28.evalR_mulScaled
#print axioms PIQEC.Existence28.diagId29_cast
#print axioms PIQEC.Existence28.diagMulRightJp28_cast
#print axioms PIQEC.Existence28.diagCommJm28_cast
#print axioms PIQEC.Existence28.powJpDiag28_cast
#print axioms PIQEC.Existence28.sphTensorDiag28_cast
#print axioms PIQEC.Existence28.evalR_z4Sum_aux
#print axioms PIQEC.Existence28.evalR_z4Sum_fin
#print axioms PIQEC.Existence28.evalC_quadFormDiag
#print axioms PIQEC.Existence28.checkNormAndOrtho_true
#print axioms PIQEC.Existence28.checkAllKL_true
#print axioms PIQEC.Existence28.S0_real_pos
#print axioms PIQEC.Existence28.N0_real_pos
#print axioms PIQEC.Existence28.isPICode_28_6
#print axioms PIQEC.Existence28.exists_pi_code_28_6

-- === PIQEC/LocalErrors28.lean (10) ===
#print axioms PIQEC.LocalErrors28.dickeAmp_diagD
#print axioms PIQEC.LocalErrors28.localMatrixUnitComp_diagD
#print axioms PIQEC.LocalErrors28.evalR_z4SumList
#print axioms PIQEC.LocalErrors28.evalC_localMUSum
#print axioms PIQEC.LocalErrors28.checkAllLocalMU_true
#print axioms PIQEC.LocalErrors28.checkZ6Neg_true
#print axioms PIQEC.LocalErrors28.t_real_gt_617897
#print axioms PIQEC.LocalErrors28.local_matrix_units_kl_28_6
#print axioms PIQEC.LocalErrors28.weight6_z6_fails_28_6
#print axioms PIQEC.LocalErrors28.exact_distance_6_code_28

-- === PIQEC/PhysicalBridges.lean (9) ===
#print axioms PIQEC.PhysicalBridges.innerC_conj_symm
#print axioms PIQEC.PhysicalBridges.codeProj_hermitian
#print axioms PIQEC.PhysicalBridges.codeProj_idempotent
#print axioms PIQEC.PhysicalBridges.codeProj_trace
#print axioms PIQEC.PhysicalBridges.codeProj_frob_sq
#print axioms PIQEC.PhysicalBridges.trace_codeProj_mul
#print axioms PIQEC.PhysicalBridges.trace_codeProj_mul_codeProj_mul
#print axioms PIQEC.PhysicalBridges.codeProj_kl_quadratic
#print axioms PIQEC.PhysicalBridges.codeProj_28_6_exact

-- === PIQEC/QRep.lean (15) ===
#print axioms PIQEC.QRep.mkQR_toReal
#print axioms PIQEC.QRep.QR.den_pos
#print axioms PIQEC.QRep.QR.den_pos_real
#print axioms PIQEC.QRep.QR.den_ne_zero_real
#print axioms PIQEC.QRep.qZero_toReal
#print axioms PIQEC.QRep.qOne_toReal
#print axioms PIQEC.QRep.ofInt_toReal
#print axioms PIQEC.QRep.ofNat_toReal
#print axioms PIQEC.QRep.qNeg_toReal
#print axioms PIQEC.QRep.qAdd_toReal
#print axioms PIQEC.QRep.qSub_toReal
#print axioms PIQEC.QRep.qMul_toReal
#print axioms PIQEC.QRep.qEq_sound
#print axioms PIQEC.QRep.qLe_sound
#print axioms PIQEC.QRep.qLt_sound

-- === PIQEC/SDP3_12_4.lean (1) ===
#print axioms PIQEC.SDP3_12_4.sdp3_infeasible_12_4

-- === PIQEC/SDP3_12_4_Global.lean (1) ===
#print axioms PIQEC.SDP3_12_4.global_ok

-- === PIQEC/SDP3_12_4_S01.lean (1) ===
#print axioms PIQEC.SDP3_12_4_S01.shard_ok

-- === PIQEC/SDP3_26_6.lean (1) ===
#print axioms PIQEC.SDP3_26_6.sdp3_infeasible_26_6

-- === PIQEC/SDP3_26_6_Global.lean (1) ===
#print axioms PIQEC.SDP3_26_6.global_ok

-- === PIQEC/SDP3_26_6_S01.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S01.shard_ok

-- === PIQEC/SDP3_26_6_S02.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S02.shard_ok

-- === PIQEC/SDP3_26_6_S03.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S03.shard_ok

-- === PIQEC/SDP3_26_6_S04.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S04.shard_ok

-- === PIQEC/SDP3_26_6_S05.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S05.shard_ok

-- === PIQEC/SDP3_26_6_S06.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S06.shard_ok

-- === PIQEC/SDP3_26_6_S07.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S07.shard_ok

-- === PIQEC/SDP3_26_6_S08.lean (1) ===
#print axioms PIQEC.SDP3_26_6_S08.shard_ok

-- === PIQEC/SDP3Arith.lean (45) ===
#print axioms PIQEC.SDP3Arith.getInt0_eq_getElem
#print axioms PIQEC.SDP3Arith.getInt0_of_ge
#print axioms PIQEC.SDP3Arith.getRow0_eq_getElem
#print axioms PIQEC.SDP3Arith.getInt0_map
#print axioms PIQEC.SDP3Arith.getRow0_map
#print axioms PIQEC.SDP3Arith.dotZip_eq_fin_sum
#print axioms PIQEC.SDP3Arith.getMat0_transposeInt
#print axioms PIQEC.SDP3Arith.length_getRow0_transposeInt
#print axioms PIQEC.SDP3Arith.QInt.den_pos
#print axioms PIQEC.SDP3Arith.QInt.den_cast_pos
#print axioms PIQEC.SDP3Arith.QInt.den_cast_ne_zero
#print axioms PIQEC.SDP3Arith.QInt.mkPos_toReal
#print axioms PIQEC.SDP3Arith.QInt.zero_toReal
#print axioms PIQEC.SDP3Arith.QInt.one_toReal
#print axioms PIQEC.SDP3Arith.QInt.ofInt_toReal
#print axioms PIQEC.SDP3Arith.QInt.ofNat_toReal
#print axioms PIQEC.SDP3Arith.QInt.neg_toReal
#print axioms PIQEC.SDP3Arith.QInt.add_toReal
#print axioms PIQEC.SDP3Arith.QInt.sub_toReal
#print axioms PIQEC.SDP3Arith.QInt.mul_toReal
#print axioms PIQEC.SDP3Arith.QInt.eqBool_sound
#print axioms PIQEC.SDP3Arith.QInt.lt0Bool_sound
#print axioms PIQEC.SDP3Arith.QInt.ge0Bool_sound
#print axioms PIQEC.SDP3Arith.QInt.scaleToCommon_sound
#print axioms PIQEC.SDP3Arith.QInt.sumToCommon_sound
#print axioms PIQEC.SDP3Arith.pow2Num_pos
#print axioms PIQEC.SDP3Arith.pow2Den_pos
#print axioms PIQEC.SDP3Arith.pow2Z_pos
#print axioms PIQEC.SDP3Arith.pow2Z_ne_zero
#print axioms PIQEC.SDP3Arith.pow2Z_eq_shift
#print axioms PIQEC.SDP3Arith.SMat.den_pos
#print axioms PIQEC.SDP3Arith.SMat.den_cast_pos
#print axioms PIQEC.SDP3Arith.SMat.den_cast_ne_zero
#print axioms PIQEC.SDP3Arith.SMat.eqBool_sound
#print axioms PIQEC.SDP3Arith.UTMat.den_pos
#print axioms PIQEC.SDP3Arith.UTMat.den_cast_pos
#print axioms PIQEC.SDP3Arith.UTMat.den_cast_ne_zero
#print axioms PIQEC.SDP3Arith.UTMat.toReal_upperTri
#print axioms PIQEC.SDP3Arith.UTMat.validCols_len
#print axioms PIQEC.SDP3Arith.UTMat.entryInt_eq_getInt0
#print axioms PIQEC.SDP3Arith.UTMat.diagNonzero_sound
#print axioms PIQEC.SDP3Arith.UTMat.gramSMat_toReal
#print axioms PIQEC.SDP3Arith.UTMat.congrRows_spec
#print axioms PIQEC.SDP3Arith.UTMat.congrSymDD_sound
#print axioms PIQEC.SDP3Arith.racahRec_toReal

-- === PIQEC/SDP3Check.lean (24) ===
#print axioms PIQEC.SDP3Check.qrToQInt_toReal
#print axioms PIQEC.SDP3Check.jIdxOf_spec
#print axioms PIQEC.SDP3Check.jIdxOf_of_idx
#print axioms PIQEC.SDP3Check.jsList_mem_props
#print axioms PIQEC.SDP3Check.getNat0_jsList_mem
#print axioms PIQEC.SDP3Check.jsList_eq_fast
#print axioms PIQEC.SDP3Check.posInJsFast_eq
#print axioms PIQEC.SDP3Check.subList_eq_fast
#print axioms PIQEC.SDP3Check.posInSubFast_eq
#print axioms PIQEC.SDP3Check.Z_X_def_symm
#print axioms PIQEC.SDP3Check.listMinInt_le
#print axioms PIQEC.SDP3Check.s12Int_toReal
#print axioms PIQEC.SDP3Check.ph3Int_toReal
#print axioms PIQEC.SDP3Check.wHatQ_toReal
#print axioms PIQEC.SDP3Check.w6KL3Q_toReal
#print axioms PIQEC.SDP3Check.w6KL3QFast_eq
#print axioms PIQEC.SDP3Check.coeffPTRQFast_eq
#print axioms PIQEC.SDP3Check.coeffPTRQ_toReal
#print axioms PIQEC.SDP3Check.buildQIntRows_spec
#print axioms PIQEC.SDP3Check.scaleListOpt_sound
#print axioms PIQEC.SDP3Check.checkM23_sound
#print axioms PIQEC.SDP3Check.checkDiffSMat_sound
#print axioms PIQEC.SDP3Check.checkDeltaObj_sound
#print axioms PIQEC.SDP3Check.checkDeltaCP_sound

-- === PIQEC/SDP3Core.lean (8) ===
#print axioms PIQEC.SDP3Core.trace_RTR_nonneg
#print axioms PIQEC.SDP3Core.psd_diag_nonneg
#print axioms PIQEC.SDP3Core.psd_pair_nonneg
#print axioms PIQEC.SDP3Core.trace_DD_nonneg
#print axioms PIQEC.SDP3Core.trace_DDSOS_nonneg
#print axioms PIQEC.SDP3Core.sdp_infeasible_of_ddsos_dual
#print axioms PIQEC.SDP3Core.isPSD_of_congruence_symDD
#print axioms PIQEC.SDP3Core.outward_farkas_infeasible

-- === PIQEC/SDP3Def.lean (5) ===
#print axioms PIQEC.SDP3Def.upperTriInvAux_spec
#print axioms PIQEC.SDP3Def.isPSD_of_upperTri_congruence_symDD
#print axioms PIQEC.SDP3Def.isPSD_of_diag_congruence
#print axioms PIQEC.SDP3Def.sdp3_implies_lp
#print axioms PIQEC.SDP3Def.sdp3Feasible_to_scaled

-- === PIQEC/SDP3Dual.lean (7) ===
#print axioms PIQEC.SDP3Dual.trace_congruence_symDD_nonneg
#print axioms PIQEC.SDP3Dual.trace_upperTri_congruence_symDD_nonneg
#print axioms PIQEC.SDP3Dual.posInJs_some_iff
#print axioms PIQEC.SDP3Dual.posInJs_getNat0
#print axioms PIQEC.SDP3Dual.subList_lt
#print axioms PIQEC.SDP3Dual.posInSub_some_iff
#print axioms PIQEC.SDP3Dual.sdp3_infeasible_of_dual

-- === PIQEC/SDP3Verify.lean (11) ===
#print axioms PIQEC.SDP3Verify.checkSkewSMat_sound
#print axioms PIQEC.SDP3Verify.skewU_eq_SMat
#print axioms PIQEC.SDP3Verify.dotZip_MU_toReal
#print axioms PIQEC.SDP3Verify.dotZip_KH_toReal
#print axioms PIQEC.SDP3Verify.checkShard_nil
#print axioms PIQEC.SDP3Verify.checkShard_cons
#print axioms PIQEC.SDP3Verify.checkShard_sound
#print axioms PIQEC.SDP3Verify.getWit0_append_left
#print axioms PIQEC.SDP3Verify.getWit0_append_right
#print axioms PIQEC.SDP3Verify.checkShard_append
#print axioms PIQEC.SDP3Verify.sdp3_infeasible_of_shards
