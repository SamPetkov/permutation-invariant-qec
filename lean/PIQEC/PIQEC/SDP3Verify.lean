import PIQEC.SDP3Check

/-!
# Pure-Kernel Stationarity, Rump Congruence, Global Dual, & Sharded Assembly (`SDP3Verify`)

Completes the zero-GCD pure-kernel 3-copy `SU(2)` SDP verifier:
  - `checkStationarityPar`: verifies `-G_full(J2, par) = W_ZX` on `ri ≤ ci` (using
    exact symmetry `Z_X_def_symm`) and verifies `IsSymDD (P_Xᵀ W_ZX P_X)`.
  - `checkJ2Witness`: single-`J2` combined checker (sharing `factList`, `Q`, all 8 Gram
    matrices, `W_M23`, `U_cols`, `LO_T`, `A_cols` with ZERO recomputation).
  - `checkSDP3Global`: global `vList ≥ 0`, `c_p`, and `obj < 0` check via `DualLPFast.lamTable`.
  - `checkShard` & `sdp3_infeasible_of_shards`: parallel sharded assembly theorem proving
    `¬ SDP3Feasible G.n G.d G.K` with ZERO `native_decide` and ZERO `sorry`.
-/

namespace PIQEC.SDP3Verify

open scoped BigOperators
open PIQEC.QRep PIQEC.SDP3Core PIQEC.DualLP PIQEC.DualLPFast
open PIQEC.SDP3Def PIQEC.SDP3Dual PIQEC.SDP3Arith PIQEC.SDP3Check

-- ============================================================
-- 1. S23 Skew Check & Matrix Product Helper
-- ============================================================

def checkSkewSMat (m : ℕ) (U : SMat) : Bool :=
  (U.rows.length == m) &&
  (List.range m).all fun r =>
    let rowR := getRow0 U.rows r
    (rowR.length == m) &&
    (List.range m).all fun c => getInt0 rowR c == -U.entryInt c r

lemma checkSkewSMat_sound (m : ℕ) (U : SMat) (h : checkSkewSMat m U = true) :
    U.rows.length = m ∧
    (∀ r < m, (getRow0 U.rows r).length = m) ∧
    (∀ r < m, ∀ c < m, U.toReal r c = -U.toReal c r) ∧
    (∀ r < m, U.toReal r r = 0) := by
  unfold checkSkewSMat at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have hlen : U.rows.length = m := by simpa using h.1
  have hrlen : ∀ r < m, (getRow0 U.rows r).length = m := by
    intro r hr; have h1 := h.2 r (List.mem_range.mpr hr); rw [Bool.and_eq_true] at h1; simpa using h1.1
  have hskew : ∀ r < m, ∀ c < m, U.toReal r c = -U.toReal c r := by
    intro r hr c hc
    have h1 := h.2 r (List.mem_range.mpr hr)
    rw [Bool.and_eq_true, List.all_eq_true] at h1
    have h2 := h1.2 c (List.mem_range.mpr hc)
    have hz : U.entryInt r c = -U.entryInt c r := by simpa [SMat.entryInt, getMat0] using h2
    unfold SMat.toReal; rw [hz]; push_cast; ring
  have hdiag : ∀ r < m, U.toReal r r = 0 := fun r hr => by
    have h1 := hskew r hr r hr; linarith
  exact ⟨hlen, hrlen, hskew, hdiag⟩

lemma skewU_eq_SMat {n d K : ℕ} (D : SDP3DualCert n d K) (J2 : ℕ) (U : SMat)
    (hU_eq : ∀ ia ib, D.u_S23 J2 ia ib = U.toReal ia ib)
    (hskew : ∀ r < (jsList n J2).length, ∀ c < (jsList n J2).length, U.toReal r c = -U.toReal c r)
    (hdiag : ∀ r < (jsList n J2).length, U.toReal r r = 0)
    (k c : ℕ) (hk : k < (jsList n J2).length) (hc : c < (jsList n J2).length) :
    D.skewU J2 k c = U.toReal k c := by
  unfold SDP3DualCert.skewU
  by_cases h1 : k < c
  · simp only [h1, ↓reduceIte]; exact hU_eq k c
  · by_cases h2 : c < k
    · simp only [h1, h2, ↓reduceIte]; rw [hU_eq c k, hskew k hk c hc]
    · have heq : k = c := by omega
      subst heq; simp only [h1, ↓reduceIte]; exact (hdiag k hk).symm

lemma dotZip_MU_toReal {n d K : ℕ} (D : SDP3DualCert n d K) (J2 : ℕ) (W_M23 U : SMat)
    (hM_len : ∀ r < (jsList n J2).length, (getRow0 W_M23.rows r).length = (jsList n J2).length)
    (hM_val : ∀ r < (jsList n J2).length, ∀ c < (jsList n J2).length, W_M23.toReal r c = M23HatR D.p2 n J2 r c)
    (hU_len : U.rows.length = (jsList n J2).length)
    (hU_skew : ∀ k < (jsList n J2).length, ∀ c < (jsList n J2).length, D.skewU J2 k c = U.toReal k c)
    (r c : ℕ) (hr : r < (jsList n J2).length) (hc : c < (jsList n J2).length) :
    (dotZip (getRow0 W_M23.rows r) (getRow0 (transposeInt (jsList n J2).length U.rows) c) : ℝ) /
      ((W_M23.den * U.den : ℕ) : ℝ) =
      ∑ k : Fin (jsList n J2).length, M23HatR D.p2 n J2 r k.val * D.skewU J2 k.val c := by
  set m := (jsList n J2).length
  have h1 : (getRow0 W_M23.rows r).length ≤ m := le_of_eq (hM_len r hr)
  have h2 : (getRow0 (transposeInt m U.rows) c).length ≤ m := by
    rw [length_getRow0_transposeInt m U.rows c hc, hU_len]
  rw [dotZip_eq_fin_sum m _ _ h1 h2]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hu : getInt0 (getRow0 (transposeInt m U.rows) c) k.val = U.entryInt k.val c :=
    getMat0_transposeInt m U.rows c k.val hc (by omega)
  rw [hu, ← hM_val r hr k.val k.isLt, hU_skew k.val k.isLt c hc]
  unfold SMat.toReal SMat.entryInt getMat0
  have hm_ne := W_M23.den_cast_ne_zero
  have hu_ne := U.den_cast_ne_zero
  field_simp [hm_ne, hu_ne]

-- ============================================================
-- 2. Banded KL3 Matrix Product Helper (`buildWklOpt`, `dotZip_KH`)
-- ============================================================

private lemma getNat0_map_nat {α : Type*} (f : α → ℕ) (l : List α) (k : ℕ) (hk : k < l.length) :
    getNat0 (l.map f) k = f l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.map_cons, getNat0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma getNat0_eq_elem_verify (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    getNat0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getNat0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma buildQIntRows_symm (fs : List ℕ) (n J2 : ℕ) (js : List ℕ) (shifts : List ℤ)
    (ia ib : ℕ) (hia : ia < js.length) (hib : ib < js.length) :
    getMat0 (buildQIntRows fs n J2 js shifts) ia ib =
      getMat0 (buildQIntRows fs n J2 js shifts) ib ia := by
  unfold buildQIntRows getMat0
  dsimp only
  conv_lhs =>
    rw [getRow0_map _ (List.range js.length) ia (by simp [hia])]
    simp only [List.getElem_range]
    rw [getInt0_map _ (List.range js.length) ib (by simp [hib])]
    simp only [List.getElem_range]
  conv_rhs =>
    rw [getRow0_map _ (List.range js.length) ib (by simp [hib])]
    simp only [List.getElem_range]
    rw [getInt0_map _ (List.range js.length) ia (by simp [hia])]
    simp only [List.getElem_range]
  by_cases h1 : ia ≤ ib
  · by_cases h2 : ib ≤ ia
    · have heq : ia = ib := by omega
      subst heq; rfl
    · simp [h1, h2]
  · have h2 : ib ≤ ia := by omega
    simp [h1, h2]

def buildWklCell (fs : List ℕ) (G : SDP3GlobalData) (J2 d_wkl : ℕ)
    (u v dInvU dInvV pNu pDu pNv pDv : ℕ) : Option ℤ :=
  let terms : List QInt :=
    (List.range G.d).map fun L =>
      if kl3Cond L u v then
        let uq := uKL3BandGet G.u_KL3_band L u v
        if uq.num == 0 then QInt.zero
        else uq.mul (w6KL3QFast fs G.n J2 L u v dInvU dInvV pNu pDu pNv pDv)
      else QInt.zero
  QInt.sumToCommon d_wkl terms

def buildWklRowOpt (fs : List ℕ) (G : SDP3GlobalData) (J2 : ℕ) (js dInvList p2NList p2DList : List ℕ)
    (d_wkl u dInvU pNu pDu : ℕ) : List ℕ → Option (List (ℕ × ℤ))
  | [] => some []
  | iv :: ivs =>
    let v := getNat0 js iv
    let diff := if u ≥ v then u - v else v - u
    if diff < G.d then
      let dInvV := getNat0 dInvList iv
      let pNv := getNat0 p2NList iv
      let pDv := getNat0 p2DList iv
      match buildWklCell fs G J2 d_wkl u v dInvU dInvV pNu pDu pNv pDv,
            buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl u dInvU pNu pDu ivs with
      | some z, some rest => some ((iv, z) :: rest)
      | _, _ => none
    else
      buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl u dInvU pNu pDu ivs

def buildWklAllOpt (fs : List ℕ) (G : SDP3GlobalData) (J2 : ℕ) (js dInvList p2NList p2DList : List ℕ)
    (d_wkl : ℕ) : List ℕ → Option (List (List (ℕ × ℤ)))
  | [] => some []
  | iu :: ius =>
    let u := getNat0 js iu
    let dInvU := getNat0 dInvList iu
    let pNu := getNat0 p2NList iu
    let pDu := getNat0 p2DList iu
    match buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl u dInvU pNu pDu (List.range js.length),
          buildWklAllOpt fs G J2 js dInvList p2NList p2DList d_wkl ius with
    | some row, some rows => some (row :: rows)
    | _, _ => none

def getWklRow0 : List (List (ℕ × ℤ)) → ℕ → List (ℕ × ℤ)
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getWklRow0 rs k

private lemma getWklRow0_eq_getElem (l : List (List (ℕ × ℤ))) (k : ℕ) (hk : k < l.length) :
    getWklRow0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getWklRow0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma buildWklCell_sound (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (J2 : ℕ) (hJ2 : J2 ∈ J2List G.n) (d_wkl : ℕ) (hd : 0 < d_wkl)
    (iu iv : Fin (jsList G.n J2).length) (z : ℤ) :
    let fs := factList (3 * G.n + 2)
    let u := getNat0 (jsList G.n J2) iu.val
    let v := getNat0 (jsList G.n J2) iv.val
    let eu := getInt0 (getRow0 G.e_p2_all (jIdxOf G.n J2)) iu.val
    let ev := getInt0 (getRow0 G.e_p2_all (jIdxOf G.n J2)) iv.val
    buildWklCell fs G J2 d_wkl u v
      (exactDInv fs (2 * u) G.n J2) (exactDInv fs (2 * v) G.n J2)
      (pow2Num eu) (pow2Den eu) (pow2Num ev) (pow2Den ev) = some z →
    let D := toDualCert G allWits
    (z : ℝ) / (d_wkl : ℝ) =
      ∑ L : Fin G.d,
        if kl3Cond L.val u v then
          D.u_KL3 L.val u v * w6KL3R D.p2 G.n J2 L.val iu.val iv.val
        else 0 := by
  intro fs u v eu ev h D
  unfold buildWklCell at h
  have hsum := QInt.sumToCommon_sound d_wkl hd _ z h
  rw [← hsum, List.map_map]
  have hmap_sum : ∀ (m : ℕ) (f : ℕ → ℝ), ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          Fin.sum_univ_castSucc, ih]; simp
  rw [hmap_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  dsimp only [Function.comp_def]
  by_cases hc : kl3Cond L.val u v
  · simp only [hc, ↓reduceIte]
    by_cases h0 : (uKL3BandGet G.u_KL3_band L.val u v).num = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, QInt.zero_toReal]
      change (0 : ℝ) = (uKL3BandGet G.u_KL3_band L.val u v).toReal * _
      simp [QInt.toReal, h0]
    · have hbf : ((uKL3BandGet G.u_KL3_band L.val u v).num == 0) = false := beq_false_of_ne h0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, QInt.mul_toReal, w6KL3QFast_eq]
      have hw6 := w6KL3Q_toReal G.n J2 L.val iu.val iv.val hJ2 iu.isLt iv.isLt eu ev
      rw [hw6]
      rfl
  · simp only [hc, ↓reduceIte, QInt.zero_toReal]

private lemma buildWklRowOpt_sum (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (J2 : ℕ) (hJ2 : J2 ∈ J2List G.n)
    (heLen : (getRow0 G.e_p2_all (jIdxOf G.n J2)).length = (jsList G.n J2).length)
    (d_wkl : ℕ) (hd : 0 < d_wkl)
    (iu : Fin (jsList G.n J2).length) (g : ℕ → ℝ) (ivs : List ℕ)
    (hivs : ∀ iv ∈ ivs, iv < (jsList G.n J2).length)
    (row : List (ℕ × ℤ)) :
    let fs := factList (3 * G.n + 2)
    let js := jsList G.n J2
    let eList := getRow0 G.e_p2_all (jIdxOf G.n J2)
    let dInvList := js.map fun a => exactDInv fs (2 * a) G.n J2
    let p2NList := eList.map pow2Num
    let p2DList := eList.map pow2Den
    let u := getNat0 js iu.val
    let eu := getInt0 eList iu.val
    buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl u
      (exactDInv fs (2 * u) G.n J2) (pow2Num eu) (pow2Den eu) ivs = some row →
    let D := toDualCert G allWits
    ((row.map fun (iv, z) => ((z : ℝ) / (d_wkl : ℝ)) * g iv).sum) =
      (ivs.map fun iv =>
        (∑ L : Fin G.d,
          if kl3Cond L.val u (getNat0 js iv) then
            D.u_KL3 L.val u (getNat0 js iv) * w6KL3R D.p2 G.n J2 L.val iu.val iv
          else 0) * g iv).sum := by
  intro fs js eList dInvList p2NList p2DList u eu h D
  induction ivs generalizing row with
  | nil =>
    simp only [buildWklRowOpt, Option.some.injEq] at h
    subst h; simp
  | cons iv ivs ih =>
    unfold buildWklRowOpt at h
    dsimp only at h
    have hiv_lt : iv < js.length := hivs iv (by simp)
    have hivs_tl : ∀ x ∈ ivs, x < js.length := fun x hx => hivs x (by simp [hx])
    have heL : eList.length = js.length := heLen
    set v := getNat0 js iv
    have hdInvV : getNat0 dInvList iv = exactDInv fs (2 * v) G.n J2 := by
      unfold dInvList; rw [getNat0_map_nat _ js iv hiv_lt, ← getNat0_eq_elem_verify js iv hiv_lt]
    have hpNv : getNat0 p2NList iv = pow2Num (getInt0 eList iv) := by
      unfold p2NList; rw [getNat0_map_nat _ eList iv (by omega), ← getInt0_eq_getElem eList iv (by omega)]
    have hpDv : getNat0 p2DList iv = pow2Den (getInt0 eList iv) := by
      unfold p2DList; rw [getNat0_map_nat _ eList iv (by omega), ← getInt0_eq_getElem eList iv (by omega)]
    by_cases hdiff : (if u ≥ v then u - v else v - u) < G.d
    · rw [if_pos hdiff, hdInvV, hpNv, hpDv] at h
      cases hc : buildWklCell fs G J2 d_wkl u v
          (exactDInv fs (2 * u) G.n J2) (exactDInv fs (2 * v) G.n J2)
          (pow2Num eu) (pow2Den eu) (pow2Num (getInt0 eList iv)) (pow2Den (getInt0 eList iv)) with
      | none => rw [hc] at h; cases h
      | some z =>
        rw [hc] at h
        cases hr : buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl u
            (exactDInv fs (2 * u) G.n J2) (pow2Num eu) (pow2Den eu) ivs with
        | none => rw [hr] at h; cases h
        | some rest =>
          rw [hr] at h
          have hrow : row = (iv, z) :: rest := (Option.some.inj h).symm
          subst hrow
          simp only [List.map_cons, List.sum_cons]
          rw [ih hivs_tl rest hr, buildWklCell_sound G allWits J2 hJ2 d_wkl hd iu ⟨iv, hiv_lt⟩ z hc]
    · rw [if_neg hdiff] at h
      simp only [List.map_cons, List.sum_cons]
      have hzero : (∑ L : Fin G.d, if kl3Cond L.val u v then D.u_KL3 L.val u v * w6KL3R D.p2 G.n J2 L.val iu.val iv else 0) = 0 := by
        apply Finset.sum_eq_zero; intro L _
        have hnot : ¬ kl3Cond L.val u v := by
          unfold kl3Cond; intro ⟨htr, _⟩
          have hL := L.isLt
          by_cases huv : u ≥ v
          · rw [if_pos huv] at htr hdiff; omega
          · rw [if_neg huv] at htr hdiff; omega
        rw [if_neg hnot]
      rw [hzero, zero_mul, zero_add]
      exact ih hivs_tl row h

private lemma buildWklAllOpt_get (fs : List ℕ) (G : SDP3GlobalData) (J2 : ℕ)
    (js dInvList p2NList p2DList : List ℕ) (d_wkl : ℕ) (ius : List ℕ) (rows : List (List (ℕ × ℤ)))
    (h : buildWklAllOpt fs G J2 js dInvList p2NList p2DList d_wkl ius = some rows) :
    rows.length = ius.length ∧
    ∀ k (hk : k < ius.length),
      buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl (getNat0 js ius[k])
        (getNat0 dInvList ius[k]) (getNat0 p2NList ius[k]) (getNat0 p2DList ius[k]) (List.range js.length) =
        some (getWklRow0 rows k) := by
  induction ius generalizing rows with
  | nil =>
    simp only [buildWklAllOpt, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hk => by simp at hk⟩
  | cons iu ius ih =>
    unfold buildWklAllOpt at h
    dsimp only at h
    cases hr : buildWklRowOpt fs G J2 js dInvList p2NList p2DList d_wkl (getNat0 js iu)
        (getNat0 dInvList iu) (getNat0 p2NList iu) (getNat0 p2DList iu) (List.range js.length) with
    | none => rw [hr] at h; cases h
    | some row =>
      rw [hr] at h
      cases hall : buildWklAllOpt fs G J2 js dInvList p2NList p2DList d_wkl ius with
      | none => rw [hall] at h; cases h
      | some rows' =>
        rw [hall] at h
        have heq : rows = row :: rows' := (Option.some.inj h).symm
        subst heq
        obtain ⟨hlen, hrest⟩ := ih rows' hall
        refine ⟨by simp [hlen], fun k hk => ?_⟩
        cases k with
        | zero => exact hr
        | succ k => exact hrest k (by simp at hk; omega)

lemma dotZip_KH_toReal (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (hK : 0 < G.K) (J2 : ℕ) (hJ2 : J2 ∈ J2List G.n)
    (heLen : (getRow0 G.e_p2_all (jIdxOf G.n J2)).length = (jsList G.n J2).length)
    (d_w d_wkl : ℕ) (hdw : 0 < d_w) (hdwkl : 0 < d_wkl)
    (w_int : List ℤ) (wklRows : List (List (ℕ × ℤ))) :
    let fs := factList (3 * G.n + 2)
    let js := jsList G.n J2
    let m := js.length
    let eList := getRow0 G.e_p2_all (jIdxOf G.n J2)
    let eMin := listMinInt eList
    let shifts := (List.range m).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
    let Q := buildQIntRows fs G.n J2 js shifts
    let dInvList := js.map fun a => exactDInv fs (2 * a) G.n J2
    let p2NList := eList.map pow2Num
    let p2DList := eList.map pow2Den
    let wHatList := (List.range m).map fun ia => wHatQ fs G.n J2 (getNat0 js ia) (getInt0 eList ia)
    scaleListOpt d_w wHatList = some w_int →
    buildWklAllOpt fs G J2 js dInvList p2NList p2DList d_wkl (List.range m) = some wklRows →
    let rScales : List ℤ :=
      (List.range m).map fun q => ((G.K : ℤ) * s12Int G.n (getNat0 js q) - 1) * getInt0 w_int q
    let A_cols : List (List ℤ) :=
      (List.range m).map fun q =>
        let rowQq := getRow0 Q q
        wklRows.map fun wrow =>
          wrow.foldl (fun acc pair => acc + pair.2 * getInt0 rowQq pair.1) (0 : ℤ)
    ∀ p < m, ∀ q < m,
      let D := toDualCert G allWits
      ((getInt0 w_int p * getInt0 rScales q * dotZip (getRow0 Q p) (getRow0 A_cols q) : ℤ) : ℝ) *
        ((pow2Num eMin : ℝ) ^ 4) /
        (((pow2Den eMin : ℝ) ^ 4) * (d_wkl : ℝ) * (G.K : ℝ) * (d_w : ℝ) ^ 2) =
      D.kl3_half J2 p q := by
  intro fs js m eList eMin shifts Q dInvList p2NList p2DList wHatList hscW hWkl rScales A_cols p hp q hq D
  obtain ⟨hQ_len, hQ_val⟩ := buildQIntRows_spec G.n J2 hJ2 eList heLen
  obtain ⟨hw_len, hw_val⟩ := scaleListOpt_sound d_w hdw wHatList w_int hscW
  obtain ⟨hwkl_len, hwkl_get⟩ := buildWklAllOpt_get fs G J2 js dInvList p2NList p2DList d_wkl (List.range m) wklRows hWkl
  have hwkl_len_m : wklRows.length = m := by rw [hwkl_len, List.length_range]
  have hQ_D : ∀ ia < m, ∀ ib < m, QHatR D.p2 G.n J2 ia ib = (pow2Z eMin) ^ 2 * (getMat0 Q ia ib : ℝ) := by
    intro ia hia ib hib
    rw [hQ_val ia hia ib hib]; unfold QHatR; simp only [↓reduceIte]; rfl
  have hw_D : ∀ ia < m, wHatR D.p2 G.n J2 ia = (getInt0 w_int ia : ℝ) / (d_w : ℝ) := by
    intro ia hia
    have h1 := hw_val ia (by unfold wHatList; simp [hia])
    have hq_eq : getQInt0 wHatList ia = wHatQ fs G.n J2 (getNat0 js ia) (getInt0 eList ia) := by
      unfold wHatList
      have hlen : ia < (List.range m).length := by rw [List.length_range]; exact hia
      have hmap : ∀ (f : ℕ → QInt) (l : List ℕ) (k : ℕ) (hk : k < l.length),
          getQInt0 (l.map f) k = f l[k] := by
        intro f l k hk
        induction l generalizing k with
        | nil => simp at hk
        | cons x xs ih => cases k with | zero => rfl | succ k => simp only [List.map_cons, getQInt0, List.getElem_cons_succ]; exact ih k (by simpa using hk)
      rw [hmap _ (List.range m) ia hlen]; simp
    rw [hq_eq] at h1
    have hwR := (wHatQ_toReal G.n J2 hJ2 (getInt0 eList ia) (getNat0 js ia) (getNat0_jsList_mem G.n J2 ia hia)).1
    rw [← h1, hwR]; rfl
  have hrS_eq : getInt0 rScales q = ((G.K : ℤ) * s12Int G.n (getNat0 js q) - 1) * getInt0 w_int q := by
    unfold rScales
    rw [getInt0_map _ (List.range m) q (by simp [hq]), List.getElem_range]
  have hLO_D : ∀ iu < m, ((getInt0 w_int p : ℝ) * (getInt0 (getRow0 Q p) iu : ℝ)) * (pow2Z eMin) ^ 2 / (d_w : ℝ) =
      L_OR D.p2 G.n J2 iu p := by
    intro iu hiu
    unfold L_OR
    rw [hQ_D iu hiu p hp, hw_D p hp, buildQIntRows_symm fs G.n J2 js shifts iu p hiu hp]
    unfold getMat0; ring
  have hRO_D : ∀ iv < m, ((getInt0 rScales q : ℝ) * (getInt0 (getRow0 Q q) iv : ℝ)) * (pow2Z eMin) ^ 2 / ((G.K : ℝ) * (d_w : ℝ)) =
      R_OR D.p2 G.n G.K J2 q iv := by
    intro iv hiv
    unfold R_OR
    rw [hrS_eq, hQ_D q hq iv hiv, hw_D q hq, ← s12Int_toReal G.n (getNat0 js q)]
    have hKne : (G.K : ℝ) ≠ 0 := by positivity
    have hdw_ne : (d_w : ℝ) ≠ 0 := by positivity
    unfold getMat0; push_cast; field_simp [hKne, hdw_ne]
  have hfold_add : ∀ (l : List (ℕ × ℤ)) (f : ℕ × ℤ → ℤ) (acc : ℤ),
      l.foldl (fun a pair => a + f pair) acc = acc + (l.map f).sum := by
    intro l f
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  have hA_D : ∀ iu : Fin m,
      ((getInt0 rScales q : ℝ) * (getInt0 (getRow0 A_cols q) iu.val : ℝ)) * (pow2Z eMin) ^ 2 / ((d_wkl : ℝ) * (G.K : ℝ) * (d_w : ℝ)) =
      ∑ iv : Fin m,
        (∑ L : Fin G.d, if kl3Cond L.val (getNat0 js iu.val) (getNat0 js iv.val) then
          D.u_KL3 L.val (getNat0 js iu.val) (getNat0 js iv.val) * w6KL3R D.p2 G.n J2 L.val iu.val iv.val else 0) *
        R_OR D.p2 G.n G.K J2 q iv.val := by
    intro iu
    unfold A_cols
    rw [getRow0_map _ (List.range m) q (by simp [hq])]
    simp only [List.getElem_range]
    rw [getInt0_map _ wklRows iu.val (by omega), ← getWklRow0_eq_getElem wklRows iu.val (by omega)]
    rw [hfold_add _ (fun pair => pair.2 * getInt0 (getRow0 Q q) pair.1) 0, zero_add]
    have hrow_ok := hwkl_get iu.val (by simp [iu.isLt])
    simp only [List.getElem_range] at hrow_ok
    have heL : eList.length = m := heLen
    have hdInvU : getNat0 dInvList iu.val = exactDInv fs (2 * getNat0 js iu.val) G.n J2 := by
      unfold dInvList; rw [getNat0_map_nat _ js iu.val iu.isLt, ← getNat0_eq_elem_verify js iu.val iu.isLt]
    have hpNu : getNat0 p2NList iu.val = pow2Num (getInt0 eList iu.val) := by
      unfold p2NList; rw [getNat0_map_nat _ eList iu.val (by omega), ← getInt0_eq_getElem eList iu.val (by omega)]
    have hpDu : getNat0 p2DList iu.val = pow2Den (getInt0 eList iu.val) := by
      unfold p2DList; rw [getNat0_map_nat _ eList iu.val (by omega), ← getInt0_eq_getElem eList iu.val (by omega)]
    rw [hdInvU, hpNu, hpDu] at hrow_ok
    have hcast_sum : ∀ (l : List (ℕ × ℤ)),
        ((getInt0 rScales q : ℝ) * (((l.map fun pair => pair.2 * getInt0 (getRow0 Q q) pair.1).sum : ℤ) : ℝ)) *
          (pow2Z eMin) ^ 2 / ((d_wkl : ℝ) * (G.K : ℝ) * (d_w : ℝ)) =
        (l.map fun (iv, z) => ((z : ℝ) / (d_wkl : ℝ)) *
          (((getInt0 rScales q : ℝ) * (getInt0 (getRow0 Q q) iv : ℝ)) * (pow2Z eMin) ^ 2 / ((G.K : ℝ) * (d_w : ℝ)))).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, ← ih]; ring
    rw [hcast_sum]
    rw [buildWklRowOpt_sum G allWits J2 hJ2 heLen d_wkl hdwkl iu
        (fun iv => ((getInt0 rScales q : ℝ) * (getInt0 (getRow0 Q q) iv : ℝ)) * (pow2Z eMin) ^ 2 / ((G.K : ℝ) * (d_w : ℝ)))
        (List.range m) (fun x hx => List.mem_range.mp hx) _ hrow_ok]
    have hmap_sum : ∀ (k : ℕ) (f : ℕ → ℝ), ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Fin.sum_univ_castSucc, ih]; simp
    rw [hmap_sum]
    refine Finset.sum_congr rfl fun iv _ => ?_
    rw [hRO_D iv.val iv.isLt]
  have hlenQp : (getRow0 Q p).length ≤ m := le_of_eq (hQ_len p hp)
  have hlenA : (getRow0 A_cols q).length ≤ m := by
    unfold A_cols; rw [getRow0_map _ (List.range m) q (by simp [hq]), List.length_map, hwkl_len_m]
  rw [dotZip_eq_fin_sum m _ _ hlenQp hlenA]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  unfold SDP3DualCert.kl3_half
  refine Finset.sum_congr rfl fun iu _ => ?_
  have hprod : ((getInt0 w_int p : ℝ) * (getInt0 rScales q : ℝ) *
        ((getInt0 (getRow0 Q p) iu.val : ℝ) * (getInt0 (getRow0 A_cols q) iu.val : ℝ))) * (pow2Num eMin : ℝ) ^ 4 /
      ((pow2Den eMin : ℝ) ^ 4 * (d_wkl : ℝ) * (G.K : ℝ) * (d_w : ℝ) ^ 2) =
      (((getInt0 w_int p : ℝ) * (getInt0 (getRow0 Q p) iu.val : ℝ)) * (pow2Z eMin) ^ 2 / (d_w : ℝ)) *
      (((getInt0 rScales q : ℝ) * (getInt0 (getRow0 A_cols q) iu.val : ℝ)) * (pow2Z eMin) ^ 2 / ((d_wkl : ℝ) * (G.K : ℝ) * (d_w : ℝ))) := by
    unfold pow2Z
    have hdn : (pow2Den eMin : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow2Den_pos eMin))
    have h1 : (d_w : ℝ) ≠ 0 := by positivity
    have h2 : (d_wkl : ℝ) ≠ 0 := by positivity
    have h3 : (G.K : ℝ) ≠ 0 := by positivity
    field_simp [hdn, h1, h2, h3]
  rw [hprod, hLO_D iu.val iu.isLt, hA_D iu, Finset.mul_sum]
  refine Finset.sum_congr rfl fun iv _ => by ring

-- ============================================================
-- 3. Stationarity + Rump Congruence Checker for Parity `par`
-- ============================================================

def checkStationarityPar (fs : List ℕ) (G : SDP3GlobalData) (J2 par : ℕ)
    (js sub dInvList p2NList p2DList : List ℕ) (eMin : ℤ)
    (wHatList : List QInt) (W_M23 U_S23 Z_C1 Z_PMM Z_MMM W_ZX : SMat)
    (w_int rScales : List ℤ) (Q U_cols A_cols : List (List ℤ)) (PT_X : UTMat)
    (d_w d_wkl d_ptr d_g : ℕ) : Bool :=
  let mp := sub.length
  if d_w == 0 || d_wkl == 0 || d_ptr == 0 || d_g == 0 || G.K == 0 then false
  else
    let zxValid :=
      (W_ZX.rows.length == mp) &&
      (List.range mp).all fun ri =>
        let row := getRow0 W_ZX.rows ri
        (row.length == mp) &&
        (List.range mp).all fun ci => getInt0 row ci == W_ZX.entryInt ci ri
    let ptValid := UTMat.validCols mp PT_X && UTMat.diagNonzero mp PT_X
    let klNumP : ℤ := ((pow2Num eMin ^ 4 : ℕ) : ℤ)
    let klDenP : ℕ := 2 * (pow2Den eMin ^ 4) * d_wkl * G.K * d_w * d_w
    let muDenP : ℕ := 2 * W_M23.den * U_S23.den
    let j2sLen := (J2List G.n).length
    let statOk :=
      (List.range mp).all fun ri =>
        let r := getNat0 sub ri
        let a := getNat0 js r
        let dInvA := getNat0 dInvList r
        let pNr := getNat0 p2NList r
        let pDr := getNat0 p2DList r
        let wr := getQInt0 wHatList r
        let upa := getQInt0 G.u_Pi2 a
        let cpa := getQInt0 G.c_p a
        let wp_r := getInt0 w_int r
        let rs_r := getInt0 rScales r
        let rowMr := getRow0 W_M23.rows r
        let colUr := getRow0 U_cols r
        let rowQr := getRow0 Q r
        let colAr := getRow0 A_cols r
        (List.range (mp - ri)).all fun d =>
          let ci := ri + d
          let c := getNat0 sub ci
          let b := getNat0 js c
          let dInvB := getNat0 dInvList c
          let pNc := getNat0 p2NList c
          let pDc := getNat0 p2DList c
          let wc := getQInt0 wHatList c
          let upb := getQInt0 G.u_Pi2 b
          -- 1. diag_cp
          let q_diag : QInt :=
            if ri == ci then
              QInt.mkPos (((J2 + 1 : ℕ) : ℤ) * wr.num * cpa.num) (G.K * wr.den * cpa.den)
            else QInt.zero
          -- 2. pi2 (split into upa and upb)
          let mrc := W_M23.entryInt r c
          let piPreNum : ℤ := -((J2 + 1 : ℕ) : ℤ) * wr.num * wc.num * mrc
          let piPreDen : ℕ := 2 * wr.den * wc.den * W_M23.den
          let q_pi2_a := QInt.mkPos (piPreNum * upa.num) (piPreDen * upa.den)
          let q_pi2_b := QInt.mkPos (piPreNum * upb.num) (piPreDen * upb.den)
          -- 3. s23
          let mu_rc := dotZip rowMr (getRow0 U_cols c)
          let mu_cr := dotZip (getRow0 W_M23.rows c) colUr
          let q_s23_a := QInt.mkPos (-(wr.num * mu_rc)) (wr.den * muDenP)
          let q_s23_b := QInt.mkPos (-(wc.num * mu_cr)) (wc.den * muDenP)
          -- 4. kl3 (zero RO_T / LO_T!)
          let kh_rc := wp_r * getInt0 rScales c * dotZip rowQr (getRow0 A_cols c)
          let kh_cr := getInt0 w_int c * rs_r * dotZip (getRow0 Q c) colAr
          let q_kl3 := QInt.mkPos (-(kh_rc + kh_cr) * klNumP) klDenP
          -- 5. local_psd
          let q_loc1 := QInt.mkPos (-Z_C1.entryInt ri ci) Z_C1.den
          let q_loc2 := QInt.mkPos (Z_PMM.entryInt r c) Z_PMM.den
          let q_loc3 := QInt.mkPos (-Z_MMM.entryInt r c) Z_MMM.den
          -- 6. ptr (O(1) posInJsFast/posInSubFast + hoisted exactDInv + zero skip!)
          let ptrTerms : List QInt :=
            (List.range j2sLen).map fun j2pIdx =>
              let J2p := G.n % 2 + 2 * j2pIdx
              match posInJsFast G.n J2p a, posInJsFast G.n J2p b with
              | some ia_p, some ib_p =>
                match posInSubFast G.n J2p par ia_p, posInSubFast G.n J2p par ib_p with
                | some rp, some cp =>
                  let wd := G.w_dptr par j2pIdx
                  let wval := wd.entryInt rp cp
                  if wval == 0 then QInt.zero
                  else
                    let eListP := getRow0 G.e_p2_all j2pIdx
                    let cptr := coeffPTRQFast fs G.n J2 J2p a b dInvA dInvB pNr pDr pNc pDc
                      (getInt0 eListP ia_p) (getInt0 eListP ib_p)
                    QInt.mkPos (cptr.num * wval) (cptr.den * wd.den)
                | _, _ => QInt.zero
              | _, _ => QInt.zero
          match QInt.sumToCommon d_ptr ptrTerms with
          | none => false
          | some ptrTot =>
            let q_ptr := QInt.mkPos ptrTot d_ptr
            let q_zx := QInt.mkPos (W_ZX.entryInt ri ci) W_ZX.den
            match QInt.sumToCommon d_g [q_diag, q_pi2_a, q_pi2_b, q_s23_a, q_s23_b, q_kl3, q_loc1, q_loc2, q_loc3, q_ptr, q_zx] with
            | some 0 => true
            | _ => false
    let ddOk := UTMat.isSymDDInt mp (UTMat.congrRows mp PT_X W_ZX.rows)
    zxValid && ptValid && statOk && ddOk

/-- Combined single-`J2` witness verifier (runs INSIDE parallel shards via `decide +kernel`). -/
def checkJ2Witness (G : SDP3GlobalData) (jIdx : ℕ) (W : SDP3J2Witness) : Bool :=
  let n := G.n
  let J2 := n % 2 + 2 * jIdx
  let js := jsListFast n J2
  let m := js.length
  let sub0 := subListFast n J2 0
  let sub1 := subListFast n J2 1
  let m0 := sub0.length
  let m1 := sub1.length
  let eList := getRow0 G.e_p2_all jIdx
  if eList.length != m || G.K == 0 then false
  else
    let validUTs :=
      UTMat.validCols m0 W.RT_Comp1_0 && UTMat.validCols m1 W.RT_Comp1_1 &&
      UTMat.validCols m W.RT_CompPMM && UTMat.validCols m W.RT_CompMMM &&
      UTMat.validCols m0 W.RT_PTR_0 && UTMat.validCols m1 W.RT_PTR_1 &&
      UTMat.validCols m0 W.RT_PTRComp_0 && UTMat.validCols m1 W.RT_PTRComp_1
    if !validUTs then false
    else
      let fs := factList (3 * n + 2)
      let eMin := listMinInt eList
      let shifts := (List.range m).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
      let Q := buildQIntRows fs n J2 js shifts
      let dInvList := js.map fun a => exactDInv fs (2 * a) n J2
      let p2NList := eList.map pow2Num
      let p2DList := eList.map pow2Den
      let wHatList := (List.range m).map fun ia => wHatQ fs n J2 (getNat0 js ia) (getInt0 eList ia)
      let wHatInvList := (List.range m).map fun ia => wHatInvQ fs n J2 (getNat0 js ia) (getInt0 eList ia)
      let wsQs := (List.range m).map fun ic =>
        let a := getNat0 js ic
        let wq := getQInt0 wHatList ic
        QInt.mkPos (wq.num * s12Int n a) wq.den
      let m23Ok := checkM23 m eMin W.d_ws (scaleListOpt W.d_ws wsQs) Q W.W_M23
      let Z_C1_0 := UTMat.gramSMat m0 W.RT_Comp1_0
      let Z_C1_1 := UTMat.gramSMat m1 W.RT_Comp1_1
      let Z_PMM := UTMat.gramSMat m W.RT_CompPMM
      let Z_MMM := UTMat.gramSMat m W.RT_CompMMM
      let Z_PTR_0 := UTMat.gramSMat m0 W.RT_PTR_0
      let Z_PTR_1 := UTMat.gramSMat m1 W.RT_PTR_1
      let Z_PTRC_0 := UTMat.gramSMat m0 W.RT_PTRComp_0
      let Z_PTRC_1 := UTMat.gramSMat m1 W.RT_PTRComp_1
      let dptr0Ok := checkDiffSMat m0 Z_PTR_0 Z_PTRC_0 (G.w_dptr 0 jIdx)
      let dptr1Ok := checkDiffSMat m1 Z_PTR_1 Z_PTRC_1 (G.w_dptr 1 jIdx)
      let dobjOk := checkDeltaObj n G.K m wHatInvList Z_PMM Z_MMM W.d_dobj (getQInt0 G.w_dobj_all jIdx)
      let dcpOk := checkDeltaCP n J2 js wHatList wHatInvList Z_C1_0 Z_C1_1 Z_PMM Z_MMM Z_PTRC_0 Z_PTRC_1 W.W_M23 W.d_TM W.d_dcp (getListQInt0 G.w_dcp_all jIdx)
      let skewOk := checkSkewSMat m W.U_S23
      if !(m23Ok && dptr0Ok && dptr1Ok && dobjOk && dcpOk && skewOk) then false
      else if W.d_w == 0 || W.d_wkl == 0 then false
      else match scaleListOpt W.d_w wHatList, buildWklAllOpt fs G J2 js dInvList p2NList p2DList W.d_wkl (List.range m) with
      | some w_int, some wklRows =>
        let U_cols := transposeInt m W.U_S23.rows
        let rScales : List ℤ :=
          (List.range m).map fun q => ((G.K : ℤ) * s12Int n (getNat0 js q) - 1) * getInt0 w_int q
        let A_cols : List (List ℤ) :=
          (List.range m).map fun q =>
            let rowQq := getRow0 Q q
            wklRows.map fun wrow =>
              wrow.foldl (fun acc pair => acc + pair.2 * getInt0 rowQq pair.1) (0 : ℤ)
        let st0Ok := checkStationarityPar fs G J2 0 js sub0 dInvList p2NList p2DList eMin wHatList W.W_M23 W.U_S23 Z_C1_0 Z_PMM Z_MMM W.W_ZX_0 w_int rScales Q U_cols A_cols W.PT_X_0 W.d_w W.d_wkl W.d_ptr0 W.d_g0
        let st1Ok := checkStationarityPar fs G J2 1 js sub1 dInvList p2NList p2DList eMin wHatList W.W_M23 W.U_S23 Z_C1_1 Z_PMM Z_MMM W.W_ZX_1 w_int rScales Q U_cols A_cols W.PT_X_1 W.d_w W.d_wkl W.d_ptr1 W.d_g1
        st0Ok && st1Ok
      | _, _ => false

-- ============================================================
-- 4. Global Dual Checker (`checkSDP3Global`)
-- ============================================================

def parseVRows (n d K : ℕ) (lamT : List (List QR)) :
    List (LPGeKind × QInt) → Option (List (List QR × QR × QInt))
  | [] => some []
  | (k, vq) :: rest =>
    if !QInt.ge0Bool vq then none
    else match lpGeRowFast n d K lamT k, parseVRows n d K lamT rest with
    | some (row, c), some acc => some ((row, c, vq) :: acc)
    | _, _ => none

def checkSDP3Global (G : SDP3GlobalData) : Bool :=
  let n := G.n
  let d := G.d
  let K := G.K
  if K == 0 || G.obj_den == 0 then false
  else
    let lamT := lamTable n
    match parseVRows n d K lamT G.vList with
    | none => false
    | some vRows =>
      let j2Len := (J2List n).length
      -- Check c_p[a] = c_p_base(a) + ∑_{J2} w_dcp(J2, a) for every a ∈ 0..n:
      let cpOk := (List.range (n + 1)).all fun a =>
        let da := getNat0 G.cp_den a
        if da == 0 then false
        else
          let t_tr := G.u_trace.neg
          let t_sw := (G.u_swap.mul (qrToQInt (swapSign n a))).neg
          let t_kl2 : List QInt :=
            (List.range (min d (n + 1))).map fun L =>
              let lamLJ := getQR (getQRRow lamT L) a
              let coeff := qMul (qSub (qMul (ofNat K) (swapSign n a)) qOne) lamLJ
              ((getQInt0 G.u_KL2 L).mul (qrToQInt coeff)).neg
          let t_pi2 := getQInt0 G.u_Pi2 a
          let t_v : List QInt := vRows.map fun (row, _, vq) => vq.mul (qrToQInt (getQR row a))
          let t_dcp : List QInt :=
            (List.range j2Len).map fun jIdx =>
              let J2 := n % 2 + 2 * jIdx
              match posInJsFast n J2 a with
              | some ia => getQInt0 (getListQInt0 G.w_dcp_all jIdx) ia
              | none => QInt.zero
          match QInt.sumToCommon da ([t_tr, t_sw, t_pi2] ++ t_kl2 ++ t_v ++ t_dcp) with
          | none => false
          | some tot => QInt.eqBool (QInt.mkPos tot da) (getQInt0 G.c_p a)
      -- Check obj_base + ∑_{J2} w_dobj(J2) < 0:
      let objTerms : List QInt :=
        [G.u_trace.mul (QInt.ofNat (K * K)), G.u_swap.mul (QInt.ofNat K)] ++
        (vRows.map fun (_, c, vq) => vq.mul (qrToQInt c)) ++
        ((List.range j2Len).map fun jIdx => getQInt0 G.w_dobj_all jIdx)
      let objOk :=
        match QInt.sumToCommon G.obj_den objTerms with
        | none => false
        | some tot => decide (tot < 0)
      cpOk && objOk

-- ============================================================
-- 5. Soundness of `checkStationarityPar`, `checkJ2Witness`, `checkSDP3Global`
-- ============================================================

private lemma getQInt0_map' {α : Type*} (f : α → QInt) (l : List α) (k : ℕ) (hk : k < l.length) :
    getQInt0 (l.map f) k = f l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.map_cons, getQInt0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma list_map_range_sum' (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]; simp

private lemma checkStationarityPar_sound (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (J2 par : ℕ) (hJ2 : J2 ∈ J2List G.n) (hpar : par = 0 ∨ par = 1)
    (hK : 0 < G.K)
    (heLen : (getRow0 G.e_p2_all (jIdxOf G.n J2)).length = (jsList G.n J2).length)
    (W_M23 U_S23 Z_C1 Z_PMM Z_MMM W_ZX : SMat) (PT_X : UTMat)
    (d_w d_wkl d_ptr d_g : ℕ) (w_int : List ℤ) (wklRows : List (List (ℕ × ℤ)))
    (hM_len : ∀ r < (jsList G.n J2).length, (getRow0 W_M23.rows r).length = (jsList G.n J2).length)
    (hM_val : ∀ r < (jsList G.n J2).length, ∀ c < (jsList G.n J2).length,
      W_M23.toReal r c = M23HatR (toDualCert G allWits).p2 G.n J2 r c)
    (hU_len : U_S23.rows.length = (jsList G.n J2).length)
    (hU_skew : ∀ k < (jsList G.n J2).length, ∀ c < (jsList G.n J2).length,
      (toDualCert G allWits).skewU J2 k c = U_S23.toReal k c)
    (hC1 : ∀ r c : Fin (subList G.n J2 par).length, Z_C1.toReal r.val c.val = (toDualCert G allWits).Z_Comp1 J2 par r c)
    (hPMM : ∀ r c : Fin (jsList G.n J2).length, Z_PMM.toReal r.val c.val = (toDualCert G allWits).Z_CompPMM J2 r c)
    (hMMM : ∀ r c : Fin (jsList G.n J2).length, Z_MMM.toReal r.val c.val = (toDualCert G allWits).Z_CompMMM J2 r c)
    (hPT_eq : ∀ i j, (toDualCert G allWits).P_X J2 par i j = PT_X.toReal i j)
    (hDPTR_all : ∀ J2p ∈ J2List G.n, ∀ rp cp : Fin (subList G.n J2p par).length,
      (toDualCert G allWits).Z_PTR J2p par rp cp - (toDualCert G allWits).Z_PTRComp J2p par rp cp =
      (G.w_dptr par (jIdxOf G.n J2p)).toReal rp.val cp.val) :
    let fs := factList (3 * G.n + 2)
    let js := jsList G.n J2
    let m := js.length
    let sub := subList G.n J2 par
    let eList := getRow0 G.e_p2_all (jIdxOf G.n J2)
    let eMin := listMinInt eList
    let shifts := (List.range m).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
    let Q := buildQIntRows fs G.n J2 js shifts
    let dInvList := js.map fun a => exactDInv fs (2 * a) G.n J2
    let p2NList := eList.map pow2Num
    let p2DList := eList.map pow2Den
    let wHatList := (List.range m).map fun ia => wHatQ fs G.n J2 (getNat0 js ia) (getInt0 eList ia)
    scaleListOpt d_w wHatList = some w_int →
    buildWklAllOpt fs G J2 js dInvList p2NList p2DList d_wkl (List.range m) = some wklRows →
    let U_cols := transposeInt m U_S23.rows
    let rScales : List ℤ :=
      (List.range m).map fun q => ((G.K : ℤ) * s12Int G.n (getNat0 js q) - 1) * getInt0 w_int q
    let A_cols : List (List ℤ) :=
      (List.range m).map fun q =>
        let rowQq := getRow0 Q q
        wklRows.map fun wrow =>
          wrow.foldl (fun acc pair => acc + pair.2 * getInt0 rowQq pair.1) (0 : ℤ)
    checkStationarityPar fs G J2 par js sub dInvList p2NList p2DList eMin wHatList W_M23 U_S23 Z_C1 Z_PMM Z_MMM W_ZX
      w_int rScales Q U_cols A_cols PT_X d_w d_wkl d_ptr d_g = true →
    (∀ i c : Fin sub.length, c.val < i.val → (toDualCert G allWits).P_X J2 par i.val c.val = 0) ∧
    (∀ i : Fin sub.length, (toDualCert G allWits).P_X J2 par i.val i.val ≠ 0) ∧
    IsSymDD sub.length ((toDualCert G allWits).congrZX J2 par) := by
  intro fs js m sub eList eMin shifts Q dInvList p2NList p2DList wHatList hscW hWkl U_cols rScales A_cols hchk
  set D := toDualCert G allWits
  set mp := sub.length
  unfold checkStationarityPar at hchk
  dsimp only at hchk
  by_cases hbad : (d_w == 0 || d_wkl == 0 || d_ptr == 0 || d_g == 0 || G.K == 0) = true
  · rw [if_pos hbad] at hchk; cases hchk
  rw [if_neg hbad] at hchk
  have hdw_pos : 0 < d_w := by
    by_contra h; apply hbad; have h0 : d_w = 0 := by omega
    simp [h0]
  have hdwkl_pos : 0 < d_wkl := by
    by_contra h; apply hbad; have h0 : d_wkl = 0 := by omega
    simp [h0]
  have hdptr_pos : 0 < d_ptr := by
    by_contra h; apply hbad; have h0 : d_ptr = 0 := by omega
    simp [h0]
  have hdg_pos : 0 < d_g := by
    by_contra h; apply hbad; have h0 : d_g = 0 := by omega
    simp [h0]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨hzxVal, hptVal⟩, hstat⟩, hdd⟩ := hchk
  rw [Bool.and_eq_true] at hptVal
  obtain ⟨hPT_cols, hPT_diag⟩ := hptVal
  rw [Bool.and_eq_true, List.all_eq_true] at hzxVal
  have hZX_len : ∀ ri < mp, (getRow0 W_ZX.rows ri).length = mp := by
    intro ri hri; have h := hzxVal.2 ri (List.mem_range.mpr hri); rw [Bool.and_eq_true] at h; simpa using h.1
  have hZX_sym : ∀ ri < mp, ∀ ci < mp, W_ZX.toReal ri ci = W_ZX.toReal ci ri := by
    intro ri hri ci hci
    have h := hzxVal.2 ri (List.mem_range.mpr hri)
    rw [Bool.and_eq_true, List.all_eq_true] at h
    have h2 := h.2 ci (List.mem_range.mpr hci)
    have hz : W_ZX.entryInt ri ci = W_ZX.entryInt ci ri := by simpa [SMat.entryInt, getMat0] using h2
    unfold SMat.toReal; rw [hz]
  -- Upper triangle stationarity `D.Z_X_def J2 par ri ci = W_ZX.toReal ri ci` for `ri ≤ ci`:
  rw [List.all_eq_true] at hstat
  have hZX_upper : ∀ ri ci : Fin mp, ri.val ≤ ci.val → D.Z_X_def J2 par ri ci = W_ZX.toReal ri.val ci.val := by
    intro ri ci hle
    have hrow := hstat ri.val (List.mem_range.mpr ri.isLt)
    rw [List.all_eq_true] at hrow
    have hcell := hrow (ci.val - ri.val) (List.mem_range.mpr (by omega))
    have hadd : ri.val + (ci.val - ri.val) = ci.val := by omega
    rw [hadd] at hcell
    set r := getNat0 sub ri.val
    set c := getNat0 sub ci.val
    have hr_lt : r < m := (subList_lt G.n J2 par ri).1
    have hc_lt : c < m := (subList_lt G.n J2 par ci).1
    set a := getNat0 js r
    set b := getNat0 js c
    have hwr_eq : (getQInt0 wHatList r).toReal = wHatR D.p2 G.n J2 r := by
      unfold wHatList; rw [getQInt0_map' _ (List.range m) r (by simp [hr_lt])]; simp
      exact (wHatQ_toReal G.n J2 hJ2 (getInt0 eList r) a (getNat0_jsList_mem G.n J2 r hr_lt)).1
    have hwc_eq : (getQInt0 wHatList c).toReal = wHatR D.p2 G.n J2 c := by
      unfold wHatList; rw [getQInt0_map' _ (List.range m) c (by simp [hc_lt])]; simp
      exact (wHatQ_toReal G.n J2 hJ2 (getInt0 eList c) b (getNat0_jsList_mem G.n J2 c hc_lt)).1
    -- Split the two `match sumToCommon` checks in `hcell`:
    cases hptr_sc : QInt.sumToCommon d_ptr _ with
    | none => rw [hptr_sc] at hcell; cases hcell
    | some ptrTot =>
      rw [hptr_sc] at hcell
      dsimp at hcell
      set gTerms : List QInt :=
        [if ri.val == ci.val then
           QInt.mkPos (((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 G.c_p a).num)
             (G.K * (getQInt0 wHatList r).den * (getQInt0 G.c_p a).den)
         else QInt.zero,
         QInt.mkPos (-((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 wHatList c).num * W_M23.entryInt r c * (getQInt0 G.u_Pi2 a).num)
           (2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 a).den),
         QInt.mkPos (-((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 wHatList c).num * W_M23.entryInt r c * (getQInt0 G.u_Pi2 b).num)
           (2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 b).den),
         QInt.mkPos (-((getQInt0 wHatList r).num * dotZip (getRow0 W_M23.rows r) (getRow0 U_cols c)))
           ((getQInt0 wHatList r).den * (2 * W_M23.den * U_S23.den)),
         QInt.mkPos (-((getQInt0 wHatList c).num * dotZip (getRow0 W_M23.rows c) (getRow0 U_cols r)))
           ((getQInt0 wHatList c).den * (2 * W_M23.den * U_S23.den)),
         QInt.mkPos (-(getInt0 w_int r * getInt0 rScales c * dotZip (getRow0 Q r) (getRow0 A_cols c) +
             getInt0 w_int c * getInt0 rScales r * dotZip (getRow0 Q c) (getRow0 A_cols r)) * ((pow2Num eMin : ℤ) ^ 4))
           (2 * (pow2Den eMin ^ 4) * d_wkl * G.K * d_w * d_w),
         QInt.mkPos (-Z_C1.entryInt ri.val ci.val) Z_C1.den,
         QInt.mkPos (Z_PMM.entryInt r c) Z_PMM.den,
         QInt.mkPos (-Z_MMM.entryInt r c) Z_MMM.den,
         QInt.mkPos ptrTot d_ptr,
         QInt.mkPos (W_ZX.entryInt ri.val ci.val) W_ZX.den]
      cases hg_sc : QInt.sumToCommon d_g gTerms with
      | none => rw [hg_sc] at hcell; cases hcell
      | some gTot =>
        rw [hg_sc] at hcell
        have hg0 : gTot = 0 := by
          cases gTot with
          | ofNat k => cases k with | zero => rfl | succ _ => cases hcell
          | negSucc _ => cases hcell
        subst hg0
        have hsum_g := QInt.sumToCommon_sound d_g hdg_pos gTerms 0 hg_sc
        unfold gTerms at hsum_g
        simp only [Int.cast_zero, zero_div, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum_g
        have hsum_ptr := QInt.sumToCommon_sound d_ptr hdptr_pos _ ptrTot hptr_sc
        -- Now prove each of the 6 `G_full` terms equals its `QInt` counterpart!
        have h1_diag : D.g_diag_cp J2 par ri ci =
            (if ri.val == ci.val then
              QInt.mkPos (((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 G.c_p a).num)
                (G.K * (getQInt0 wHatList r).den * (getQInt0 G.c_p a).den)
            else QInt.zero).toReal := by
          unfold SDP3DualCert.g_diag_cp
          by_cases hrc : ri = ci
          · subst hrc
            have hdn : 0 < G.K * (getQInt0 wHatList r).den * (getQInt0 G.c_p a).den :=
              Nat.mul_pos (Nat.mul_pos hK (QInt.den_pos _)) (QInt.den_pos _)
            simp only [beq_self_eq_true, ↓reduceIte]
            rw [QInt.mkPos_toReal _ _ hdn, ← hwr_eq]
            change ((J2 + 1 : ℕ) : ℝ) / (G.K : ℝ) * (getQInt0 wHatList r).toReal * (getQInt0 G.c_p a).toReal = _
            unfold QInt.toReal; push_cast
            have hk_ne : (G.K : ℝ) ≠ 0 := by positivity
            have hwr_ne := (getQInt0 wHatList r).den_cast_ne_zero
            have hcp_ne := (getQInt0 G.c_p a).den_cast_ne_zero
            field_simp [hk_ne, hwr_ne, hcp_ne]
          · have hne : (ri.val == ci.val) = false := beq_false_of_ne (fun h => hrc (Fin.ext h))
            simp only [hrc, hne, Bool.false_eq_true, ↓reduceIte, QInt.zero_toReal]
        have h2_pi2 : D.g_pi2 J2 par ri ci =
            (QInt.mkPos (-((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 wHatList c).num * W_M23.entryInt r c * (getQInt0 G.u_Pi2 a).num)
              (2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 a).den)).toReal +
            (QInt.mkPos (-((J2 : ℤ) + 1) * (getQInt0 wHatList r).num * (getQInt0 wHatList c).num * W_M23.entryInt r c * (getQInt0 G.u_Pi2 b).num)
              (2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 b).den)).toReal := by
          have hd1 : 0 < 2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 a).den := by
            repeat apply Nat.mul_pos
            · omega
            · exact QInt.den_pos _
            · exact QInt.den_pos _
            · exact W_M23.den_pos
            · exact QInt.den_pos _
          have hd2 : 0 < 2 * (getQInt0 wHatList r).den * (getQInt0 wHatList c).den * W_M23.den * (getQInt0 G.u_Pi2 b).den := by
            repeat apply Nat.mul_pos
            · omega
            · exact QInt.den_pos _
            · exact QInt.den_pos _
            · exact W_M23.den_pos
            · exact QInt.den_pos _
          rw [QInt.mkPos_toReal _ _ hd1, QInt.mkPos_toReal _ _ hd2]
          unfold SDP3DualCert.g_pi2
          dsimp only
          rw [← hwr_eq, ← hwc_eq, ← hM_val r hr_lt c hc_lt]
          change -(((J2 + 1 : ℕ) : ℝ) / 2) * (getQInt0 wHatList r).toReal * (getQInt0 wHatList c).toReal *
            W_M23.toReal r c * ((getQInt0 G.u_Pi2 a).toReal + (getQInt0 G.u_Pi2 b).toReal) = _
          unfold QInt.toReal SMat.toReal; push_cast
          have hwr_ne := (getQInt0 wHatList r).den_cast_ne_zero
          have hwc_ne := (getQInt0 wHatList c).den_cast_ne_zero
          have hwm_ne := W_M23.den_cast_ne_zero
          have hpa_ne := (getQInt0 G.u_Pi2 a).den_cast_ne_zero
          have hpb_ne := (getQInt0 G.u_Pi2 b).den_cast_ne_zero
          field_simp [hwr_ne, hwc_ne, hwm_ne, hpa_ne, hpb_ne]; ring
        have h3_s23 : D.g_s23 J2 par ri ci =
            (QInt.mkPos (-((getQInt0 wHatList r).num * dotZip (getRow0 W_M23.rows r) (getRow0 U_cols c)))
              ((getQInt0 wHatList r).den * (2 * W_M23.den * U_S23.den))).toReal +
            (QInt.mkPos (-((getQInt0 wHatList c).num * dotZip (getRow0 W_M23.rows c) (getRow0 U_cols r)))
              ((getQInt0 wHatList c).den * (2 * W_M23.den * U_S23.den))).toReal := by
          have hd1 : 0 < (getQInt0 wHatList r).den * (2 * W_M23.den * U_S23.den) :=
            Nat.mul_pos (QInt.den_pos _) (Nat.mul_pos (Nat.mul_pos (by omega) W_M23.den_pos) U_S23.den_pos)
          have hd2 : 0 < (getQInt0 wHatList c).den * (2 * W_M23.den * U_S23.den) :=
            Nat.mul_pos (QInt.den_pos _) (Nat.mul_pos (Nat.mul_pos (by omega) W_M23.den_pos) U_S23.den_pos)
          rw [QInt.mkPos_toReal _ _ hd1, QInt.mkPos_toReal _ _ hd2]
          unfold SDP3DualCert.g_s23
          dsimp only
          rw [← hwr_eq, ← hwc_eq,
              ← dotZip_MU_toReal D J2 W_M23 U_S23 hM_len hM_val hU_len hU_skew r c hr_lt hc_lt,
              ← dotZip_MU_toReal D J2 W_M23 U_S23 hM_len hM_val hU_len hU_skew c r hc_lt hr_lt]
          unfold QInt.toReal U_cols; push_cast
          have hwr_ne := (getQInt0 wHatList r).den_cast_ne_zero
          have hwc_ne := (getQInt0 wHatList c).den_cast_ne_zero
          have hwm_ne := W_M23.den_cast_ne_zero
          have hu_ne := U_S23.den_cast_ne_zero
          field_simp [hwr_ne, hwc_ne, hwm_ne, hu_ne]
          dsimp only [m, js]; ring
        have h4_kl3 : D.g_kl3 J2 par ri ci =
            (QInt.mkPos (-(getInt0 w_int r * getInt0 rScales c * dotZip (getRow0 Q r) (getRow0 A_cols c) +
                getInt0 w_int c * getInt0 rScales r * dotZip (getRow0 Q c) (getRow0 A_cols r)) * ((pow2Num eMin : ℤ) ^ 4))
              (2 * (pow2Den eMin ^ 4) * d_wkl * G.K * d_w * d_w)).toReal := by
          have hdkl : 0 < 2 * (pow2Den eMin ^ 4) * d_wkl * G.K * d_w * d_w := by
            have hpD := pow2Den_pos eMin
            repeat apply Nat.mul_pos
            · omega
            · positivity
            · exact hdwkl_pos
            · exact hK
            · exact hdw_pos
            · exact hdw_pos
          rw [QInt.mkPos_toReal _ _ hdkl]
          unfold SDP3DualCert.g_kl3
          dsimp only
          rw [← dotZip_KH_toReal G allWits hK J2 hJ2 heLen d_w d_wkl hdw_pos hdwkl_pos w_int wklRows hscW hWkl r hr_lt c hc_lt,
              ← dotZip_KH_toReal G allWits hK J2 hJ2 heLen d_w d_wkl hdw_pos hdwkl_pos w_int wklRows hscW hWkl c hc_lt r hr_lt]
          dsimp only [rScales, A_cols, Q, shifts, eMin, eList, m, js, fs]
          push_cast
          have hdn_ne : (pow2Den (listMinInt (getRow0 G.e_p2_all (jIdxOf G.n J2))) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow2Den_pos _))
          have hdw_ne : (d_w : ℝ) ≠ 0 := by positivity
          have hdwkl_ne : (d_wkl : ℝ) ≠ 0 := by positivity
          have hk_ne : (G.K : ℝ) ≠ 0 := by positivity
          field_simp [hdn_ne, hdw_ne, hdwkl_ne, hk_ne]
        have h5_loc : D.g_local_psd J2 par ri ci =
            (QInt.mkPos (-Z_C1.entryInt ri.val ci.val) Z_C1.den).toReal +
            (QInt.mkPos (Z_PMM.entryInt r c) Z_PMM.den).toReal +
            (QInt.mkPos (-Z_MMM.entryInt r c) Z_MMM.den).toReal := by
          unfold SDP3DualCert.g_local_psd
          dsimp only
          rw [dif_pos hr_lt, dif_pos hc_lt,
              QInt.mkPos_toReal _ _ Z_C1.den_pos, QInt.mkPos_toReal _ _ Z_PMM.den_pos, QInt.mkPos_toReal _ _ Z_MMM.den_pos,
              ← hC1 ri ci, ← hPMM ⟨r, hr_lt⟩ ⟨c, hc_lt⟩, ← hMMM ⟨r, hr_lt⟩ ⟨c, hc_lt⟩]
          unfold SMat.toReal; push_cast; ring
        have h6_ptr : D.g_ptr J2 par ri ci = (QInt.mkPos ptrTot d_ptr).toReal := by
          rw [QInt.mkPos_toReal ptrTot d_ptr hdptr_pos, ← hsum_ptr]
          unfold SDP3DualCert.g_ptr J2List
          dsimp only
          rw [List.length_map, List.length_range, List.map_map, List.map_map]
          congr 1; refine List.map_congr_left fun j2pIdx hj2p => ?_
          rw [List.mem_range] at hj2p
          have hJ2p_len : j2pIdx < (J2List G.n).length := by unfold J2List; rw [List.length_map, List.length_range]; exact hj2p
          obtain ⟨hJ2p_mem, hJ2p_idx, _, _⟩ := jIdxOf_of_idx G.n j2pIdx hJ2p_len
          dsimp only [Function.comp_def]
          set J2p := G.n % 2 + 2 * j2pIdx
          rw [posInJsFast_eq G.n J2p a hJ2p_mem, posInJsFast_eq G.n J2p b hJ2p_mem]
          cases hpa : posInJs G.n J2p a with
          | none => simp [QInt.zero_toReal]
          | some ia_p =>
            cases hpb : posInJs G.n J2p b with
            | none => simp [QInt.zero_toReal]
            | some ib_p =>
              dsimp only
              rw [posInSubFast_eq G.n J2p par ia_p hJ2p_mem hpar, posInSubFast_eq G.n J2p par ib_p hJ2p_mem hpar]
              cases hsr : posInSub G.n J2p par ia_p with
              | none => simp [QInt.zero_toReal]
              | some rp =>
                cases hsc : posInSub G.n J2p par ib_p with
                | none => simp [QInt.zero_toReal]
                | some cp =>
                  obtain ⟨hrp, _⟩ := (posInSub_some_iff G.n J2p par ia_p rp).mp hsr
                  obtain ⟨hcp, _⟩ := (posInSub_some_iff G.n J2p par ib_p cp).mp hsc
                  dsimp only
                  rw [dif_pos hrp, dif_pos hcp, hDPTR_all J2p hJ2p_mem ⟨rp, hrp⟩ ⟨cp, hcp⟩, hJ2p_idx]
                  by_cases hw0 : (G.w_dptr par j2pIdx).entryInt rp cp = 0
                  · simp only [hw0, beq_self_eq_true, ↓reduceIte, QInt.zero_toReal]
                    unfold SMat.toReal; simp [hw0]
                  · have hbf : ((G.w_dptr par j2pIdx).entryInt rp cp == 0) = false := beq_false_of_ne hw0
                    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                    have heL : eList.length = m := heLen
                    have hdInvA_eq : getNat0 dInvList r = exactDInv fs (2 * a) G.n J2 := by
                      unfold dInvList; rw [getNat0_map_nat _ js r hr_lt, ← getNat0_eq_elem_verify js r hr_lt]
                    have hdInvB_eq : getNat0 dInvList c = exactDInv fs (2 * b) G.n J2 := by
                      unfold dInvList; rw [getNat0_map_nat _ js c hc_lt, ← getNat0_eq_elem_verify js c hc_lt]
                    have hpNr_eq : getNat0 p2NList r = pow2Num (getInt0 eList r) := by
                      unfold p2NList; rw [getNat0_map_nat _ eList r (by omega), ← getInt0_eq_getElem eList r (by omega)]
                    have hpDr_eq : getNat0 p2DList r = pow2Den (getInt0 eList r) := by
                      unfold p2DList; rw [getNat0_map_nat _ eList r (by omega), ← getInt0_eq_getElem eList r (by omega)]
                    have hpNc_eq : getNat0 p2NList c = pow2Num (getInt0 eList c) := by
                      unfold p2NList; rw [getNat0_map_nat _ eList c (by omega), ← getInt0_eq_getElem eList c (by omega)]
                    have hpDc_eq : getNat0 p2DList c = pow2Den (getInt0 eList c) := by
                      unfold p2DList; rw [getNat0_map_nat _ eList c (by omega), ← getInt0_eq_getElem eList c (by omega)]
                    rw [hdInvA_eq, hdInvB_eq, hpNr_eq, hpDr_eq, hpNc_eq, hpDc_eq, coeffPTRQFast_eq]
                    have hd_ok : 0 < (coeffPTRQ fs G.n J2 J2p a b (getInt0 eList r) (getInt0 eList c)
                        (getInt0 (getRow0 G.e_p2_all j2pIdx) ia_p) (getInt0 (getRow0 G.e_p2_all j2pIdx) ib_p)).den *
                        (G.w_dptr par j2pIdx).den :=
                      Nat.mul_pos (QInt.den_pos _) (SMat.den_pos _)
                    rw [QInt.mkPos_toReal _ _ hd_ok]
                    have hcptr := coeffPTRQ_toReal G.n J2 J2p r c hJ2 hr_lt hc_lt
                      (getInt0 eList r) (getInt0 eList c)
                      (getInt0 (getRow0 G.e_p2_all j2pIdx) ia_p) (getInt0 (getRow0 G.e_p2_all j2pIdx) ib_p)
                    have hc_eq : coeffPTRR D.p2 G.n J2 J2p r c ia_p ib_p =
                        (coeffPTRQ fs G.n J2 J2p a b (getInt0 eList r) (getInt0 eList c)
                          (getInt0 (getRow0 G.e_p2_all j2pIdx) ia_p) (getInt0 (getRow0 G.e_p2_all j2pIdx) ib_p)).toReal := by
                      rw [hcptr]; unfold coeffPTRR
                      dsimp only [D, toDualCert]; rw [hJ2p_idx]
                    rw [hc_eq]
                    unfold QInt.toReal SMat.toReal; push_cast
                    have hcp_ne := (coeffPTRQ fs G.n J2 J2p a b (getInt0 eList r) (getInt0 eList c)
                      (getInt0 (getRow0 G.e_p2_all j2pIdx) ia_p) (getInt0 (getRow0 G.e_p2_all j2pIdx) ib_p)).den_cast_ne_zero
                    have hwd_ne := (G.w_dptr par j2pIdx).den_cast_ne_zero
                    field_simp [hcp_ne, hwd_ne]
        have h7_zx : W_ZX.toReal ri.val ci.val = (QInt.mkPos (W_ZX.entryInt ri.val ci.val) W_ZX.den).toReal := by
          rw [QInt.mkPos_toReal _ _ W_ZX.den_pos]; rfl
        unfold SDP3DualCert.Z_X_def SDP3DualCert.G_full
        linarith
  have hZX_all : ∀ ri ci : Fin mp, D.Z_X_def J2 par ri ci = W_ZX.toReal ri.val ci.val := by
    intro ri ci
    by_cases hle : ri.val ≤ ci.val
    · exact hZX_upper ri ci hle
    · rw [Z_X_def_symm D J2 par ri ci, hZX_upper ci ri (by omega), hZX_sym ci.val ci.isLt ri.val ri.isLt]
  refine ⟨?_, ?_, ?_⟩
  · intro i c hlt; rw [hPT_eq]; exact PT_X.toReal_upperTri i.val c.val hlt
  · intro i; rw [hPT_eq]; exact UTMat.diagNonzero_sound mp PT_X hPT_diag i
  · have hDD_R := UTMat.congrSymDD_sound mp PT_X W_ZX hPT_cols hZX_len hdd
    have heq : (D.congrZX J2 par) = (fun a b => ∑ r : Fin mp, ∑ c : Fin mp, PT_X.toReal r.val a.val * W_ZX.toReal r.val c.val * PT_X.toReal c.val b.val) := by
      funext a b; unfold SDP3DualCert.congrZX
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hPT_eq, hPT_eq, hZX_all r c]
    rw [heq]; exact hDD_R

private lemma parseVRows_sound (n d K : ℕ) (vl : List (LPGeKind × QInt))
    (vRows : List (List QR × QR × QInt))
    (hp : parseVRows n d K (lamTable n) vl = some vRows) :
    (∀ item ∈ vl, (lpGeConstraint n d K item.1).isSome = true ∧ 0 ≤ item.2.toReal) ∧
    (∀ a : Fin (n + 1),
      ((vRows.map fun (row, _, vq) => vq.mul (qrToQInt (getQR row a.val))).map QInt.toReal).sum =
      (vl.map fun (k, vq) => match lpGeConstraint n d K k with | some (row, _) => vq.toReal * (row a).toReal | none => 0).sum) ∧
    (((vRows.map fun (_, c, vq) => vq.mul (qrToQInt c)).map QInt.toReal).sum =
      (vl.map fun (k, vq) => match lpGeConstraint n d K k with | some (_, c) => vq.toReal * c.toReal | none => 0).sum) := by
  induction vl generalizing vRows with
  | nil =>
    simp only [parseVRows, Option.some.injEq] at hp
    subst hp; exact ⟨(fun _ h => by cases h), (fun _ => rfl), rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, vq⟩
    unfold parseVRows at hp
    by_cases hge : QInt.ge0Bool vq = false
    · simp [hge] at hp
    have hge_t : QInt.ge0Bool vq = true := by cases h : QInt.ge0Bool vq <;> simp_all
    simp only [hge_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
    have hsp := lpGeRowFast_spec n d K k
    cases hf : lpGeRowFast n d K (lamTable n) k with
    | none => rw [hf] at hp; cases hp
    | some rc =>
      rcases rc with ⟨rowF, cF⟩
      rw [hf] at hp hsp
      cases hc : lpGeConstraint n d K k with
      | none => rw [hc] at hsp; exact False.elim hsp
      | some rc' =>
        rcases rc' with ⟨row, c⟩
        rw [hc] at hsp
        cases hrest : parseVRows n d K (lamTable n) tl with
        | none => rw [hrest] at hp; cases hp
        | some acc =>
          rw [hrest] at hp
          have hv : vRows = (rowF, cF, vq) :: acc := (Option.some.inj hp).symm
          subst hv
          obtain ⟨h1, h2, h3⟩ := ih acc hrest
          refine ⟨?_, ?_, ?_⟩
          · intro item hmem
            rcases List.mem_cons.mp hmem with rfl | htl
            · exact ⟨by simp [hc], QInt.ge0Bool_sound vq hge_t⟩
            · exact h1 item htl
          · intro a
            simp only [List.map_cons, List.sum_cons, hc, QInt.mul_toReal, qrToQInt_toReal, h2 a, hsp.2.2 a]
          · simp only [List.map_cons, List.sum_cons, hc, QInt.mul_toReal, qrToQInt_toReal, h3, hsp.2.1]

private lemma checkSDP3Global_sound (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (hGlob : checkSDP3Global G = true)
    (hDCP_all : ∀ J2 ∈ J2List G.n, ∀ a : ℕ,
      (toDualCert G allWits).delta_c_p J2 a =
        match posInJs G.n J2 a with
        | some ia => (getQInt0 (getListQInt0 G.w_dcp_all (jIdxOf G.n J2)) ia).toReal
        | none => 0)
    (hDObj_all : ∀ J2 ∈ J2List G.n,
      (toDualCert G allWits).delta_obj J2 = (getQInt0 G.w_dobj_all (jIdxOf G.n J2)).toReal) :
    let D := toDualCert G allWits
    0 < G.K ∧
    (∀ item ∈ D.vList, (lpGeConstraint G.n G.d G.K item.1).isSome = true ∧ 0 ≤ item.2) ∧
    (∀ a : Fin (G.n + 1), D.c_p a.val = D.c_p_base a + ((J2List G.n).map fun J2 => D.delta_c_p J2 a.val).sum) ∧
    (D.obj_base + ((J2List G.n).map fun J2 => D.delta_obj J2).sum < 0) := by
  intro D
  unfold checkSDP3Global at hGlob
  dsimp only at hGlob
  by_cases hbad : (G.K == 0 || G.obj_den == 0) = true
  · rw [if_pos hbad] at hGlob; cases hGlob
  rw [if_neg hbad] at hGlob
  have hK_pos : 0 < G.K := by
    by_contra h; apply hbad; have h0 : G.K = 0 := by omega
    simp [h0]
  have hobj_pos : 0 < G.obj_den := by
    by_contra h; apply hbad; have h0 : G.obj_den = 0 := by omega
    simp [h0]
  cases hpv : parseVRows G.n G.d G.K (lamTable G.n) G.vList with
  | none => rw [hpv] at hGlob; cases hGlob
  | some vRows =>
    rw [hpv] at hGlob
    dsimp only at hGlob
    rw [Bool.and_eq_true] at hGlob
    obtain ⟨hcpOk, hobjOk⟩ := hGlob
    rw [List.all_eq_true] at hcpOk
    obtain ⟨hv_raw, hvRows_cp_raw, hvRows_obj_raw⟩ := parseVRows_sound G.n G.d G.K G.vList vRows hpv
    have hv_sound : ∀ item ∈ D.vList, (lpGeConstraint G.n G.d G.K item.1).isSome = true ∧ 0 ≤ item.2 := by
      intro item hmem
      dsimp only [D, toDualCert] at hmem
      rw [List.mem_map] at hmem
      obtain ⟨⟨k, vq⟩, hkv_mem, rfl⟩ := hmem
      exact hv_raw (k, vq) hkv_mem
    have hvRows_cp : ∀ a : Fin (G.n + 1),
        ((vRows.map fun (row, _, vq) => vq.mul (qrToQInt (getQR row a.val))).map QInt.toReal).sum =
        (D.vList.map fun (k, vval) => match lpGeConstraint G.n G.d G.K k with | some (row, _) => vval * (row a).toReal | none => 0).sum := by
      intro a
      rw [hvRows_cp_raw a]
      dsimp only [D, toDualCert]; rw [List.map_map]
      congr 1; refine List.map_congr_left fun x _ => ?_
      rcases x with ⟨k, vq⟩; dsimp only [Function.comp_def]
      cases lpGeConstraint G.n G.d G.K k with | none => rfl | some rc => rcases rc with ⟨_, _⟩; rfl
    have hvRows_obj :
        ((vRows.map fun (_, c, vq) => vq.mul (qrToQInt c)).map QInt.toReal).sum =
        (D.vList.map fun (k, vval) => match lpGeConstraint G.n G.d G.K k with | some (_, c) => vval * c.toReal | none => 0).sum := by
      rw [hvRows_obj_raw]
      dsimp only [D, toDualCert]; rw [List.map_map]
      congr 1; refine List.map_congr_left fun x _ => ?_
      rcases x with ⟨k, vq⟩; dsimp only [Function.comp_def]
      cases lpGeConstraint G.n G.d G.K k with | none => rfl | some rc => rcases rc with ⟨_, _⟩; rfl
    -- 2. c_p check:
    have hcp_sound : ∀ a : Fin (G.n + 1),
        D.c_p a.val = D.c_p_base a + ((J2List G.n).map fun J2 => D.delta_c_p J2 a.val).sum := by
      intro a
      have ha := hcpOk a.val (List.mem_range.mpr a.isLt)
      set da := getNat0 G.cp_den a.val
      by_cases hda0 : da = 0
      · simp [hda0] at ha
      have hda_pos : 0 < da := by omega
      have hbeq0 : (da == 0) = false := beq_false_of_ne hda0
      simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at ha
      cases hs : QInt.sumToCommon da _ with
      | none => rw [hs] at ha; cases ha
      | some tot =>
        rw [hs] at ha
        have heq := QInt.eqBool_sound _ _ ha
        rw [QInt.mkPos_toReal tot da hda_pos] at heq
        have hsum := QInt.sumToCommon_sound da hda_pos _ tot hs
        have hkl2_eq : (((List.range (min G.d (G.n + 1))).map fun L =>
            ((getQInt0 G.u_KL2 L).mul (qrToQInt (qMul (qSub (qMul (ofNat G.K) (swapSign G.n a.val)) qOne)
              (getQR (getQRRow (lamTable G.n) L) a.val)))).neg).map QInt.toReal).sum =
            -(∑ L : Fin (min G.d (G.n + 1)),
              D.u_KL2 L.val * (qMul (qSub (qMul (ofNat G.K) (swapSign G.n a.val)) qOne) (lam2 G.n L.val a.val)).toReal) := by
          rw [List.map_map, list_map_range_sum', ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun L _ => ?_
          dsimp only [Function.comp_def]
          rw [QInt.neg_toReal, QInt.mul_toReal, qrToQInt_toReal, qMul_toReal, qMul_toReal,
              lamTable_toReal G.n L.val a.val (by omega) (by omega)]
          rfl
        have hdcp_eq : (((List.range (J2List G.n).length).map fun jIdx =>
            match posInJsFast G.n (G.n % 2 + 2 * jIdx) a.val with
            | some ia => getQInt0 (getListQInt0 G.w_dcp_all jIdx) ia
            | none => QInt.zero).map QInt.toReal).sum =
            ((J2List G.n).map fun J2 => D.delta_c_p J2 a.val).sum := by
          unfold J2List
          rw [List.length_map, List.length_range, List.map_map, List.map_map]
          congr 1; refine List.map_congr_left fun jIdx hj => ?_
          rw [List.mem_range] at hj
          have hlen : jIdx < (J2List G.n).length := by unfold J2List; rw [List.length_map, List.length_range]; exact hj
          obtain ⟨hJ2_mem, hJ2_idx, _, _⟩ := jIdxOf_of_idx G.n jIdx hlen
          dsimp only [Function.comp_def]
          rw [posInJsFast_eq G.n (G.n % 2 + 2 * jIdx) a.val hJ2_mem, hDCP_all _ hJ2_mem a.val, hJ2_idx]
          cases posInJs G.n (G.n % 2 + 2 * jIdx) a.val <;> simp [QInt.zero_toReal]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                   QInt.neg_toReal, QInt.mul_toReal, qrToQInt_toReal] at hsum
        rw [hkl2_eq, hvRows_cp a, hdcp_eq] at hsum
        have hcp_eq : D.c_p_base a + ((J2List G.n).map fun J2 => D.delta_c_p J2 a.val).sum = (tot : ℝ) / (da : ℝ) := by
          rw [← hsum]
          have h1 : D.c_p_base a = -G.u_trace.toReal - G.u_swap.toReal * (swapSign G.n a.val).toReal -
              (∑ L : Fin (min G.d (G.n + 1)), D.u_KL2 L.val * (qMul (qSub (qMul (ofNat G.K) (swapSign G.n a.val)) qOne) (lam2 G.n L.val a.val)).toReal) +
              (getQInt0 G.u_Pi2 a.val).toReal +
              (D.vList.map fun (k, vval) => match lpGeConstraint G.n G.d G.K k with | some (row, _) => vval * (row a).toReal | none => 0).sum := by
            unfold SDP3DualCert.c_p_base
            congr 2; refine List.map_congr_left fun x _ => ?_
            rcases x with ⟨k, vval⟩
            cases h : lpGeConstraint G.n G.d G.K k with
            | none => simp [h]
            | some rc => rcases rc with ⟨_, _⟩; simp [h]
          rw [h1]; ring
        exact heq.symm.trans hcp_eq.symm
    -- 3. Objective < 0 check:
    have hobj_sound : D.obj_base + ((J2List G.n).map fun J2 => D.delta_obj J2).sum < 0 := by
      cases hs : QInt.sumToCommon G.obj_den _ with
      | none => rw [hs] at hobjOk; cases hobjOk
      | some tot =>
        rw [hs] at hobjOk
        have htot_lt : tot < 0 := of_decide_eq_true hobjOk
        have htotR : (tot : ℝ) / (G.obj_den : ℝ) < 0 :=
          div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr htot_lt) (Nat.cast_pos.mpr hobj_pos)
        have hsum := QInt.sumToCommon_sound G.obj_den hobj_pos _ tot hs
        have hdobj_eq : (((List.range (J2List G.n).length).map fun jIdx => getQInt0 G.w_dobj_all jIdx).map QInt.toReal).sum =
            ((J2List G.n).map fun J2 => D.delta_obj J2).sum := by
          unfold J2List
          rw [List.length_map, List.length_range, List.map_map, List.map_map]
          congr 1; refine List.map_congr_left fun jIdx hj => ?_
          rw [List.mem_range] at hj
          have hlen : jIdx < (J2List G.n).length := by unfold J2List; rw [List.length_map, List.length_range]; exact hj
          obtain ⟨hJ2_mem, hJ2_idx, _, _⟩ := jIdxOf_of_idx G.n jIdx hlen
          dsimp only [Function.comp_def]
          rw [hDObj_all _ hJ2_mem, hJ2_idx]
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                   QInt.mul_toReal, QInt.ofNat_toReal] at hsum
        rw [hvRows_obj, hdobj_eq] at hsum
        have hobj_eq : D.obj_base + ((J2List G.n).map fun J2 => D.delta_obj J2).sum = (tot : ℝ) / (G.obj_den : ℝ) := by
          rw [← hsum]
          have h1 : D.obj_base = G.u_trace.toReal * ((G.K * G.K : ℕ) : ℝ) + G.u_swap.toReal * (G.K : ℝ) +
              (D.vList.map fun (k, vval) => match lpGeConstraint G.n G.d G.K k with | some (_, c) => vval * c.toReal | none => 0).sum := by
            unfold SDP3DualCert.obj_base
            congr 2; refine List.map_congr_left fun x _ => ?_
            rcases x with ⟨k, vval⟩
            cases h : lpGeConstraint G.n G.d G.K k with
            | none => simp [h]
            | some rc => rcases rc with ⟨_, _⟩; simp [h]
          rw [h1]
        exact lt_of_eq_of_lt hobj_eq htotR
    exact ⟨hK_pos, hv_sound, hcp_sound, hobj_sound⟩

-- ============================================================
-- 6. Master Sharded Theorem (`sdp3_infeasible_of_shards`)
-- ============================================================

/-- Checks a contiguous shard `[startIdx .. startIdx + wits.length - 1]` of `J2` witnesses. -/
def checkShard (G : SDP3GlobalData) (startIdx : ℕ) (wits : List SDP3J2Witness) : Bool :=
  (List.range wits.length).all fun k =>
    checkJ2Witness G (startIdx + k) (getWit0 wits k)

lemma checkShard_nil (G : SDP3GlobalData) (startIdx : ℕ) :
    checkShard G startIdx [] = true := rfl

lemma checkShard_cons (G : SDP3GlobalData) (startIdx : ℕ) (w : SDP3J2Witness) (ws : List SDP3J2Witness)
    (hw : checkJ2Witness G startIdx w = true)
    (hws : checkShard G (startIdx + 1) ws = true) :
    checkShard G startIdx (w :: ws) = true := by
  unfold checkShard at hws ⊢
  rw [List.all_eq_true] at hws ⊢
  intro k hk
  rw [List.mem_range, List.length_cons] at hk
  cases k with
  | zero => simpa [getWit0] using hw
  | succ k =>
    have h := hws k (List.mem_range.mpr (by omega))
    have hidx : startIdx + 1 + k = startIdx + (k + 1) := by omega
    rw [hidx] at h
    simpa [getWit0] using h

lemma checkShard_sound (G : SDP3GlobalData) (startIdx : ℕ) (wits : List SDP3J2Witness)
    (h : checkShard G startIdx wits = true) :
    ∀ k < wits.length, checkJ2Witness G (startIdx + k) (getWit0 wits k) = true := by
  intro k hk
  unfold checkShard at h
  rw [List.all_eq_true] at h
  exact h k (List.mem_range.mpr hk)

lemma getWit0_append_left (a b : List SDP3J2Witness) (k : ℕ) (hk : k < a.length) :
    getWit0 (a ++ b) k = getWit0 a k := by
  induction a generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.cons_append, getWit0]; exact ih k (by simp at hk; omega)

lemma getWit0_append_right (a b : List SDP3J2Witness) (k : ℕ) (hk : a.length ≤ k) :
    getWit0 (a ++ b) k = getWit0 b (k - a.length) := by
  induction a generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.cons_append, getWit0, List.length_cons]
      have hsub : k + 1 - (xs.length + 1) = k - xs.length := by omega
      rw [hsub]; exact ih k (by simp at hk; omega)

/-- Combines two adjacent verified shards into a larger verified range. -/
lemma checkShard_append (G : SDP3GlobalData) (startIdx : ℕ) (a b : List SDP3J2Witness)
    (ha : checkShard G startIdx a = true)
    (hb : checkShard G (startIdx + a.length) b = true) :
    checkShard G startIdx (a ++ b) = true := by
  unfold checkShard
  rw [List.all_eq_true]
  intro k hk
  rw [List.mem_range, List.length_append] at hk
  by_cases hlt : k < a.length
  · rw [getWit0_append_left a b k hlt]
    exact checkShard_sound G startIdx a ha k hlt
  · rw [getWit0_append_right a b k (by omega)]
    have h := checkShard_sound G (startIdx + a.length) b hb (k - a.length) (by omega)
    have hidx : startIdx + a.length + (k - a.length) = startIdx + k := by omega
    rw [hidx] at h
    exact h

/-- MASTER PURE-KERNEL SHARDED INFEASIBILITY THEOREM:
    Given global check `checkSDP3Global G = true` and full shard coverage `checkShard G 0 allWits = true`
    with `allWits.length = (J2List G.n).length`, proves `¬ SDP3Feasible G.n G.d G.K`! -/
theorem sdp3_infeasible_of_shards (G : SDP3GlobalData) (allWits : List SDP3J2Witness)
    (hGlob : checkSDP3Global G = true)
    (hLen : allWits.length = (J2List G.n).length)
    (hShards : checkShard G 0 allWits = true) :
    ¬ SDP3Feasible G.n G.d G.K := by
  set D := toDualCert G allWits
  have hEach : ∀ J2 ∈ J2List G.n, checkJ2Witness G (jIdxOf G.n J2) (getWit0 allWits (jIdxOf G.n J2)) = true := by
    intro J2 hJ2
    obtain ⟨hidx, _, _, _⟩ := jIdxOf_spec G.n J2 hJ2
    have h := checkShard_sound G 0 allWits hShards (jIdxOf G.n J2) (by omega)
    simpa using h
  -- Pass 1: Extract per-`J2` properties independent of other `J2p` (`W_D_PTR`, `delta_c_p`, `delta_obj`):
  have hPass1 : ∀ J2 ∈ J2List G.n,
      (∀ par ∈ ([0, 1] : List ℕ), ∀ rp cp : Fin (subList G.n J2 par).length,
        D.Z_PTR J2 par rp cp - D.Z_PTRComp J2 par rp cp = (G.w_dptr par (jIdxOf G.n J2)).toReal rp.val cp.val) ∧
      (∀ a : ℕ, D.delta_c_p J2 a =
        match posInJs G.n J2 a with
        | some ia => (getQInt0 (getListQInt0 G.w_dcp_all (jIdxOf G.n J2)) ia).toReal
        | none => 0) ∧
      (D.delta_obj J2 = (getQInt0 G.w_dobj_all (jIdxOf G.n J2)).toReal) := by
    intro J2 hJ2
    obtain ⟨hidx, hJ2_eq, _, _⟩ := jIdxOf_spec G.n J2 hJ2
    have hw := hEach J2 hJ2
    set W := getWit0 allWits (jIdxOf G.n J2)
    unfold checkJ2Witness at hw
    dsimp only at hw
    rw [hJ2_eq, ← jsList_eq_fast G.n J2 hJ2,
        ← subList_eq_fast G.n J2 0 hJ2 (Or.inl rfl),
        ← subList_eq_fast G.n J2 1 hJ2 (Or.inr rfl)] at hw
    set js := jsList G.n J2
    set m := js.length
    set sub0 := subList G.n J2 0
    set sub1 := subList G.n J2 1
    set eList := getRow0 G.e_p2_all (jIdxOf G.n J2)
    by_cases he : (eList.length != m || G.K == 0) = true
    · rw [if_pos he] at hw; cases hw
    rw [if_neg he] at hw
    have heLen : eList.length = m := by
      by_contra hne; have : (eList.length != m) = true := by simpa using hne
      simp [this] at he
    set validUTs :=
      UTMat.validCols sub0.length W.RT_Comp1_0 && UTMat.validCols sub1.length W.RT_Comp1_1 &&
      UTMat.validCols m W.RT_CompPMM && UTMat.validCols m W.RT_CompMMM &&
      UTMat.validCols sub0.length W.RT_PTR_0 && UTMat.validCols sub1.length W.RT_PTR_1 &&
      UTMat.validCols sub0.length W.RT_PTRComp_0 && UTMat.validCols sub1.length W.RT_PTRComp_1
    by_cases hvUT : validUTs = false
    · simp [hvUT] at hw
    have hvUT_t : validUTs = true := by cases hv : validUTs <;> simp_all
    simp only [hvUT_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    unfold validUTs at hvUT_t
    simp only [Bool.and_eq_true] at hvUT_t
    obtain ⟨⟨⟨⟨⟨⟨⟨hVC1_0, hVC1_1⟩, hVPMM⟩, hVMMM⟩, hVPTR0⟩, hVPTR1⟩, hVPTRC0⟩, hVPTRC1⟩ := hvUT_t
    set midOk :=
      checkM23 m (listMinInt eList) W.d_ws
        (scaleListOpt W.d_ws ((List.range m).map fun ic =>
          let a := getNat0 js ic
          let wq := getQInt0 ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia)) ic
          QInt.mkPos (wq.num * s12Int G.n a) wq.den))
        (buildQIntRows (factList (3 * G.n + 2)) G.n J2 js ((List.range m).map fun ia => ((2 ^ (getInt0 eList ia - listMinInt eList).toNat : ℕ) : ℤ))) W.W_M23 &&
      checkDiffSMat sub0.length (UTMat.gramSMat sub0.length W.RT_PTR_0) (UTMat.gramSMat sub0.length W.RT_PTRComp_0) (G.w_dptr 0 (jIdxOf G.n J2)) &&
      checkDiffSMat sub1.length (UTMat.gramSMat sub1.length W.RT_PTR_1) (UTMat.gramSMat sub1.length W.RT_PTRComp_1) (G.w_dptr 1 (jIdxOf G.n J2)) &&
      checkDeltaObj G.n G.K m ((List.range m).map fun ia => wHatInvQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        (UTMat.gramSMat m W.RT_CompPMM) (UTMat.gramSMat m W.RT_CompMMM) W.d_dobj (getQInt0 G.w_dobj_all (jIdxOf G.n J2)) &&
      checkDeltaCP G.n J2 js
        ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        ((List.range m).map fun ia => wHatInvQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        (UTMat.gramSMat sub0.length W.RT_Comp1_0) (UTMat.gramSMat sub1.length W.RT_Comp1_1)
        (UTMat.gramSMat m W.RT_CompPMM) (UTMat.gramSMat m W.RT_CompMMM)
        (UTMat.gramSMat sub0.length W.RT_PTRComp_0) (UTMat.gramSMat sub1.length W.RT_PTRComp_1)
        W.W_M23 W.d_TM W.d_dcp (getListQInt0 G.w_dcp_all (jIdxOf G.n J2)) &&
      checkSkewSMat m W.U_S23
    by_cases hmid : midOk = false
    · simp [midOk, hmid] at hw
    have hmid_t : midOk = true := by cases hm : midOk <;> simp_all
    unfold midOk at hmid_t
    simp only [Bool.and_eq_true] at hmid_t
    obtain ⟨⟨⟨⟨⟨hM23_b, hDPTR0_b⟩, hDPTR1_b⟩, hDObj_b⟩, hDCP_b⟩, _⟩ := hmid_t
    -- Gram equalities:
    have hGC1_0 : ∀ r c : Fin sub0.length, (UTMat.gramSMat sub0.length W.RT_Comp1_0).toReal r.val c.val = D.Z_Comp1 J2 0 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVC1_0 r c]; rfl
    have hGC1_1 : ∀ r c : Fin sub1.length, (UTMat.gramSMat sub1.length W.RT_Comp1_1).toReal r.val c.val = D.Z_Comp1 J2 1 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVC1_1 r c]; rfl
    have hGPMM : ∀ r c : Fin m, (UTMat.gramSMat m W.RT_CompPMM).toReal r.val c.val = D.Z_CompPMM J2 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVPMM r c]; rfl
    have hGMMM : ∀ r c : Fin m, (UTMat.gramSMat m W.RT_CompMMM).toReal r.val c.val = D.Z_CompMMM J2 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVMMM r c]; rfl
    have hGPTR0 : ∀ r c : Fin sub0.length, (UTMat.gramSMat sub0.length W.RT_PTR_0).toReal r.val c.val = D.Z_PTR J2 0 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVPTR0 r c]; rfl
    have hGPTR1 : ∀ r c : Fin sub1.length, (UTMat.gramSMat sub1.length W.RT_PTR_1).toReal r.val c.val = D.Z_PTR J2 1 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVPTR1 r c]; rfl
    have hGPTRC0 : ∀ r c : Fin sub0.length, (UTMat.gramSMat sub0.length W.RT_PTRComp_0).toReal r.val c.val = D.Z_PTRComp J2 0 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVPTRC0 r c]; rfl
    have hGPTRC1 : ∀ r c : Fin sub1.length, (UTMat.gramSMat sub1.length W.RT_PTRComp_1).toReal r.val c.val = D.Z_PTRComp J2 1 r c := fun r c => by
      rw [UTMat.gramSMat_toReal _ _ hVPTRC1 r c]; rfl
    -- Align wsQs in `hM23_b` with `checkM23_sound`:
    have hwsQs_eq : ((List.range m).map fun ic =>
        let a := getNat0 js ic
        let wq := getQInt0 ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia)) ic
        QInt.mkPos (wq.num * s12Int G.n a) wq.den) =
        ((List.range m).map fun ic =>
        let a := getNat0 js ic
        let wq := wHatQ (factList (3 * G.n + 2)) G.n J2 a (getInt0 eList ic)
        QInt.mkPos (wq.num * s12Int G.n a) wq.den) := by
      refine List.map_congr_left fun ic hic => ?_
      rw [List.mem_range] at hic
      rw [getQInt0_map' _ (List.range m) ic (by simp [hic])]; simp
    rw [hwsQs_eq] at hM23_b
    obtain ⟨hWM_rows, hWM_len, hWM_val⟩ := checkM23_sound G.n J2 hJ2 eList heLen D.p2 (fun _ _ => rfl) W.d_ws W.W_M23 hM23_b
    refine ⟨?_, ?_, ?_⟩
    · intro par hparM rp cp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hparM
      rcases hparM with rfl | rfl
      · rw [← hGPTR0 rp cp, ← hGPTRC0 rp cp]
        exact checkDiffSMat_sound sub0.length _ _ _ hDPTR0_b rp.val rp.isLt cp.val cp.isLt
      · rw [← hGPTR1 rp cp, ← hGPTRC1 rp cp]
        exact checkDiffSMat_sound sub1.length _ _ _ hDPTR1_b rp.val rp.isLt cp.val cp.isLt
    · exact checkDeltaCP_sound D J2 hJ2 eList (fun _ _ => rfl) _ _ _ _ _ _ W.W_M23
        (fun r => hGC1_0 r r) (fun r => hGC1_1 r r) (fun r => hGPTRC0 r r) (fun r => hGPTRC1 r r)
        hGPMM hGMMM hWM_rows
        (fun r c => (hWM_val r.val r.isLt c.val c.isLt).symm) W.d_TM W.d_dcp _ hDCP_b
    · exact checkDeltaObj_sound D J2 hJ2 eList (fun _ _ => rfl) _ _
        (fun r => hGPMM r r) (fun r => hGMMM r r) W.d_dobj _ hDObj_b
  -- Global check:
  obtain ⟨hK_pos, hv_sound, hcp_sound, hobj_sound⟩ :=
    checkSDP3Global_sound G allWits hGlob (fun J2 hJ2 => (hPass1 J2 hJ2).2.1) (fun J2 hJ2 => (hPass1 J2 hJ2).2.2)
  -- Pass 2: Extract `hP_tri`, `hP_diag`, `hZX_DD` for every `(J2, par)` using `hPass1`'s global `W_D_PTR` equality!
  have hPass2 : ∀ J2 ∈ J2List G.n, ∀ par ∈ ([0, 1] : List ℕ),
      (∀ i c : Fin (subList G.n J2 par).length, c.val < i.val → D.P_X J2 par i.val c.val = 0) ∧
      (∀ i : Fin (subList G.n J2 par).length, D.P_X J2 par i.val i.val ≠ 0) ∧
      IsSymDD (subList G.n J2 par).length (D.congrZX J2 par) := by
    intro J2 hJ2 par hparM
    obtain ⟨hidx, hJ2_eq, _, _⟩ := jIdxOf_spec G.n J2 hJ2
    have hw := hEach J2 hJ2
    set W := getWit0 allWits (jIdxOf G.n J2)
    unfold checkJ2Witness at hw
    dsimp only at hw
    rw [hJ2_eq, ← jsList_eq_fast G.n J2 hJ2,
        ← subList_eq_fast G.n J2 0 hJ2 (Or.inl rfl),
        ← subList_eq_fast G.n J2 1 hJ2 (Or.inr rfl)] at hw
    set js := jsList G.n J2
    set m := js.length
    set sub0 := subList G.n J2 0
    set sub1 := subList G.n J2 1
    set eList := getRow0 G.e_p2_all (jIdxOf G.n J2)
    by_cases he : (eList.length != m || G.K == 0) = true
    · rw [if_pos he] at hw; cases hw
    rw [if_neg he] at hw
    have heLen : eList.length = m := by
      by_contra hne; have : (eList.length != m) = true := by simpa using hne
      simp [this] at he
    set validUTs :=
      UTMat.validCols sub0.length W.RT_Comp1_0 && UTMat.validCols sub1.length W.RT_Comp1_1 &&
      UTMat.validCols m W.RT_CompPMM && UTMat.validCols m W.RT_CompMMM &&
      UTMat.validCols sub0.length W.RT_PTR_0 && UTMat.validCols sub1.length W.RT_PTR_1 &&
      UTMat.validCols sub0.length W.RT_PTRComp_0 && UTMat.validCols sub1.length W.RT_PTRComp_1
    by_cases hvUT : validUTs = false
    · simp [hvUT] at hw
    have hvUT_t : validUTs = true := by cases hv : validUTs <;> simp_all
    simp only [hvUT_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    unfold validUTs at hvUT_t; simp only [Bool.and_eq_true] at hvUT_t
    obtain ⟨⟨⟨⟨⟨⟨⟨hVC1_0, hVC1_1⟩, hVPMM⟩, hVMMM⟩, _⟩, _⟩, _⟩, _⟩ := hvUT_t
    -- Split mid checks:
    set midOk :=
      checkM23 m (listMinInt eList) W.d_ws
        (scaleListOpt W.d_ws ((List.range m).map fun ic =>
          let a := getNat0 js ic
          let wq := getQInt0 ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia)) ic
          QInt.mkPos (wq.num * s12Int G.n a) wq.den))
        (buildQIntRows (factList (3 * G.n + 2)) G.n J2 js ((List.range m).map fun ia => ((2 ^ (getInt0 eList ia - listMinInt eList).toNat : ℕ) : ℤ))) W.W_M23 &&
      checkDiffSMat sub0.length (UTMat.gramSMat sub0.length W.RT_PTR_0) (UTMat.gramSMat sub0.length W.RT_PTRComp_0) (G.w_dptr 0 (jIdxOf G.n J2)) &&
      checkDiffSMat sub1.length (UTMat.gramSMat sub1.length W.RT_PTR_1) (UTMat.gramSMat sub1.length W.RT_PTRComp_1) (G.w_dptr 1 (jIdxOf G.n J2)) &&
      checkDeltaObj G.n G.K m ((List.range m).map fun ia => wHatInvQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        (UTMat.gramSMat m W.RT_CompPMM) (UTMat.gramSMat m W.RT_CompMMM) W.d_dobj (getQInt0 G.w_dobj_all (jIdxOf G.n J2)) &&
      checkDeltaCP G.n J2 js
        ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        ((List.range m).map fun ia => wHatInvQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia))
        (UTMat.gramSMat sub0.length W.RT_Comp1_0) (UTMat.gramSMat sub1.length W.RT_Comp1_1)
        (UTMat.gramSMat m W.RT_CompPMM) (UTMat.gramSMat m W.RT_CompMMM)
        (UTMat.gramSMat sub0.length W.RT_PTRComp_0) (UTMat.gramSMat sub1.length W.RT_PTRComp_1)
        W.W_M23 W.d_TM W.d_dcp (getListQInt0 G.w_dcp_all (jIdxOf G.n J2)) &&
      checkSkewSMat m W.U_S23
    by_cases hmid : midOk = false
    · simp [midOk, hmid] at hw
    have hmid_t : midOk = true := by cases hm : midOk <;> simp_all
    change (if !midOk then false else _) = true at hw
    simp only [hmid_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
    unfold midOk at hmid_t; simp only [Bool.and_eq_true] at hmid_t
    obtain ⟨⟨⟨⟨⟨hM23_b, _⟩, _⟩, _⟩, _⟩, hSkew_b⟩ := hmid_t
    by_cases hdw0 : (W.d_w == 0 || W.d_wkl == 0) = true
    · rw [if_pos hdw0] at hw; cases hw
    rw [if_neg hdw0] at hw
    cases hscW : scaleListOpt W.d_w ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia)) with
    | none => rw [hscW] at hw; cases hw
    | some w_int =>
      rw [hscW] at hw
      cases hWkl : buildWklAllOpt (factList (3 * G.n + 2)) G J2 js
          (js.map fun a => exactDInv (factList (3 * G.n + 2)) (2 * a) G.n J2)
          (eList.map pow2Num) (eList.map pow2Den) W.d_wkl (List.range m) with
      | none => rw [hWkl] at hw; cases hw
      | some wklRows =>
        rw [hWkl] at hw
        dsimp only at hw
        rw [Bool.and_eq_true] at hw
        obtain ⟨hst0, hst1⟩ := hw
        have hwsQs_eq : ((List.range m).map fun ic =>
            let a := getNat0 js ic
            let wq := getQInt0 ((List.range m).map fun ia => wHatQ (factList (3 * G.n + 2)) G.n J2 (getNat0 js ia) (getInt0 eList ia)) ic
            QInt.mkPos (wq.num * s12Int G.n a) wq.den) =
            ((List.range m).map fun ic =>
            let a := getNat0 js ic
            let wq := wHatQ (factList (3 * G.n + 2)) G.n J2 a (getInt0 eList ic)
            QInt.mkPos (wq.num * s12Int G.n a) wq.den) := by
          refine List.map_congr_left fun ic hic => ?_
          rw [List.mem_range] at hic; rw [getQInt0_map' _ (List.range m) ic (by simp [hic])]; simp
        rw [hwsQs_eq] at hM23_b
        obtain ⟨_, hWM_len, hWM_val⟩ := checkM23_sound G.n J2 hJ2 eList heLen D.p2 (fun _ _ => rfl) W.d_ws W.W_M23 hM23_b
        obtain ⟨hU_len, _, hU_sk, hU_diag⟩ := checkSkewSMat_sound m W.U_S23 hSkew_b
        have hU_skew : ∀ k < m, ∀ c < m, D.skewU J2 k c = W.U_S23.toReal k c :=
          fun k hk c hc => skewU_eq_SMat D J2 W.U_S23 (fun _ _ => rfl) hU_sk hU_diag k c hk hc
        have hGPMM : ∀ r c : Fin m, (UTMat.gramSMat m W.RT_CompPMM).toReal r.val c.val = D.Z_CompPMM J2 r c := fun r c => by
          rw [UTMat.gramSMat_toReal _ _ hVPMM r c]; rfl
        have hGMMM : ∀ r c : Fin m, (UTMat.gramSMat m W.RT_CompMMM).toReal r.val c.val = D.Z_CompMMM J2 r c := fun r c => by
          rw [UTMat.gramSMat_toReal _ _ hVMMM r c]; rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hparM
        rcases hparM with rfl | rfl
        · exact checkStationarityPar_sound G allWits J2 0 hJ2 (Or.inl rfl) hK_pos heLen
            W.W_M23 W.U_S23 (UTMat.gramSMat sub0.length W.RT_Comp1_0) (UTMat.gramSMat m W.RT_CompPMM)
            (UTMat.gramSMat m W.RT_CompMMM) W.W_ZX_0 W.PT_X_0 W.d_w W.d_wkl W.d_ptr0 W.d_g0
            w_int wklRows hWM_len (fun r hr c hc => (hWM_val r hr c hc).symm) hU_len hU_skew
            (fun r c => by rw [UTMat.gramSMat_toReal _ _ hVC1_0 r c]; rfl)
            hGPMM hGMMM (fun _ _ => rfl)
            (fun J2p hJ2p => (hPass1 J2p hJ2p).1 0 (by simp))
            hscW hWkl hst0
        · exact checkStationarityPar_sound G allWits J2 1 hJ2 (Or.inr rfl) hK_pos heLen
            W.W_M23 W.U_S23 (UTMat.gramSMat sub1.length W.RT_Comp1_1) (UTMat.gramSMat m W.RT_CompPMM)
            (UTMat.gramSMat m W.RT_CompMMM) W.W_ZX_1 W.PT_X_1 W.d_w W.d_wkl W.d_ptr1 W.d_g1
            w_int wklRows hWM_len (fun r hr c hc => (hWM_val r hr c hc).symm) hU_len hU_skew
            (fun r c => by rw [UTMat.gramSMat_toReal _ _ hVC1_1 r c]; rfl)
            hGPMM hGMMM (fun _ _ => rfl)
            (fun J2p hJ2p => (hPass1 J2p hJ2p).1 1 (by simp))
            hscW hWkl hst1
  exact sdp3_infeasible_of_dual D
    (fun J2 ia => pow2Z_ne_zero _)
    hv_sound
    (fun J2 hJ2 par hpar => (hPass2 J2 hJ2 par hpar).1)
    (fun J2 hJ2 par hpar => (hPass2 J2 hJ2 par hpar).2.1)
    hcp_sound
    (fun J2 hJ2 par hpar => (hPass2 J2 hJ2 par hpar).2.2)
    hobj_sound

end PIQEC.SDP3Verify
