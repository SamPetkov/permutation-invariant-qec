import PIQEC.SDP3Dual
import PIQEC.SDP3Arith

/-!
# Pure-Kernel Sharded Exact 3-Copy SU(2) SDP Certificate Verifier (`SDP3Check`)

Connects concrete integer-scaled dual certificates (`SDP3GlobalData` + per-`J2`
`SDP3J2Witness` shards) directly to `SDP3Dual.sdp3_infeasible_of_dual` using pure
kernel evaluation (`decide +kernel`) with ZERO `native_decide`, ZERO `sorry`, and
ZERO `gcd` calls.

Verification is fully decoupled across `J2 ∈ J2List n`:
  - `checkJ2Witness G jIdx W` checks one `J2` block (Gram blocks, `W_M23`, `W_D_PTR`,
    `delta_c_p`, `delta_obj`, stationarity `G_full + W_ZX = 0`, and upper-triangular
    Rump congruence `IsSymDD (P_Xᵀ W_ZX P_X)`).
  - `checkSDP3Global G` checks `vList ≥ 0`, global `c_p = c_p_base + ∑ delta_c_p`,
    and strict negativity of the dual objective `obj_base + ∑ delta_obj < 0`.
  - `sdp3_infeasible_of_shards` combines all shards to prove `¬ SDP3Feasible G.n G.d G.K`.
-/

namespace PIQEC.SDP3Check

open scoped BigOperators
open PIQEC.QRep PIQEC.SDP3Core PIQEC.DualLP PIQEC.DualLPFast
open PIQEC.SDP3Def PIQEC.SDP3Dual PIQEC.SDP3Arith

-- ============================================================
-- 1. Certificate Data Structures & Conversion to `SDP3DualCert`
-- ============================================================

def getQInt0 : List QInt → ℕ → QInt
  | [], _ => QInt.zero
  | q :: _, 0 => q
  | _ :: qs, k + 1 => getQInt0 qs k

def getListQInt0 : List (List QInt) → ℕ → List QInt
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getListQInt0 rs k

def getListListQInt0 : List (List (List QInt)) → ℕ → List (List QInt)
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getListListQInt0 rs k

def getSMat0 : List SMat → ℕ → SMat
  | [], _ => ⟨0, []⟩
  | m :: _, 0 => m
  | _ :: ms, k + 1 => getSMat0 ms k

def qrToQInt (q : QR) : QInt := ⟨q.num, q.den - 1⟩

lemma qrToQInt_toReal (q : QR) : (qrToQInt q).toReal = q.toReal := by
  unfold qrToQInt QInt.toReal QInt.den QR.toReal
  have h : q.den - 1 + 1 = q.den := by have := q.den_pos; omega
  rw [h]

def uKL3BandGet (band : List (List (List QInt))) (L u v : ℕ) : QInt :=
  if (if u ≥ v then u - v ≤ L else v - u ≤ L) then
    getQInt0 (getListQInt0 (getListListQInt0 band L) u) (v + L - u)
  else QInt.zero

/-- Compact global dual certificate data shared read-only across all `J2` shards. -/
structure SDP3GlobalData where
  n : ℕ
  d : ℕ
  K : ℕ
  u_trace : QInt
  u_swap : QInt
  u_KL2 : List QInt
  u_Pi2 : List QInt
  u_KL3_band : List (List (List QInt))
  vList : List (LPGeKind × QInt)
  c_p : List QInt
  cp_den : List ℕ
  obj_den : ℕ
  e_p2_all : List (List ℤ)
  w_dcp_all : List (List QInt)
  w_dobj_all : List QInt
  w_dptr0_all : List SMat
  w_dptr1_all : List SMat

/-- Per-`J2` witness bundle stored inside its own parallel shard. -/
structure SDP3J2Witness where
  RT_Comp1_0 : UTMat
  RT_Comp1_1 : UTMat
  RT_CompPMM : UTMat
  RT_CompMMM : UTMat
  RT_PTR_0 : UTMat
  RT_PTR_1 : UTMat
  RT_PTRComp_0 : UTMat
  RT_PTRComp_1 : UTMat
  PT_X_0 : UTMat
  PT_X_1 : UTMat
  U_S23 : SMat
  W_M23 : SMat
  W_ZX_0 : SMat
  W_ZX_1 : SMat
  d_ws : ℕ
  d_w : ℕ
  d_TM : ℕ
  d_wkl : ℕ
  d_dcp : List ℕ
  d_dobj : ℕ
  d_ptr0 : ℕ
  d_ptr1 : ℕ
  d_g0 : ℕ
  d_g1 : ℕ

def defaultJ2Witness : SDP3J2Witness :=
  { RT_Comp1_0 := ⟨0, []⟩, RT_Comp1_1 := ⟨0, []⟩
    RT_CompPMM := ⟨0, []⟩, RT_CompMMM := ⟨0, []⟩
    RT_PTR_0 := ⟨0, []⟩, RT_PTR_1 := ⟨0, []⟩
    RT_PTRComp_0 := ⟨0, []⟩, RT_PTRComp_1 := ⟨0, []⟩
    PT_X_0 := ⟨0, []⟩, PT_X_1 := ⟨0, []⟩
    U_S23 := ⟨0, []⟩, W_M23 := ⟨0, []⟩
    W_ZX_0 := ⟨0, []⟩, W_ZX_1 := ⟨0, []⟩
    d_ws := 1, d_w := 1, d_TM := 1, d_wkl := 1
    d_dcp := [], d_dobj := 1, d_ptr0 := 1, d_ptr1 := 1, d_g0 := 1, d_g1 := 1 }

def getWit0 : List SDP3J2Witness → ℕ → SDP3J2Witness
  | [], _ => defaultJ2Witness
  | w :: _, 0 => w
  | _ :: ws, k + 1 => getWit0 ws k

def jIdxOf (n J2 : ℕ) : ℕ := (J2 - n % 2) / 2

def SDP3GlobalData.w_dptr (G : SDP3GlobalData) (par jIdx : ℕ) : SMat :=
  if par == 0 then getSMat0 G.w_dptr0_all jIdx else getSMat0 G.w_dptr1_all jIdx

/-- Real-valued `SDP3DualCert` induced by `(G, allWits)`. -/
noncomputable def toDualCert (G : SDP3GlobalData) (allWits : List SDP3J2Witness) :
    SDP3DualCert G.n G.d G.K where
  p2 := fun J2 ia => pow2Z (getInt0 (getRow0 G.e_p2_all (jIdxOf G.n J2)) ia)
  u_trace := G.u_trace.toReal
  u_swap := G.u_swap.toReal
  u_KL2 := fun L => (getQInt0 G.u_KL2 L).toReal
  u_Pi2 := fun a => (getQInt0 G.u_Pi2 a).toReal
  u_S23 := fun J2 ia ib => (getWit0 allWits (jIdxOf G.n J2)).U_S23.toReal ia ib
  u_KL3 := fun L u v => (uKL3BandGet G.u_KL3_band L u v).toReal
  vList := G.vList.map fun (k, vq) => (k, vq.toReal)
  R_Comp1 := fun J2 par i j =>
    let W := getWit0 allWits (jIdxOf G.n J2)
    if par == 0 then W.RT_Comp1_0.toReal i j else W.RT_Comp1_1.toReal i j
  R_CompPMM := fun J2 i j => (getWit0 allWits (jIdxOf G.n J2)).RT_CompPMM.toReal i j
  R_CompMMM := fun J2 i j => (getWit0 allWits (jIdxOf G.n J2)).RT_CompMMM.toReal i j
  R_PTR := fun J2p par i j =>
    let W := getWit0 allWits (jIdxOf G.n J2p)
    if par == 0 then W.RT_PTR_0.toReal i j else W.RT_PTR_1.toReal i j
  R_PTRComp := fun J2p par i j =>
    let W := getWit0 allWits (jIdxOf G.n J2p)
    if par == 0 then W.RT_PTRComp_0.toReal i j else W.RT_PTRComp_1.toReal i j
  P_X := fun J2 par i j =>
    let W := getWit0 allWits (jIdxOf G.n J2)
    if par == 0 then W.PT_X_0.toReal i j else W.PT_X_1.toReal i j
  c_p := fun a => (getQInt0 G.c_p a).toReal

-- ============================================================
-- 2. Index, Triangle, Exact Weight, & Symmetry Lemmas
-- ============================================================

lemma jIdxOf_spec (n J2 : ℕ) (h : J2 ∈ J2List n) :
    jIdxOf n J2 < (J2List n).length ∧ n % 2 + 2 * jIdxOf n J2 = J2 ∧ J2 ≤ 3 * n ∧ J2 % 2 = n % 2 := by
  unfold J2List at h ⊢
  rw [List.mem_map] at h
  obtain ⟨k, hk, heq⟩ := h
  rw [List.mem_range] at hk
  have hidx : jIdxOf n J2 = k := by unfold jIdxOf; omega
  rw [List.length_map, List.length_range, hidx]
  refine ⟨hk, heq, ?_, ?_⟩ <;> omega

lemma jIdxOf_of_idx (n jIdx : ℕ) (h : jIdx < (J2List n).length) :
    let J2 := n % 2 + 2 * jIdx
    J2 ∈ J2List n ∧ jIdxOf n J2 = jIdx ∧ J2 ≤ 3 * n ∧ J2 % 2 = n % 2 := by
  unfold J2List at h ⊢
  rw [List.length_map, List.length_range] at h
  dsimp only
  refine ⟨List.mem_map.mpr ⟨jIdx, List.mem_range.mpr h, rfl⟩, ?_, ?_, ?_⟩
  · unfold jIdxOf; omega
  · omega
  · omega

lemma jsList_mem_props (n J2 a : ℕ) (hJ2 : J2 ∈ J2List n) (ha : a ∈ jsList n J2) :
    a ≤ n ∧ triOk n n (2 * a) = true ∧ triOk (2 * a) n J2 = true := by
  obtain ⟨_, _, _, hpar⟩ := jIdxOf_spec n J2 hJ2
  unfold jsList at ha
  rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at ha
  obtain ⟨hlt, hdiff, hsum⟩ := ha
  have hale : a ≤ n := by omega
  have ht1 : triOk n n (2 * a) = true := by
    unfold triOk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, ↓reduceIte]
    omega
  have ht2 : triOk (2 * a) n J2 = true := by
    unfold triOk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨by omega, ?_⟩, hsum⟩
    by_cases h2a : 2 * a ≥ n
    · rw [if_pos h2a] at hdiff ⊢; exact hdiff
    · rw [if_neg h2a] at hdiff ⊢; exact hdiff
  exact ⟨hale, ht1, ht2⟩

private lemma getNat0_eq_getElem' (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    getNat0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getNat0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma getQInt0_map {α : Type*} (f : α → QInt) (l : List α) (k : ℕ) (hk : k < l.length) :
    getQInt0 (l.map f) k = f l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [List.map_cons, getQInt0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

lemma getNat0_jsList_mem (n J2 ia : ℕ) (hia : ia < (jsList n J2).length) :
    getNat0 (jsList n J2) ia ∈ jsList n J2 := by
  rw [getNat0_eq_getElem' (jsList n J2) ia hia]; exact List.getElem_mem hia

-- ============================================================
-- 2b. O(1) Arithmetic Index Lookups (`jsListFast`, `posInJsFast`, `posInSubFast`)
-- ============================================================

def aMinJs (n J2 : ℕ) : ℕ := (if J2 ≥ n then J2 - n else n - J2) / 2
def aMaxJs (n J2 : ℕ) : ℕ := min n ((J2 + n) / 2)

def jsListFast (n J2 : ℕ) : List ℕ :=
  (List.range (aMaxJs n J2 + 1 - aMinJs n J2)).map (aMinJs n J2 + ·)

def subListFast (n J2 par : ℕ) : List ℕ :=
  let lo := aMinJs n J2
  let m := aMaxJs n J2 + 1 - lo
  let off := if (n - lo) % 2 == par then 0 else 1
  if off < m then (List.range ((m - off + 1) / 2)).map (fun k => off + 2 * k) else []

def posInJsFast (n J2 a : ℕ) : Option ℕ :=
  let lo := aMinJs n J2
  let hi := aMaxJs n J2
  if lo ≤ a && a ≤ hi then some (a - lo) else none

def posInSubFast (n J2 par ia : ℕ) : Option ℕ :=
  let lo := aMinJs n J2
  let hi := aMaxJs n J2
  let m := hi + 1 - lo
  if ia < m && (n - (lo + ia)) % 2 == par then some (ia / 2) else none

private lemma filter_range_interval (N lo hi : ℕ) (hlo : lo ≤ hi + 1) :
    (List.range N).filter (fun a => decide (lo ≤ a) && decide (a ≤ hi)) =
      (List.range (min N (hi + 1) - lo)).map (lo + ·) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : lo ≤ N ∧ N ≤ hi
    · have hp : (decide (lo ≤ N) && decide (N ≤ hi)) = true := by simp [h.1, h.2]
      have hmin1 : min N (hi + 1) - lo = N - lo := by omega
      have hmin2 : min (N + 1) (hi + 1) - lo = (N - lo) + 1 := by omega
      rw [List.filter_cons, hp, if_pos rfl, List.filter_nil, hmin1, hmin2,
          List.range_succ, List.map_append, List.map_singleton]
      have hadd : lo + (N - lo) = N := by omega
      rw [hadd]
    · have hp : (decide (lo ≤ N) && decide (N ≤ hi)) = false := by
        by_cases h1 : lo ≤ N
        · have h2 : ¬ (N ≤ hi) := fun h2 => h ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      have hmin : min (N + 1) (hi + 1) - lo = min N (hi + 1) - lo := by omega
      rw [List.filter_cons, hp, if_neg Bool.false_ne_true, List.filter_nil, List.append_nil, hmin]

lemma jsList_eq_fast (n J2 : ℕ) (hJ2 : J2 ∈ J2List n) :
    jsList n J2 = jsListFast n J2 := by
  obtain ⟨_, _, hJ2le, hpar⟩ := jIdxOf_spec n J2 hJ2
  unfold jsList jsListFast
  have hlo_le : aMinJs n J2 ≤ aMaxJs n J2 := by
    unfold aMinJs aMaxJs
    by_cases hJ : J2 ≥ n <;> simp only [hJ, ↓reduceIte] <;> omega
  have hhi_le : aMaxJs n J2 ≤ n := by unfold aMaxJs; omega
  have hcongr : (List.range (n + 1)).filter (fun a =>
      (if 2 * a ≥ n then 2 * a - n ≤ J2 else n - 2 * a ≤ J2) && (J2 ≤ 2 * a + n)) =
      (List.range (n + 1)).filter (fun a => decide (aMinJs n J2 ≤ a) && decide (a ≤ aMaxJs n J2)) := by
    refine List.filter_congr fun a ha => ?_
    rw [List.mem_range] at ha
    unfold aMinJs aMaxJs
    by_cases hJ : J2 ≥ n <;> by_cases ha2 : 2 * a ≥ n <;>
      simp only [hJ, ha2, ↓reduceIte]
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> omega
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> omega
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> omega
    · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; constructor <;> omega
  rw [hcongr, filter_range_interval (n + 1) (aMinJs n J2) (aMaxJs n J2) (by omega)]
  have hmin : min (n + 1) (aMaxJs n J2 + 1) = aMaxJs n J2 + 1 := by omega
  rw [hmin]

private lemma posOfAux_map_add (m lo a k : ℕ) :
    posOfAux ((List.range m).map (lo + ·)) a k =
      if lo ≤ a ∧ a < lo + m then some (k + (a - lo)) else none := by
  induction m generalizing lo k with
  | zero => simp [posOfAux]
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hcomp : ((lo + ·) ∘ (· + 1)) = ((lo + 1) + ·) := by funext x; dsimp; omega
    rw [hcomp]
    simp only [Nat.add_zero, posOfAux]
    by_cases h : lo = a
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, le_refl, Nat.sub_self, Nat.add_zero, true_and]
      rw [if_pos (by omega)]
    · have hb : (lo == a) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (lo + 1) (k + 1)]
      by_cases h2 : lo + 1 ≤ a ∧ a < lo + 1 + m
      · rw [if_pos h2, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg h2, if_neg (by omega)]

lemma posInJsFast_eq (n J2 a : ℕ) (hJ2 : J2 ∈ J2List n) :
    posInJsFast n J2 a = posInJs n J2 a := by
  obtain ⟨_, _, hJ2le, hpar⟩ := jIdxOf_spec n J2 hJ2
  have hlo_le : aMinJs n J2 ≤ aMaxJs n J2 := by
    unfold aMinJs aMaxJs
    by_cases hJ : J2 ≥ n <;> simp only [hJ, ↓reduceIte] <;> omega
  unfold posInJs posInJsFast
  rw [jsList_eq_fast n J2 hJ2]
  unfold jsListFast
  rw [posOfAux_map_add]
  dsimp only
  by_cases h : aMinJs n J2 ≤ a ∧ a ≤ aMaxJs n J2
  · have hb : (decide (aMinJs n J2 ≤ a) && decide (a ≤ aMaxJs n J2)) = true := by simp [h.1, h.2]
    rw [if_pos (by omega), if_pos (by omega)]; simp
  · have hnot : ¬ (aMinJs n J2 ≤ a ∧ a < aMinJs n J2 + (aMaxJs n J2 + 1 - aMinJs n J2)) := by omega
    have hnot2 : ¬ ((decide (aMinJs n J2 ≤ a) && decide (a ≤ aMaxJs n J2)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact h
    rw [if_neg hnot, if_neg hnot2]

private lemma filter_range_parity (m off : ℕ) (hoff : off = 0 ∨ off = 1) :
    (List.range m).filter (fun ia => ia % 2 == off) =
      if off < m then (List.range ((m - off + 1) / 2)).map (fun k => off + 2 * k) else [] := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases hmod : m % 2 = off
    · have hb : (m % 2 == off) = true := by simp [hmod]
      rw [List.filter_cons, hb, if_pos rfl, List.filter_nil]
      have hoff_lt : off < m + 1 := by omega
      rw [if_pos hoff_lt]
      by_cases hlt : off < m
      · rw [if_pos hlt]
        have hlen : (m + 1 - off + 1) / 2 = (m - off + 1) / 2 + 1 := by omega
        have hlast : off + 2 * ((m - off + 1) / 2) = m := by omega
        rw [hlen, List.range_succ, List.map_append, List.map_singleton, hlast]
      · rw [if_neg hlt, List.nil_append]
        have hmeq : m = off := by omega
        subst hmeq
        have hlen : (m + 1 - m + 1) / 2 = 1 := by omega
        rw [hlen]; simp
    · have hb : (m % 2 == off) = false := beq_false_of_ne hmod
      rw [List.filter_cons, hb, if_neg Bool.false_ne_true, List.filter_nil, List.append_nil]
      by_cases hlt : off < m
      · have hlt' : off < m + 1 := by omega
        have hlen : (m + 1 - off + 1) / 2 = (m - off + 1) / 2 := by omega
        rw [if_pos hlt, if_pos hlt', hlen]
      · have hnot' : ¬ (off < m + 1) := by omega
        rw [if_neg hlt, if_neg hnot']

lemma subList_eq_fast (n J2 par : ℕ) (hJ2 : J2 ∈ J2List n) (hpar : par = 0 ∨ par = 1) :
    subList n J2 par = subListFast n J2 par := by
  obtain ⟨_, _, hJ2le, hJpar⟩ := jIdxOf_spec n J2 hJ2
  have hlo_le : aMinJs n J2 ≤ aMaxJs n J2 := by
    unfold aMinJs aMaxJs
    by_cases hJ : J2 ≥ n <;> simp only [hJ, ↓reduceIte] <;> omega
  have hhi_le : aMaxJs n J2 ≤ n := by unfold aMaxJs; omega
  unfold subList subListFast
  rw [jsList_eq_fast n J2 hJ2]
  unfold jsListFast
  rw [List.length_map, List.length_range]
  set lo := aMinJs n J2
  set hi := aMaxJs n J2
  set m := hi + 1 - lo
  set off := if (n - lo) % 2 == par then 0 else 1
  have hoff : off = 0 ∨ off = 1 := by unfold off; split_ifs <;> simp
  have hcongr : (List.range m).filter (fun ia =>
      (n - getNat0 ((List.range m).map (lo + ·)) ia) % 2 == par) =
      (List.range m).filter (fun ia => ia % 2 == off) := by
    refine List.filter_congr fun ia hia => ?_
    rw [List.mem_range] at hia
    have hget : getNat0 ((List.range m).map (lo + ·)) ia = lo + ia := by
      rw [getNat0_eq_getElem' _ ia (by simp [hia]), List.getElem_map, List.getElem_range]
    rw [hget]
    unfold off
    by_cases hp : (n - lo) % 2 = par
    · simp only [hp, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;> omega
    · have hbf : ((n - lo) % 2 == par) = false := beq_false_of_ne hp
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; constructor <;> omega
  rw [hcongr, filter_range_parity m off hoff]

private lemma posOfAux_map_step2 (len off ia k : ℕ) :
    posOfAux ((List.range len).map (fun j => off + 2 * j)) ia k =
      if off ≤ ia ∧ ia < off + 2 * len ∧ (ia - off) % 2 = 0 then some (k + (ia - off) / 2) else none := by
  induction len generalizing off k with
  | zero => simp [posOfAux]; omega
  | succ len ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    have hcomp : ((fun j => off + 2 * j) ∘ (· + 1)) = (fun j => (off + 2) + 2 * j) := by
      funext j; dsimp; omega
    rw [hcomp]
    simp only [Nat.mul_zero, Nat.add_zero, posOfAux]
    by_cases h : off = ia
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, le_refl, Nat.sub_self, Nat.zero_mod, Nat.zero_div,
                 Nat.add_zero, true_and, and_true]
      rw [if_pos (by omega)]
    · have hb : (off == ia) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih (off + 2) (k + 1)]
      by_cases h2 : off + 2 ≤ ia ∧ ia < off + 2 + 2 * len ∧ (ia - (off + 2)) % 2 = 0
      · rw [if_pos h2, if_pos (by omega)]
        congr 1; omega
      · rw [if_neg h2, if_neg (by omega)]

lemma posInSubFast_eq (n J2 par ia : ℕ) (hJ2 : J2 ∈ J2List n) (hpar : par = 0 ∨ par = 1) :
    posInSubFast n J2 par ia = posInSub n J2 par ia := by
  obtain ⟨_, _, hJ2le, hJpar⟩ := jIdxOf_spec n J2 hJ2
  have hlo_le : aMinJs n J2 ≤ aMaxJs n J2 := by
    unfold aMinJs aMaxJs
    by_cases hJ : J2 ≥ n <;> simp only [hJ, ↓reduceIte] <;> omega
  have hhi_le : aMaxJs n J2 ≤ n := by unfold aMaxJs; omega
  unfold posInSub posInSubFast
  rw [subList_eq_fast n J2 par hJ2 hpar]
  unfold subListFast
  dsimp only
  set lo := aMinJs n J2
  set hi := aMaxJs n J2
  set m := hi + 1 - lo
  set off := if (n - lo) % 2 == par then 0 else 1
  have hoff : off = 0 ∨ off = 1 := by unfold off; split_ifs <;> simp
  have hpar_iff : ia < m → ((n - (lo + ia)) % 2 = par ↔ off ≤ ia ∧ (ia - off) % 2 = 0) := by
    intro hia
    unfold off
    by_cases hp : (n - lo) % 2 = par
    · simp only [hp, beq_self_eq_true, ↓reduceIte]; omega
    · have hbf : ((n - lo) % 2 == par) = false := beq_false_of_ne hp
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]; omega
  by_cases hlt : off < m
  · rw [if_pos hlt, posOfAux_map_step2]
    by_cases hc : ia < m ∧ (n - (lo + ia)) % 2 = par
    · have h1 : (decide (ia < m) && ((n - (lo + ia)) % 2 == par)) = true := by simp [hc.1, hc.2]
      have h2 := (hpar_iff hc.1).mp hc.2
      rw [if_pos h1, if_pos (by omega)]
      congr 1; omega
    · have h1 : ¬ ((decide (ia < m) && ((n - (lo + ia)) % 2 == par)) = true) := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact hc
      have h2 : ¬ (off ≤ ia ∧ ia < off + 2 * ((m - off + 1) / 2) ∧ (ia - off) % 2 = 0) := by
        intro ⟨ha1, ha2, ha3⟩
        have hia : ia < m := by omega
        exact hc ⟨hia, (hpar_iff hia).mpr ⟨ha1, ha3⟩⟩
      rw [if_neg h1, if_neg h2]
  · rw [if_neg hlt]
    simp only [posOfAux]
    have hnot : ¬ ((decide (ia < m) && ((n - (lo + ia)) % 2 == par)) = true) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      intro ⟨hia, hp⟩
      have h2 := (hpar_iff hia).mp hp
      omega
    rw [if_neg hnot]

private lemma gramMat_symm {m : ℕ} (R : Fin m → Fin m → ℝ) (r c : Fin m) :
    gramMat R r c = gramMat R c r := by
  unfold gramMat
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma exactRacahSum_ptr_symm (n J2 J2p a b : ℕ) :
    exactRacahSum (2 * a) n J2 (2 * b) n J2p = exactRacahSum (2 * b) n J2 (2 * a) n J2p := by
  unfold exactRacahSum
  have ht : (triOk (2 * a) n J2 && triOk (2 * a) n J2p && triOk (2 * b) n J2p && triOk (2 * b) n J2) =
            (triOk (2 * b) n J2 && triOk (2 * b) n J2p && triOk (2 * a) n J2p && triOk (2 * a) n J2) := by
    cases triOk (2 * a) n J2 <;> cases triOk (2 * a) n J2p <;> cases triOk (2 * b) n J2p <;> cases triOk (2 * b) n J2 <;> rfl
  have hmin : max (max ((2 * a + n + J2) / 2) ((2 * a + n + J2p) / 2))
                  (max ((2 * b + n + J2p) / 2) ((2 * b + n + J2) / 2)) =
              max (max ((2 * b + n + J2) / 2) ((2 * b + n + J2p) / 2))
                  (max ((2 * a + n + J2p) / 2) ((2 * a + n + J2) / 2)) := by omega
  have hu1 : (2 * a + n + 2 * b + n) / 2 = (2 * b + n + 2 * a + n) / 2 := by congr 1; ring
  have hu3 : (J2 + 2 * a + J2p + 2 * b) / 2 = (J2 + 2 * b + J2p + 2 * a) / 2 := by congr 1; ring
  rw [ht]
  cases (triOk (2 * b) n J2 && triOk (2 * b) n J2p && triOk (2 * a) n J2p && triOk (2 * a) n J2)
  · rfl
  · simp only [↓reduceIte, hmin, hu1, hu3]
    split_ifs
    · congr 1
      funext acc dt
      congr 2
      · congr 1; ring
      · congr 1; ring
    · rfl

/-- Exact symmetry of `Z_X_def` (allowing stationarity verification on `ri ≤ ci` only!). -/
lemma Z_X_def_symm {n d K : ℕ} (D : SDP3DualCert n d K) (J2 par : ℕ)
    (ri ci : Fin (subList n J2 par).length) :
    D.Z_X_def J2 par ri ci = D.Z_X_def J2 par ci ri := by
  unfold SDP3DualCert.Z_X_def SDP3DualCert.G_full
  have h1 : D.g_diag_cp J2 par ri ci = D.g_diag_cp J2 par ci ri := by
    unfold SDP3DualCert.g_diag_cp
    by_cases h : ri = ci
    · subst h; rfl
    · have h' : ci ≠ ri := Ne.symm h; simp [h, h']
  have h2 : D.g_pi2 J2 par ri ci = D.g_pi2 J2 par ci ri := by
    unfold SDP3DualCert.g_pi2
    dsimp only
    have hM : M23HatR D.p2 n J2 (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val) =
              M23HatR D.p2 n J2 (getNat0 (subList n J2 par) ci.val) (getNat0 (subList n J2 par) ri.val) := by
      unfold M23HatR
      refine Finset.sum_congr rfl fun ic _ => ?_
      have hq : ∀ ia ib, QHatR D.p2 n J2 ia ib = QHatR D.p2 n J2 ib ia := by
        intro ia ib; unfold QHatR
        have hr : exactRacahSum n n (2 * getNat0 (jsList n J2) ia) n J2 (2 * getNat0 (jsList n J2) ib) =
                  exactRacahSum n n (2 * getNat0 (jsList n J2) ib) n J2 (2 * getNat0 (jsList n J2) ia) := by
          unfold exactRacahSum
          set x := 2 * getNat0 (jsList n J2) ia; set y := 2 * getNat0 (jsList n J2) ib
          have ht : (triOk n n x && triOk n J2 y && triOk n n y && triOk n J2 x) =
                    (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y) := by
            cases triOk n n x <;> cases triOk n J2 y <;> cases triOk n n y <;> cases triOk n J2 x <;> rfl
          have hm : max (max ((n + n + x) / 2) ((n + J2 + y) / 2)) (max ((n + n + y) / 2) ((n + J2 + x) / 2)) =
                    max (max ((n + n + y) / 2) ((n + J2 + x) / 2)) (max ((n + n + x) / 2) ((n + J2 + y) / 2)) := by omega
          have hu2 : (n + x + J2 + y) / 2 = (n + y + J2 + x) / 2 := by congr 1; ring
          have hu3 : (x + n + y + n) / 2 = (y + n + x + n) / 2 := by congr 1; ring
          rw [ht]; cases (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y)
          · rfl
          · simp only [↓reduceIte, hm, hu2, hu3]; split_ifs
            · congr 1; funext acc dt; congr 2 <;> (congr 1; ring)
            · rfl
        rw [hr]; ring
      conv_lhs => rw [hq (getNat0 (subList n J2 par) ri.val) ic.val, hq ic.val (getNat0 (subList n J2 par) ci.val)]
      ring
    rw [hM]; ring
  have h3 : D.g_s23 J2 par ri ci = D.g_s23 J2 par ci ri := by unfold SDP3DualCert.g_s23; ring
  have h4 : D.g_kl3 J2 par ri ci = D.g_kl3 J2 par ci ri := by unfold SDP3DualCert.g_kl3; ring
  have h5 : D.g_local_psd J2 par ri ci = D.g_local_psd J2 par ci ri := by
    unfold SDP3DualCert.g_local_psd SDP3DualCert.Z_Comp1 SDP3DualCert.Z_CompPMM SDP3DualCert.Z_CompMMM
    rw [gramMat_symm _ ri ci]
    by_cases hr : getNat0 (subList n J2 par) ri.val < (jsList n J2).length
    · by_cases hc : getNat0 (subList n J2 par) ci.val < (jsList n J2).length
      · simp only [hr, hc, ↓reduceDIte]
        rw [gramMat_symm _ ⟨_, hr⟩ ⟨_, hc⟩, gramMat_symm _ ⟨_, hr⟩ ⟨_, hc⟩]
      · simp only [hr, hc, ↓reduceDIte]
    · simp only [hr, ↓reduceDIte]
      split_ifs <;> rfl
  have h6 : D.g_ptr J2 par ri ci = D.g_ptr J2 par ci ri := by
    unfold SDP3DualCert.g_ptr
    dsimp only
    congr 1; refine List.map_congr_left fun J2p _ => ?_
    set r := getNat0 (subList n J2 par) ri.val
    set c := getNat0 (subList n J2 par) ci.val
    set a := getNat0 (jsList n J2) r
    set b := getNat0 (jsList n J2) c
    cases posInJs n J2p a with
    | none => simp
    | some ia_p =>
      cases posInJs n J2p b with
      | none => simp
      | some ib_p =>
        cases hsr : posInSub n J2p par ia_p with
        | none => simp [hsr]
        | some rp =>
          cases hsc : posInSub n J2p par ib_p with
          | none => simp [hsr, hsc]
          | some cp =>
            simp only [hsr, hsc]
            by_cases hrp : rp < (subList n J2p par).length
            · by_cases hcp : cp < (subList n J2p par).length
              · simp only [hrp, hcp, ↓reduceDIte]
                unfold SDP3DualCert.Z_PTR SDP3DualCert.Z_PTRComp coeffPTRR
                rw [gramMat_symm _ ⟨rp, hrp⟩ ⟨cp, hcp⟩, gramMat_symm _ ⟨rp, hrp⟩ ⟨cp, hcp⟩]
                have hadd : a + b + J2 = b + a + J2 := by omega
                have hrac := exactRacahSum_ptr_symm n J2 J2p a b
                dsimp only
                rw [hadd, hrac]; ring
              · simp [hrp, hcp]
            · split_ifs <;> rfl
  rw [h1, h2, h3, h4, h5, h6]

-- ============================================================
-- 3. Pure-Kernel Exact Integer Helpers for One `J2`
-- ============================================================

def listMinInt : List ℤ → ℤ
  | [] => 0
  | x :: xs => xs.foldl (fun a b => if b < a then b else a) x

lemma listMinInt_le (l : List ℤ) (i : ℕ) (hi : i < l.length) :
    listMinInt l ≤ getInt0 l i := by
  have hfold : ∀ (xs : List ℤ) (init : ℤ),
      xs.foldl (fun a b => if b < a then b else a) init ≤ init ∧
      ∀ y ∈ xs, xs.foldl (fun a b => if b < a then b else a) init ≤ y := by
    intro xs
    induction xs with
    | nil => intro init; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (if x < init then x else init)
      refine ⟨?_, ?_⟩
      · by_cases hx : x < init
        · rw [if_pos hx] at h1 ⊢; omega
        · rw [if_neg hx] at h1 ⊢; omega
      · intro y hy
        rcases List.mem_cons.mp hy with hyx | hy'
        · rw [hyx]
          by_cases hx : x < init
          · rw [if_pos hx] at h1 ⊢; omega
          · rw [if_neg hx] at h1 ⊢; omega
        · exact h2 y hy'
  cases l with
  | nil => simp at hi
  | cons x xs =>
    unfold listMinInt
    obtain ⟨h1, h2⟩ := hfold xs x
    rw [getInt0_eq_getElem (x :: xs) i hi]
    cases i with
    | zero => exact h1
    | succ k => exact h2 _ (List.getElem_mem (by simp at hi; omega))

def s12Int (n a : ℕ) : ℤ := if (n - a) % 2 == 0 then 1 else -1

lemma s12Int_toReal (n a : ℕ) : (s12Int n a : ℝ) = s12R n a := by
  unfold s12Int s12R
  by_cases h : (n - a) % 2 = 0 <;> simp [h]

def ph3Int (n J2 : ℕ) : ℤ := if ((3 * n + J2) / 2) % 2 == 0 then 1 else -1

lemma ph3Int_toReal (n J2 : ℕ) : (ph3Int n J2 : ℝ) = ph3R n J2 := by
  unfold ph3Int ph3R
  by_cases h : ((3 * n + J2) / 2) % 2 = 0 <;> simp [h]

def wHatQ (fs : List ℕ) (n J2 a : ℕ) (e : ℤ) : QInt :=
  let num : ℕ := (2 * a + 1) * pow2Den e * pow2Den e
  let den : ℕ := exactDInv fs n n (2 * a) * exactDInv fs (2 * a) n J2 * pow2Num e * pow2Num e
  QInt.mkPos (num : ℤ) den

def wHatInvQ (fs : List ℕ) (n J2 a : ℕ) (e : ℤ) : QInt :=
  let num : ℕ := exactDInv fs n n (2 * a) * exactDInv fs (2 * a) n J2 * pow2Num e * pow2Num e
  let den : ℕ := (2 * a + 1) * pow2Den e * pow2Den e
  QInt.mkPos (num : ℤ) den

lemma wHatQ_toReal (n J2 : ℕ) (hJ2 : J2 ∈ J2List n) (e : ℤ) (a : ℕ) (ha : a ∈ jsList n J2) :
    (wHatQ (factList (3 * n + 2)) n J2 a e).toReal =
      wRawR n J2 a / (pow2Z e) ^ 2 ∧
    (wHatInvQ (factList (3 * n + 2)) n J2 a e).toReal =
      1 / (wRawR n J2 a / (pow2Z e) ^ 2) := by
  obtain ⟨_, _, hJ2le, _⟩ := jIdxOf_spec n J2 hJ2
  obtain ⟨hale, ht1, ht2⟩ := jsList_mem_props n J2 a hJ2 ha
  obtain ⟨hd1_pos, hd1_eq⟩ := exactDInv_spec (3 * n + 2) n n (2 * a) ht1 (by omega)
  obtain ⟨hd2_pos, hd2_eq⟩ := exactDInv_spec (3 * n + 2) (2 * a) n J2 ht2 (by omega)
  have hpN := pow2Num_pos e
  have hpD := pow2Den_pos e
  have hden1 : 0 < exactDInv (factList (3 * n + 2)) n n (2 * a) * exactDInv (factList (3 * n + 2)) (2 * a) n J2 * pow2Num e * pow2Num e := by
    repeat apply Nat.mul_pos
    all_goals assumption
  have hden2 : 0 < (2 * a + 1) * pow2Den e * pow2Den e := by
    repeat apply Nat.mul_pos
    · omega
    · exact hpD
    · exact hpD
  have h1 : (exactDInv (factList (3 * n + 2)) n n (2 * a) : ℝ) ≠ 0 := by positivity
  have h2 : (exactDInv (factList (3 * n + 2)) (2 * a) n J2 : ℝ) ≠ 0 := by positivity
  have h3 : (pow2Num e : ℝ) ≠ 0 := by positivity
  have h4 : (pow2Den e : ℝ) ≠ 0 := by positivity
  have h5 : ((2 * a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  constructor
  · unfold wHatQ wRawR pow2Z
    rw [QInt.mkPos_toReal _ _ hden1, hd1_eq, hd2_eq]
    push_cast; field_simp [h1, h2, h3, h4]
  · unfold wHatInvQ wRawR pow2Z
    rw [QInt.mkPos_toReal _ _ hden2, hd1_eq, hd2_eq]
    push_cast; field_simp [h1, h2, h3, h4, h5]

def w6KL3Q (fs : List ℕ) (n J2 L u v : ℕ) (eu ev : ℤ) : QInt :=
  let sgn : ℤ := if ((J2 + n) / 2) % 2 == 0 then 1 else -1
  let rs : ℤ := racahRec fs n (2 * u) J2 (2 * v) n (2 * L)
  let num : ℤ := sgn * ((J2 + 1 : ℕ) : ℤ) * (pow2Den eu : ℤ) * (pow2Den ev : ℤ) * rs
  let den : ℕ := exactDInv fs (2 * u) n J2 * exactDInv fs (2 * v) n J2 * pow2Num eu * pow2Num ev
  QInt.mkPos num den

lemma w6KL3Q_toReal (n J2 L iu iv : ℕ) (hJ2 : J2 ∈ J2List n)
    (hiu : iu < (jsList n J2).length) (hiv : iv < (jsList n J2).length) (eu ev : ℤ) :
    (w6KL3Q (factList (3 * n + 2)) n J2 L (getNat0 (jsList n J2) iu) (getNat0 (jsList n J2) iv) eu ev).toReal =
      (if ((J2 + n) / 2) % 2 = 0 then (1 : ℝ) else -1) * ((J2 + 1 : ℕ) : ℝ) *
      (exactD (2 * getNat0 (jsList n J2) iu) n J2).toReal *
      (exactD (2 * getNat0 (jsList n J2) iv) n J2).toReal *
      (exactRacahSum n (2 * getNat0 (jsList n J2) iu) J2 (2 * getNat0 (jsList n J2) iv) n (2 * L)).toReal /
      (pow2Z eu * pow2Z ev) := by
  set u := getNat0 (jsList n J2) iu
  set v := getNat0 (jsList n J2) iv
  obtain ⟨_, _, hJ2le, _⟩ := jIdxOf_spec n J2 hJ2
  obtain ⟨hu_le, _, htu⟩ := jsList_mem_props n J2 u hJ2 (getNat0_jsList_mem n J2 iu hiu)
  obtain ⟨hv_le, _, htv⟩ := jsList_mem_props n J2 v hJ2 (getNat0_jsList_mem n J2 iv hiv)
  obtain ⟨hdu_pos, hdu_eq⟩ := exactDInv_spec (3 * n + 2) (2 * u) n J2 htu (by omega)
  obtain ⟨hdv_pos, hdv_eq⟩ := exactDInv_spec (3 * n + 2) (2 * v) n J2 htv (by omega)
  have hrac := racahRec_toReal (3 * n + 2) n (2 * u) J2 (2 * v) n (2 * L) (by omega)
  have hpNu := pow2Num_pos eu; have hpNv := pow2Num_pos ev
  have hpDu := pow2Den_pos eu; have hpDv := pow2Den_pos ev
  have hden : 0 < exactDInv (factList (3 * n + 2)) (2 * u) n J2 * exactDInv (factList (3 * n + 2)) (2 * v) n J2 * pow2Num eu * pow2Num ev := by
    repeat apply Nat.mul_pos
    all_goals assumption
  unfold w6KL3Q pow2Z
  rw [QInt.mkPos_toReal _ _ hden, hdu_eq, hdv_eq, ← hrac]
  have hsgn : (if (((J2 + n) / 2) % 2 == 0) = true then (1 : ℝ) else -1) =
      if ((J2 + n) / 2) % 2 = 0 then (1 : ℝ) else -1 := by
    by_cases h : ((J2 + n) / 2) % 2 = 0 <;> simp [h]
  have h1 : (exactDInv (factList (3 * n + 2)) (2 * u) n J2 : ℝ) ≠ 0 := by positivity
  have h2 : (exactDInv (factList (3 * n + 2)) (2 * v) n J2 : ℝ) ≠ 0 := by positivity
  have h3 : (pow2Num eu : ℝ) ≠ 0 := by positivity
  have h4 : (pow2Num ev : ℝ) ≠ 0 := by positivity
  have h5 : (pow2Den eu : ℝ) ≠ 0 := by positivity
  have h6 : (pow2Den ev : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hsgn]
  field_simp [h1, h2, h3, h4, h5, h6]

def w6KL3QFast (fs : List ℕ) (n J2 L u v dInvU dInvV pNu pDu pNv pDv : ℕ) : QInt :=
  let sgn : ℤ := if ((J2 + n) / 2) % 2 == 0 then 1 else -1
  let rs : ℤ := racahRec fs n (2 * u) J2 (2 * v) n (2 * L)
  let num : ℤ := sgn * ((J2 + 1 : ℕ) : ℤ) * (pDu : ℤ) * (pDv : ℤ) * rs
  let den : ℕ := dInvU * dInvV * pNu * pNv
  QInt.mkPos num den

lemma w6KL3QFast_eq (fs : List ℕ) (n J2 L u v : ℕ) (eu ev : ℤ) :
    w6KL3QFast fs n J2 L u v (exactDInv fs (2 * u) n J2) (exactDInv fs (2 * v) n J2)
      (pow2Num eu) (pow2Den eu) (pow2Num ev) (pow2Den ev) =
    w6KL3Q fs n J2 L u v eu ev := rfl

def coeffPTRQ (fs : List ℕ) (n J2 J2p a b : ℕ) (er ec eiap eibp : ℤ) : QInt :=
  let sgn : ℤ := if (a + b + J2) % 2 == 0 then 1 else -1
  let rs : ℤ := racahRec fs (2 * a) n J2 (2 * b) n J2p
  let num : ℤ := sgn * ((J2 + 1 : ℕ) : ℤ) * (pow2Num eiap : ℤ) * (pow2Num eibp : ℤ) * (pow2Den er : ℤ) * (pow2Den ec : ℤ) * rs
  let den : ℕ := exactDInv fs (2 * a) n J2 * exactDInv fs (2 * b) n J2 * pow2Den eiap * pow2Den eibp * pow2Num er * pow2Num ec
  QInt.mkPos num den

def coeffPTRQFast (fs : List ℕ) (n J2 J2p a b dInvA dInvB pNr pDr pNc pDc : ℕ) (eiap eibp : ℤ) : QInt :=
  let sgn : ℤ := if (a + b + J2) % 2 == 0 then 1 else -1
  let rs : ℤ := racahRec fs (2 * a) n J2 (2 * b) n J2p
  let num : ℤ := sgn * ((J2 + 1 : ℕ) : ℤ) * (pow2Num eiap : ℤ) * (pow2Num eibp : ℤ) * (pDr : ℤ) * (pDc : ℤ) * rs
  let den : ℕ := dInvA * dInvB * pow2Den eiap * pow2Den eibp * pNr * pNc
  QInt.mkPos num den

lemma coeffPTRQFast_eq (fs : List ℕ) (n J2 J2p a b : ℕ) (er ec eiap eibp : ℤ) :
    coeffPTRQFast fs n J2 J2p a b (exactDInv fs (2 * a) n J2) (exactDInv fs (2 * b) n J2)
      (pow2Num er) (pow2Den er) (pow2Num ec) (pow2Den ec) eiap eibp =
    coeffPTRQ fs n J2 J2p a b er ec eiap eibp := rfl

lemma coeffPTRQ_toReal (n J2 J2p r c : ℕ) (hJ2 : J2 ∈ J2List n)
    (hr : r < (jsList n J2).length) (hc : c < (jsList n J2).length) (er ec eiap eibp : ℤ) :
    (coeffPTRQ (factList (3 * n + 2)) n J2 J2p (getNat0 (jsList n J2) r) (getNat0 (jsList n J2) c) er ec eiap eibp).toReal =
      (if (getNat0 (jsList n J2) r + getNat0 (jsList n J2) c + J2) % 2 = 0 then (1 : ℝ) else -1) *
      ((J2 + 1 : ℕ) : ℝ) *
      (exactD (2 * getNat0 (jsList n J2) r) n J2).toReal *
      (exactD (2 * getNat0 (jsList n J2) c) n J2).toReal *
      (exactRacahSum (2 * getNat0 (jsList n J2) r) n J2 (2 * getNat0 (jsList n J2) c) n J2p).toReal *
      (pow2Z eiap * pow2Z eibp) / (pow2Z er * pow2Z ec) := by
  set a := getNat0 (jsList n J2) r
  set b := getNat0 (jsList n J2) c
  obtain ⟨_, _, hJ2le, _⟩ := jIdxOf_spec n J2 hJ2
  obtain ⟨ha_le, _, hta⟩ := jsList_mem_props n J2 a hJ2 (getNat0_jsList_mem n J2 r hr)
  obtain ⟨hb_le, _, htb⟩ := jsList_mem_props n J2 b hJ2 (getNat0_jsList_mem n J2 c hc)
  obtain ⟨hda_pos, hda_eq⟩ := exactDInv_spec (3 * n + 2) (2 * a) n J2 hta (by omega)
  obtain ⟨hdb_pos, hdb_eq⟩ := exactDInv_spec (3 * n + 2) (2 * b) n J2 htb (by omega)
  have hrac := racahRec_toReal (3 * n + 2) (2 * a) n J2 (2 * b) n J2p (by omega)
  have h1p := pow2Num_pos er; have h2p := pow2Num_pos ec
  have h3p := pow2Den_pos eiap; have h4p := pow2Den_pos eibp
  have h5p := pow2Den_pos er; have h6p := pow2Den_pos ec
  have hden : 0 < exactDInv (factList (3 * n + 2)) (2 * a) n J2 * exactDInv (factList (3 * n + 2)) (2 * b) n J2 *
      pow2Den eiap * pow2Den eibp * pow2Num er * pow2Num ec := by
    repeat apply Nat.mul_pos
    all_goals assumption
  unfold coeffPTRQ pow2Z
  rw [QInt.mkPos_toReal _ _ hden, hda_eq, hdb_eq, ← hrac]
  have hsgn : (if ((a + b + J2) % 2 == 0) = true then (1 : ℝ) else -1) =
      if (a + b + J2) % 2 = 0 then (1 : ℝ) else -1 := by
    by_cases h : (a + b + J2) % 2 = 0 <;> simp [h]
  have hda_ne : (exactDInv (factList (3 * n + 2)) (2 * a) n J2 : ℝ) ≠ 0 := by positivity
  have hdb_ne : (exactDInv (factList (3 * n + 2)) (2 * b) n J2 : ℝ) ≠ 0 := by positivity
  have h1ne : (pow2Num er : ℝ) ≠ 0 := by positivity
  have h2ne : (pow2Num ec : ℝ) ≠ 0 := by positivity
  have h3ne : (pow2Den eiap : ℝ) ≠ 0 := by positivity
  have h4ne : (pow2Den eibp : ℝ) ≠ 0 := by positivity
  have h5ne : (pow2Den er : ℝ) ≠ 0 := by positivity
  have h6ne : (pow2Den ec : ℝ) ≠ 0 := by positivity
  push_cast
  rw [hsgn]
  field_simp [hda_ne, hdb_ne, h1ne, h2ne, h3ne, h4ne, h5ne, h6ne]

-- ============================================================
-- 4. Per-`J2` Pure-Kernel Checker (`checkJ2Witness`) & Soundness
-- ============================================================

def buildQIntRows (fs : List ℕ) (n J2 : ℕ) (js : List ℕ) (shifts : List ℤ) : List (List ℤ) :=
  let m := js.length
  let ph := ph3Int n J2
  -- Compute upper triangle `ia ≤ ib` using `racahRec` (half the evaluations!)
  let upper : List (List ℤ) :=
    (List.range m).map fun ia =>
      let a := getNat0 js ia
      let sa := getInt0 shifts ia
      (List.range (m - ia)).map fun d =>
        let ib := ia + d
        let b := getNat0 js ib
        let sb := getInt0 shifts ib
        ph * sa * sb * racahRec fs n n (2 * a) n J2 (2 * b)
  (List.range m).map fun ia =>
    (List.range m).map fun ib =>
      if ia ≤ ib then getInt0 (getRow0 upper ia) (ib - ia)
      else getInt0 (getRow0 upper ib) (ia - ib)

lemma buildQIntRows_spec (n J2 : ℕ) (hJ2 : J2 ∈ J2List n) (eList : List ℤ)
    (heLen : eList.length = (jsList n J2).length) :
    let fs := factList (3 * n + 2)
    let js := jsList n J2
    let eMin := listMinInt eList
    let shifts := (List.range js.length).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
    let Q := buildQIntRows fs n J2 js shifts
    (∀ ia < js.length, (getRow0 Q ia).length = js.length) ∧
    ∀ ia < js.length, ∀ ib < js.length,
      (pow2Z eMin) ^ 2 * (getMat0 Q ia ib : ℝ) =
        QHatR (fun J2' ia' => pow2Z (if J2' = J2 then getInt0 eList ia' else 0)) n J2 ia ib := by
  obtain ⟨_, _, hJ2le, _⟩ := jIdxOf_spec n J2 hJ2
  set fs := factList (3 * n + 2)
  set js := jsList n J2
  set m := js.length
  set eMin := listMinInt eList
  set shifts := (List.range m).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
  have hshift_eq : ∀ ia < m, getInt0 shifts ia = ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ) := by
    intro ia hia
    unfold shifts
    rw [getInt0_map _ (List.range m) ia (by simp [hia]), List.getElem_range]
  constructor
  · intro ia hia
    unfold buildQIntRows
    rw [getRow0_map _ (List.range js.length) ia (by rw [List.length_range]; exact hia), List.length_map, List.length_range]
  · intro ia hia ib hib
    unfold buildQIntRows getMat0
    dsimp only
    rw [getRow0_map _ (List.range js.length) ia (by rw [List.length_range]; exact hia)]
    simp only [List.getElem_range]
    rw [getInt0_map _ (List.range js.length) ib (by rw [List.length_range]; exact hib)]
    simp only [List.getElem_range]
    have hpow : ∀ i < m, pow2Z (getInt0 eList i) = pow2Z eMin * ((2 ^ (getInt0 eList i - eMin).toNat : ℕ) : ℝ) := by
      intro i hi
      exact pow2Z_eq_shift eMin (getInt0 eList i) (listMinInt_le eList i (by omega))
    have hrac_symm : ∀ i j, exactRacahSum n n (2 * getNat0 js i) n J2 (2 * getNat0 js j) =
        exactRacahSum n n (2 * getNat0 js j) n J2 (2 * getNat0 js i) := by
      intro i j
      unfold exactRacahSum
      set x := 2 * getNat0 js i; set y := 2 * getNat0 js j
      have ht : (triOk n n x && triOk n J2 y && triOk n n y && triOk n J2 x) =
                (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y) := by
        cases triOk n n x <;> cases triOk n J2 y <;> cases triOk n n y <;> cases triOk n J2 x <;> rfl
      have hm : max (max ((n + n + x) / 2) ((n + J2 + y) / 2)) (max ((n + n + y) / 2) ((n + J2 + x) / 2)) =
                max (max ((n + n + y) / 2) ((n + J2 + x) / 2)) (max ((n + n + x) / 2) ((n + J2 + y) / 2)) := by omega
      have hu2 : (n + x + J2 + y) / 2 = (n + y + J2 + x) / 2 := by congr 1; ring
      have hu3 : (x + n + y + n) / 2 = (y + n + x + n) / 2 := by congr 1; ring
      rw [ht]; cases (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y)
      · rfl
      · simp only [↓reduceIte, hm, hu2, hu3]; split_ifs
        · congr 1; funext acc dt; congr 2 <;> (congr 1; ring)
        · rfl
    by_cases hle : ia ≤ ib
    · simp only [hle, ↓reduceIte]
      rw [getRow0_map _ (List.range js.length) ia (by rw [List.length_range]; exact hia)]
      simp only [List.getElem_range]
      rw [getInt0_map _ (List.range (js.length - ia)) (ib - ia) (by rw [List.length_range]; omega)]
      simp only [List.getElem_range]
      have hadd : ia + (ib - ia) = ib := by omega
      rw [hadd, hshift_eq ia hia, hshift_eq ib hib]
      unfold QHatR
      simp only [↓reduceIte]
      rw [hpow ia hia, hpow ib hib, ← ph3Int_toReal n J2,
          ← racahRec_toReal (3 * n + 2) n n (2 * getNat0 js ia) n J2 (2 * getNat0 js ib) (by omega)]
      push_cast; ring
    · simp only [hle, ↓reduceIte]
      rw [getRow0_map _ (List.range js.length) ib (by rw [List.length_range]; exact hib)]
      simp only [List.getElem_range]
      rw [getInt0_map _ (List.range (js.length - ib)) (ia - ib) (by rw [List.length_range]; omega)]
      simp only [List.getElem_range]
      have hadd : ib + (ia - ib) = ia := by omega
      rw [hadd, hshift_eq ia hia, hshift_eq ib hib]
      unfold QHatR
      simp only [↓reduceIte]
      rw [hpow ia hia, hpow ib hib, ← ph3Int_toReal n J2, hrac_symm ia ib,
          ← racahRec_toReal (3 * n + 2) n n (2 * getNat0 js ib) n J2 (2 * getNat0 js ia) (by omega)]
      push_cast; ring

/-- Sub-check 1: verifies `W_M23 == M23Hat` via symmetric integer matmul `Q * diag(ws) * Q`. -/
def checkM23 (m : ℕ) (eMin : ℤ) (d_ws : ℕ) (ws_opt : Option (List ℤ))
    (Q : List (List ℤ)) (W_M23 : SMat) : Bool :=
  if d_ws == 0 then false
  else match ws_opt with
  | none => false
  | some ws_int =>
    let QW : List (List ℤ) :=
      (List.range m).map fun ia =>
        let rowQ := getRow0 Q ia
        (List.range m).map fun ic => getInt0 rowQ ic * getInt0 ws_int ic
    let numP : ℤ := ((pow2Num eMin ^ 4 : ℕ) : ℤ)
    let denP : ℤ := (((pow2Den eMin ^ 4) * d_ws : ℕ) : ℤ)
    let wDen : ℤ := (W_M23.den : ℤ)
    -- Check dimensions, symmetric upper triangle `ia ≤ ib`, and symmetry of `W_M23`:
    let symOk := (W_M23.rows.length == m) && (List.range m).all fun ia =>
      let rowW := getRow0 W_M23.rows ia
      (rowW.length == m) &&
      (List.range m).all fun ib => getInt0 rowW ib == W_M23.entryInt ib ia
    symOk &&
    (List.range m).all fun ia =>
      let rowQW := getRow0 QW ia
      let rowW := getRow0 W_M23.rows ia
      (List.range (m - ia)).all fun d =>
        let ib := ia + d
        let raw := dotZip rowQW (getRow0 Q ib)
        raw * numP * wDen == getInt0 rowW ib * denP

def scaleListOpt (D : ℕ) : List QInt → Option (List ℤ)
  | [] => some []
  | q :: qs =>
    match QInt.scaleToCommon D q, scaleListOpt D qs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

lemma scaleListOpt_sound (D : ℕ) (hD : 0 < D) (qs : List QInt) (vs : List ℤ)
    (h : scaleListOpt D qs = some vs) :
    vs.length = qs.length ∧ ∀ i < qs.length, (getQInt0 qs i).toReal = (getInt0 vs i : ℝ) / (D : ℝ) := by
  induction qs generalizing vs with
  | nil =>
    simp only [scaleListOpt, Option.some.injEq] at h
    subst h; exact ⟨rfl, fun _ hi => by simp at hi⟩
  | cons q qs ih =>
    unfold scaleListOpt at h
    cases hs : QInt.scaleToCommon D q with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      cases hl : scaleListOpt D qs with
      | none => rw [hl] at h; cases h
      | some vs' =>
        rw [hl] at h
        have hv : vs = v :: vs' := (Option.some.inj h).symm
        subst hv
        obtain ⟨hlen, hrest⟩ := ih vs' hl
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact QInt.scaleToCommon_sound D hD q v hs
        | succ k => exact hrest k (by simp at hi; omega)

lemma checkM23_sound (n J2 : ℕ) (hJ2 : J2 ∈ J2List n) (eList : List ℤ)
    (heLen : eList.length = (jsList n J2).length) (p2 : ℕ → ℕ → ℝ)
    (hp2 : ∀ ia < (jsList n J2).length, p2 J2 ia = pow2Z (getInt0 eList ia))
    (d_ws : ℕ) (W_M23 : SMat) :
    let fs := factList (3 * n + 2)
    let js := jsList n J2
    let m := js.length
    let eMin := listMinInt eList
    let shifts := (List.range m).map fun ia => ((2 ^ (getInt0 eList ia - eMin).toNat : ℕ) : ℤ)
    let Q := buildQIntRows fs n J2 js shifts
    let wsQs := (List.range m).map fun ic =>
      let a := getNat0 js ic
      let wq := wHatQ fs n J2 a (getInt0 eList ic)
      QInt.mkPos (wq.num * s12Int n a) wq.den
    checkM23 m eMin d_ws (scaleListOpt d_ws wsQs) Q W_M23 = true →
    W_M23.rows.length = m ∧
    (∀ ia < m, (getRow0 W_M23.rows ia).length = m) ∧
    ∀ ia < m, ∀ ib < m, M23HatR p2 n J2 ia ib = W_M23.toReal ia ib := by
  intro fs js m eMin shifts Q wsQs hchk
  unfold checkM23 at hchk
  by_cases hd0 : d_ws = 0
  · simp [hd0] at hchk
  have hd_pos : 0 < d_ws := by omega
  have hbeq0 : (d_ws == 0) = false := beq_false_of_ne hd0
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hsc : scaleListOpt d_ws wsQs with
  | none => rw [hsc] at hchk; simp at hchk
  | some ws_int =>
    rw [hsc] at hchk
    obtain ⟨hws_len, hws_val⟩ := scaleListOpt_sound d_ws hd_pos wsQs ws_int hsc
    obtain ⟨hQ_len, hQ_val⟩ := buildQIntRows_spec n J2 hJ2 eList heLen
    rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.all_eq_true] at hchk
    obtain ⟨⟨hW_rows, hsym_all⟩, htri_all⟩ := hchk
    have hW_len : ∀ ia < m, (getRow0 W_M23.rows ia).length = m := by
      intro ia hia
      have h := hsym_all ia (List.mem_range.mpr hia)
      rw [Bool.and_eq_true] at h; simpa using h.1
    have hW_sym : ∀ ia < m, ∀ ib < m, W_M23.entryInt ia ib = W_M23.entryInt ib ia := by
      intro ia hia ib hib
      have h := hsym_all ia (List.mem_range.mpr hia)
      rw [Bool.and_eq_true, List.all_eq_true] at h
      have h2 := h.2 ib (List.mem_range.mpr hib)
      simpa [SMat.entryInt, getMat0] using h2
    refine ⟨hW_rows, hW_len, ?_⟩
    have hQ_p2 : ∀ ia < m, ∀ ib < m, QHatR p2 n J2 ia ib = (pow2Z eMin) ^ 2 * (getMat0 Q ia ib : ℝ) := by
      intro ia hia ib hib
      rw [hQ_val ia hia ib hib]
      unfold QHatR
      simp only [↓reduceIte]
      rw [hp2 ia hia, hp2 ib hib]
    have hws_p2 : ∀ ic < m, wHatR p2 n J2 ic * s12R n (getNat0 js ic) = (getInt0 ws_int ic : ℝ) / (d_ws : ℝ) := by
      intro ic hic
      have h1 := hws_val ic (by unfold wsQs; simp [hic])
      have hq : getQInt0 wsQs ic = QInt.mkPos ((wHatQ fs n J2 (getNat0 js ic) (getInt0 eList ic)).num * s12Int n (getNat0 js ic))
          (wHatQ fs n J2 (getNat0 js ic) (getInt0 eList ic)).den := by
        unfold wsQs
        rw [getQInt0_map _ (List.range m) ic (by rw [List.length_range]; exact hic)]; simp
      rw [hq] at h1
      have hw := (wHatQ_toReal n J2 hJ2 (getInt0 eList ic) (getNat0 js ic) (getNat0_jsList_mem n J2 ic hic)).1
      rw [← h1, QInt.mkPos_toReal _ _ (QInt.den_pos _)]
      unfold wHatR; rw [hp2 ic hic, ← hw, ← s12Int_toReal n (getNat0 js ic)]
      unfold QInt.toReal; push_cast; ring
    have hupper : ∀ ia < m, ∀ ib < m, ia ≤ ib → M23HatR p2 n J2 ia ib = W_M23.toReal ia ib := by
      intro ia hia ib hib hle
      have hrow := htri_all ia (List.mem_range.mpr hia)
      rw [List.all_eq_true] at hrow
      have hcell := hrow (ib - ia) (List.mem_range.mpr (by omega))
      have hadd : ia + (ib - ia) = ib := by omega
      rw [hadd] at hcell
      set QW : List (List ℤ) :=
        (List.range m).map fun ia' =>
          let rowQ := getRow0 Q ia'
          (List.range m).map fun ic => getInt0 rowQ ic * getInt0 ws_int ic
      have hcellZ : dotZip (getRow0 QW ia) (getRow0 Q ib) * ((pow2Num eMin ^ 4 : ℕ) : ℤ) * (W_M23.den : ℤ) =
          getInt0 (getRow0 W_M23.rows ia) ib * (((pow2Den eMin ^ 4) * d_ws : ℕ) : ℤ) := by
        simpa [QW] using hcell
      have hlenQW : (getRow0 QW ia).length ≤ m := by
        unfold QW; rw [getRow0_map _ (List.range m) ia (by simp [hia]), List.length_map, List.length_range]
      have hlenQb : (getRow0 Q ib).length ≤ m := le_of_eq (hQ_len ib hib)
      rw [dotZip_eq_fin_sum m _ _ hlenQW hlenQb] at hcellZ
      have hdot_eq : (∑ ic : Fin m, getInt0 (getRow0 QW ia) ic.val * getInt0 (getRow0 Q ib) ic.val) =
          ∑ ic : Fin m, getMat0 Q ia ic.val * getInt0 ws_int ic.val * getMat0 Q ic.val ib := by
        refine Finset.sum_congr rfl fun ic _ => ?_
        have hqwi : getInt0 (getRow0 QW ia) ic.val = getMat0 Q ia ic.val * getInt0 ws_int ic.val := by
          unfold QW getMat0
          rw [getRow0_map _ (List.range m) ia (by simp [hia])]
          simp only [List.getElem_range]
          rw [getInt0_map _ (List.range m) ic.val (by simp [ic.isLt])]
          simp only [List.getElem_range]
        have hqsym : getMat0 Q ic.val ib = getMat0 Q ib ic.val := by
          have h1R := hQ_p2 ic.val ic.isLt ib hib
          have h2R := hQ_p2 ib hib ic.val ic.isLt
          have hqsymR : QHatR p2 n J2 ic.val ib = QHatR p2 n J2 ib ic.val := by
            unfold QHatR
            have hr : exactRacahSum n n (2 * getNat0 js ic.val) n J2 (2 * getNat0 js ib) =
                      exactRacahSum n n (2 * getNat0 js ib) n J2 (2 * getNat0 js ic.val) := by
              unfold exactRacahSum
              set x := 2 * getNat0 js ic.val; set y := 2 * getNat0 js ib
              have ht : (triOk n n x && triOk n J2 y && triOk n n y && triOk n J2 x) =
                        (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y) := by
                cases triOk n n x <;> cases triOk n J2 y <;> cases triOk n n y <;> cases triOk n J2 x <;> rfl
              have hm : max (max ((n + n + x) / 2) ((n + J2 + y) / 2)) (max ((n + n + y) / 2) ((n + J2 + x) / 2)) =
                        max (max ((n + n + y) / 2) ((n + J2 + x) / 2)) (max ((n + n + x) / 2) ((n + J2 + y) / 2)) := by omega
              have hu2 : (n + x + J2 + y) / 2 = (n + y + J2 + x) / 2 := by congr 1; ring
              have hu3 : (x + n + y + n) / 2 = (y + n + x + n) / 2 := by congr 1; ring
              rw [ht]; cases (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y)
              · rfl
              · simp only [↓reduceIte, hm, hu2, hu3]; split_ifs
                · congr 1; funext acc dt; congr 2 <;> (congr 1; ring)
                · rfl
            rw [hr]; ring
          have hp2_ne : (pow2Z eMin) ^ 2 ≠ 0 := pow_ne_zero 2 (pow2Z_ne_zero eMin)
          have hmulR : (pow2Z eMin) ^ 2 * (getMat0 Q ic.val ib : ℝ) = (pow2Z eMin) ^ 2 * (getMat0 Q ib ic.val : ℝ) := by
            linarith
          have hR : (getMat0 Q ic.val ib : ℝ) = (getMat0 Q ib ic.val : ℝ) := mul_left_cancel₀ hp2_ne hmulR
          exact_mod_cast hR
        rw [hqwi, hqsym]; rfl
      rw [hdot_eq] at hcellZ
      have hcellR : (∑ ic : Fin m, (getMat0 Q ia ic.val : ℝ) * (getInt0 ws_int ic.val : ℝ) * (getMat0 Q ic.val ib : ℝ)) *
          ((pow2Num eMin : ℝ) ^ 4) * (W_M23.den : ℝ) =
          (W_M23.entryInt ia ib : ℝ) * (((pow2Den eMin : ℝ) ^ 4) * (d_ws : ℝ)) := by
        unfold SMat.entryInt getMat0; exact_mod_cast hcellZ
      unfold M23HatR SMat.toReal
      have hsumR : (∑ ic : Fin m, QHatR p2 n J2 ia ic.val * wHatR p2 n J2 ic.val * s12R n (getNat0 js ic.val) * QHatR p2 n J2 ic.val ib) =
          ((pow2Num eMin : ℝ) ^ 4 / (((pow2Den eMin : ℝ) ^ 4) * (d_ws : ℝ))) *
          ∑ ic : Fin m, (getMat0 Q ia ic.val : ℝ) * (getInt0 ws_int ic.val : ℝ) * (getMat0 Q ic.val ib : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ic _ => ?_
        rw [hQ_p2 ia hia ic.val ic.isLt, hQ_p2 ic.val ic.isLt ib hib]
        have hws' := hws_p2 ic.val ic.isLt
        have hre : (pow2Z eMin) ^ 2 * (getMat0 Q ia ic.val : ℝ) * wHatR p2 n J2 ic.val * s12R n (getNat0 js ic.val) *
            ((pow2Z eMin) ^ 2 * (getMat0 Q ic.val ib : ℝ)) =
            (pow2Z eMin) ^ 4 * (getMat0 Q ia ic.val : ℝ) * (wHatR p2 n J2 ic.val * s12R n (getNat0 js ic.val)) * (getMat0 Q ic.val ib : ℝ) := by ring
        rw [hre, hws']
        unfold pow2Z
        have hdn : (pow2Den eMin : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (pow2Den_pos eMin))
        have hdw : (d_ws : ℝ) ≠ 0 := by positivity
        field_simp [hdn, hdw]
      rw [hsumR]
      have hdw : ((pow2Den eMin : ℝ) ^ 4 * (d_ws : ℝ)) ≠ 0 := by
        have hdn := pow2Den_pos eMin; positivity
      have hwne := W_M23.den_cast_ne_zero
      rw [div_mul_eq_mul_div, div_eq_div_iff hdw hwne]
      linarith
    intro ia hia ib hib
    by_cases hle : ia ≤ ib
    · exact hupper ia hia ib hib hle
    · have hle' : ib ≤ ia := by omega
      have hmsym : M23HatR p2 n J2 ia ib = M23HatR p2 n J2 ib ia := by
        unfold M23HatR
        refine Finset.sum_congr rfl fun ic _ => ?_
        rw [hQ_p2 ia hia ic.val ic.isLt, hQ_p2 ic.val ic.isLt ib hib,
            hQ_p2 ib hib ic.val ic.isLt, hQ_p2 ic.val ic.isLt ia hia]
        have hq1 : QHatR p2 n J2 ia ic.val = QHatR p2 n J2 ic.val ia := by
          unfold QHatR; simp only [mul_comm, mul_left_comm]
          have hr : exactRacahSum n n (2 * getNat0 js ia) n J2 (2 * getNat0 js ic.val) =
                    exactRacahSum n n (2 * getNat0 js ic.val) n J2 (2 * getNat0 js ia) := by
            unfold exactRacahSum
            set x := 2 * getNat0 js ia; set y := 2 * getNat0 js ic.val
            have ht : (triOk n n x && triOk n J2 y && triOk n n y && triOk n J2 x) =
                      (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y) := by
              cases triOk n n x <;> cases triOk n J2 y <;> cases triOk n n y <;> cases triOk n J2 x <;> rfl
            have hm : max (max ((n + n + x) / 2) ((n + J2 + y) / 2)) (max ((n + n + y) / 2) ((n + J2 + x) / 2)) =
                      max (max ((n + n + y) / 2) ((n + J2 + x) / 2)) (max ((n + n + x) / 2) ((n + J2 + y) / 2)) := by omega
            have hu2 : (n + x + J2 + y) / 2 = (n + y + J2 + x) / 2 := by congr 1; ring
            have hu3 : (x + n + y + n) / 2 = (y + n + x + n) / 2 := by congr 1; ring
            rw [ht]; cases (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y)
            · rfl
            · simp only [↓reduceIte, hm, hu2, hu3]; split_ifs
              · congr 1; funext acc dt; congr 2 <;> (congr 1; ring)
              · rfl
          rw [hr]
        have hq2 : QHatR p2 n J2 ic.val ib = QHatR p2 n J2 ib ic.val := by
          unfold QHatR; simp only [mul_comm, mul_left_comm]
          have hr : exactRacahSum n n (2 * getNat0 js ic.val) n J2 (2 * getNat0 js ib) =
                    exactRacahSum n n (2 * getNat0 js ib) n J2 (2 * getNat0 js ic.val) := by
            unfold exactRacahSum
            set x := 2 * getNat0 js ic.val; set y := 2 * getNat0 js ib
            have ht : (triOk n n x && triOk n J2 y && triOk n n y && triOk n J2 x) =
                      (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y) := by
              cases triOk n n x <;> cases triOk n J2 y <;> cases triOk n n y <;> cases triOk n J2 x <;> rfl
            have hm : max (max ((n + n + x) / 2) ((n + J2 + y) / 2)) (max ((n + n + y) / 2) ((n + J2 + x) / 2)) =
                      max (max ((n + n + y) / 2) ((n + J2 + x) / 2)) (max ((n + n + x) / 2) ((n + J2 + y) / 2)) := by omega
            have hu2 : (n + x + J2 + y) / 2 = (n + y + J2 + x) / 2 := by congr 1; ring
            have hu3 : (x + n + y + n) / 2 = (y + n + x + n) / 2 := by congr 1; ring
            rw [ht]; cases (triOk n n y && triOk n J2 x && triOk n n x && triOk n J2 y)
            · rfl
            · simp only [↓reduceIte, hm, hu2, hu3]; split_ifs
              · congr 1; funext acc dt; congr 2 <;> (congr 1; ring)
              · rfl
          rw [hr]
        rw [← hQ_p2 ia hia ic.val ic.isLt, ← hQ_p2 ic.val ic.isLt ib hib,
            ← hQ_p2 ib hib ic.val ic.isLt, ← hQ_p2 ic.val ic.isLt ia hia, hq1, hq2]; ring
      rw [hmsym, hupper ib hib ia hia hle']
      unfold SMat.toReal; rw [hW_sym ib hib ia hia]

/-- Sub-check 2: verifies `Z_PTR - Z_PTRComp == W_DPTR` for a parity block. -/
def checkDiffSMat (mp : ℕ) (A B W : SMat) : Bool :=
  let dA : ℤ := (A.den : ℤ)
  let dB : ℤ := (B.den : ℤ)
  let dW : ℤ := (W.den : ℤ)
  let dAB : ℤ := dA * dB
  (List.range mp).all fun r =>
    let rA := getRow0 A.rows r
    let rB := getRow0 B.rows r
    let rW := getRow0 W.rows r
    (List.range mp).all fun c =>
      (getInt0 rA c * dB - getInt0 rB c * dA) * dW == getInt0 rW c * dAB

lemma checkDiffSMat_sound (mp : ℕ) (A B W : SMat) (h : checkDiffSMat mp A B W = true) :
    ∀ r < mp, ∀ c < mp, A.toReal r c - B.toReal r c = W.toReal r c := by
  intro r hr c hc
  unfold checkDiffSMat at h
  rw [List.all_eq_true] at h
  have h1 := h r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.mpr hc)
  have hz : (A.entryInt r c * (B.den : ℤ) - B.entryInt r c * (A.den : ℤ)) * (W.den : ℤ) =
      W.entryInt r c * ((A.den : ℤ) * (B.den : ℤ)) := by
    simpa [SMat.entryInt, getMat0] using h2
  have hR : ((A.entryInt r c : ℝ) * (B.den : ℝ) - (B.entryInt r c : ℝ) * (A.den : ℝ)) * (W.den : ℝ) =
      (W.entryInt r c : ℝ) * ((A.den : ℝ) * (B.den : ℝ)) := by exact_mod_cast hz
  unfold SMat.toReal
  have ha := A.den_cast_ne_zero; have hb := B.den_cast_ne_zero; have hw := W.den_cast_ne_zero
  field_simp [ha, hb, hw]
  linarith

/-- Sub-check 3: verifies `delta_obj(J2) == w_dobj`. -/
def checkDeltaObj (n K m : ℕ) (wHatInvList : List QInt) (Z_PMM Z_MMM : SMat)
    (d_dobj : ℕ) (w_dobj : QInt) : Bool :=
  if d_dobj == 0 then false
  else
    let terms : List QInt :=
      (List.range m).flatMap fun r =>
        let wi := getQInt0 wHatInvList r
        let t1 := QInt.mkPos (Z_PMM.entryInt r r * (K : ℤ) * wi.num) (Z_PMM.den * (n + 1) * wi.den)
        let t2 := QInt.mkPos (Z_MMM.entryInt r r * (((n + 1 : ℕ) : ℤ) - 3 * (K : ℤ)) * wi.num) (Z_MMM.den * (n + 1) * wi.den)
        [t1, t2]
    match QInt.sumToCommon d_dobj terms with
    | none => false
    | some tot => QInt.eqBool (QInt.mkPos tot d_dobj) w_dobj

private lemma list_sum_flatMap_pair {α : Type*} (l : List α) (f g : α → ℝ) :
    ((l.flatMap fun x => [f x, g x]).sum) = (l.map fun x => f x + g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.sum_append, List.sum_nil, add_zero, ih]

private lemma list_map_range_sum (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
        Fin.sum_univ_castSucc, ih]
    simp

lemma checkDeltaObj_sound {n d K : ℕ} (D : SDP3DualCert n d K) (J2 : ℕ) (hJ2 : J2 ∈ J2List n)
    (eList : List ℤ) (hp2 : ∀ ia < (jsList n J2).length, D.p2 J2 ia = pow2Z (getInt0 eList ia))
    (Z_PMM Z_MMM : SMat)
    (hPMM : ∀ r : Fin (jsList n J2).length, Z_PMM.toReal r.val r.val = D.Z_CompPMM J2 r r)
    (hMMM : ∀ r : Fin (jsList n J2).length, Z_MMM.toReal r.val r.val = D.Z_CompMMM J2 r r)
    (d_dobj : ℕ) (w_dobj : QInt) :
    let fs := factList (3 * n + 2)
    let js := jsList n J2
    let wHatInvList := (List.range js.length).map fun ia => wHatInvQ fs n J2 (getNat0 js ia) (getInt0 eList ia)
    checkDeltaObj n K js.length wHatInvList Z_PMM Z_MMM d_dobj w_dobj = true →
    D.delta_obj J2 = w_dobj.toReal := by
  intro fs js wHatInvList hchk
  unfold checkDeltaObj at hchk
  by_cases hd0 : d_dobj = 0
  · simp [hd0] at hchk
  have hd_pos : 0 < d_dobj := by omega
  have hbeq0 : (d_dobj == 0) = false := beq_false_of_ne hd0
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hchk
  set terms : List QInt :=
    (List.range js.length).flatMap fun r =>
      let wi := getQInt0 wHatInvList r
      let t1 := QInt.mkPos (Z_PMM.entryInt r r * (K : ℤ) * wi.num) (Z_PMM.den * (n + 1) * wi.den)
      let t2 := QInt.mkPos (Z_MMM.entryInt r r * (((n + 1 : ℕ) : ℤ) - 3 * (K : ℤ)) * wi.num) (Z_MMM.den * (n + 1) * wi.den)
      [t1, t2]
  cases hs : QInt.sumToCommon d_dobj terms with
  | none => rw [hs] at hchk; simp at hchk
  | some tot =>
    rw [hs] at hchk
    have heq := QInt.eqBool_sound _ _ hchk
    rw [QInt.mkPos_toReal tot d_dobj hd_pos] at heq
    have hsum := QInt.sumToCommon_sound d_dobj hd_pos terms tot hs
    rw [← heq, ← hsum]
    unfold terms
    rw [List.map_flatMap]
    simp only [List.map_cons, List.map_nil]
    rw [list_sum_flatMap_pair, list_map_range_sum]
    unfold SDP3DualCert.delta_obj
    refine Finset.sum_congr rfl fun r _ => ?_
    have hwi_eq : getQInt0 wHatInvList r.val = wHatInvQ fs n J2 (getNat0 js r.val) (getInt0 eList r.val) := by
      unfold wHatInvList
      rw [getQInt0_map _ (List.range js.length) r.val (by rw [List.length_range]; exact r.isLt)]; simp
    have hwiR := (wHatQ_toReal n J2 hJ2 (getInt0 eList r.val) (getNat0 js r.val) (getNat0_jsList_mem n J2 r.val r.isLt)).2
    have hwHat : wHatR D.p2 n J2 r.val = wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2 := by
      unfold wHatR; rw [hp2 r.val r.isLt]
    have hd1 : 0 < Z_PMM.den * (n + 1) * (getQInt0 wHatInvList r.val).den :=
      Nat.mul_pos (Nat.mul_pos Z_PMM.den_pos (Nat.succ_pos n)) (QInt.den_pos _)
    have hd2 : 0 < Z_MMM.den * (n + 1) * (getQInt0 wHatInvList r.val).den :=
      Nat.mul_pos (Nat.mul_pos Z_MMM.den_pos (Nat.succ_pos n)) (QInt.den_pos _)
    rw [QInt.mkPos_toReal _ _ hd1, QInt.mkPos_toReal _ _ hd2, ← hPMM r, ← hMMM r, hwHat]
    have hwi_toR : (getQInt0 wHatInvList r.val).toReal = 1 / (wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2) := by
      rw [hwi_eq]; exact hwiR
    unfold QInt.toReal at hwi_toR
    unfold SMat.toReal
    push_cast
    have hinv : ∀ (A B C D_ R1 R2 : ℝ), R1 / R2 = 1 / D_ →
        A * B * R1 / (C * R2) = (A / C) * B * (1 / D_) := by
      intro A B C D_ R1 R2 h; calc A * B * R1 / (C * R2) = (A / C) * B * (R1 / R2) := by ring
        _ = (A / C) * B * (1 / D_) := by rw [h]
    have hpm_ne := Z_PMM.den_cast_ne_zero
    have hmm_ne := Z_MMM.den_cast_ne_zero
    have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hwi_ne := (getQInt0 wHatInvList r.val).den_cast_ne_zero
    have ht1 : (Z_PMM.entryInt r.val r.val : ℝ) * (K : ℝ) * ((getQInt0 wHatInvList r.val).num : ℝ) /
        ((Z_PMM.den : ℝ) * ((n : ℝ) + 1) * ((getQInt0 wHatInvList r.val).den : ℝ)) =
        (Z_PMM.entryInt r.val r.val : ℝ) / (Z_PMM.den : ℝ) * ((K : ℝ) / ((n : ℝ) + 1) / (wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2)) := by
      calc (Z_PMM.entryInt r.val r.val : ℝ) * (K : ℝ) * ((getQInt0 wHatInvList r.val).num : ℝ) /
            ((Z_PMM.den : ℝ) * ((n : ℝ) + 1) * ((getQInt0 wHatInvList r.val).den : ℝ))
          = ((Z_PMM.entryInt r.val r.val : ℝ) / (Z_PMM.den : ℝ)) * ((K : ℝ) / ((n : ℝ) + 1)) *
            (((getQInt0 wHatInvList r.val).num : ℝ) / ((getQInt0 wHatInvList r.val).den : ℝ)) := by field_simp [hpm_ne, hn1_ne, hwi_ne]
        _ = ((Z_PMM.entryInt r.val r.val : ℝ) / (Z_PMM.den : ℝ)) * ((K : ℝ) / ((n : ℝ) + 1)) *
            (1 / (wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2)) := by rw [hwi_toR]
        _ = _ := by ring
    have ht2 : (Z_MMM.entryInt r.val r.val : ℝ) * (((n : ℝ) + 1) - 3 * (K : ℝ)) * ((getQInt0 wHatInvList r.val).num : ℝ) /
        ((Z_MMM.den : ℝ) * ((n : ℝ) + 1) * ((getQInt0 wHatInvList r.val).den : ℝ)) =
        (Z_MMM.entryInt r.val r.val : ℝ) / (Z_MMM.den : ℝ) * ((((n : ℝ) + 1) - 3 * (K : ℝ)) / ((n : ℝ) + 1) / (wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2)) := by
      calc (Z_MMM.entryInt r.val r.val : ℝ) * (((n : ℝ) + 1) - 3 * (K : ℝ)) * ((getQInt0 wHatInvList r.val).num : ℝ) /
            ((Z_MMM.den : ℝ) * ((n : ℝ) + 1) * ((getQInt0 wHatInvList r.val).den : ℝ))
          = ((Z_MMM.entryInt r.val r.val : ℝ) / (Z_MMM.den : ℝ)) * ((((n : ℝ) + 1) - 3 * (K : ℝ)) / ((n : ℝ) + 1)) *
            (((getQInt0 wHatInvList r.val).num : ℝ) / ((getQInt0 wHatInvList r.val).den : ℝ)) := by field_simp [hmm_ne, hn1_ne, hwi_ne]
        _ = ((Z_MMM.entryInt r.val r.val : ℝ) / (Z_MMM.den : ℝ)) * ((((n : ℝ) + 1) - 3 * (K : ℝ)) / ((n : ℝ) + 1)) *
            (1 / (wRawR n J2 (getNat0 js r.val) / (pow2Z (getInt0 eList r.val)) ^ 2)) := by rw [hwi_toR]
        _ = _ := by ring
    rw [ht1, ht2]

/-- Sub-check 4: verifies `delta_c_p(J2, js[ia]) == w_dcp[ia]` for all `ia < m`. -/
def checkDeltaCP (n J2 : ℕ) (js : List ℕ) (wHatList wHatInvList : List QInt)
    (Z_C1_0 Z_C1_1 Z_PMM Z_MMM Z_PTRC_0 Z_PTRC_1 W_M23 : SMat)
    (d_TM : ℕ) (d_dcp : List ℕ) (w_dcp : List QInt) : Bool :=
  let m := js.length
  if d_TM == 0 || d_TM % Z_PMM.den != 0 || d_TM % Z_MMM.den != 0 then false
  else
    let qP : ℤ := ((d_TM / Z_PMM.den : ℕ) : ℤ)
    let qM : ℤ := ((d_TM / Z_MMM.den : ℕ) : ℤ)
    let s12s : List ℤ := js.map (s12Int n)
    let T_rows : List (List ℤ) :=
      (List.range m).map fun r =>
        let sr := getInt0 s12s r
        let rP := getRow0 Z_PMM.rows r
        let rM := getRow0 Z_MMM.rows r
        (List.range m).map fun c =>
          let sc := getInt0 s12s c;
          -(getInt0 rP c * qP) + (1 + sr * sc) * (getInt0 rM c * qM)
    let M23_cols := transposeInt m W_M23.rows
    let MT_cols : List (List ℤ) :=
      (List.range m).map fun ia =>
        let colM := getRow0 M23_cols ia
        (List.range m).map fun r => dotZip (getRow0 T_rows r) colM
    let m23Den2 : ℕ := d_TM * W_M23.den * W_M23.den
    (List.range m).all fun ia =>
      let a := getNat0 js ia
      let par := (n - a) % 2
      let wq := getQInt0 wHatList ia
      let wi := getQInt0 wHatInvList ia
      let quad : ℤ := dotZip (getRow0 M23_cols ia) (getRow0 MT_cols ia)
      let t_c1 : List QInt :=
        match posInSubFast n J2 par ia with
        | some r =>
          if par == 0 then
            [QInt.mkPos (Z_C1_0.entryInt r r * wi.num) (Z_C1_0.den * (2 * a + 1) * wi.den),
             QInt.mkPos (Z_PTRC_0.entryInt r r * wi.num) (Z_PTRC_0.den * (2 * a + 1) * wi.den)]
          else
            [QInt.mkPos (Z_C1_1.entryInt r r * wi.num) (Z_C1_1.den * (2 * a + 1) * wi.den),
             QInt.mkPos (Z_PTRC_1.entryInt r r * wi.num) (Z_PTRC_1.den * (2 * a + 1) * wi.den)]
        | none => []
      let t_pm := QInt.mkPos (-Z_PMM.entryInt ia ia * wi.num) (Z_PMM.den * (2 * a + 1) * wi.den)
      let t_mm := QInt.mkPos (Z_MMM.entryInt ia ia * wi.num) (Z_MMM.den * (2 * a + 1) * wi.den)
      let t_qd := QInt.mkPos (wq.num * quad) (wq.den * (2 * a + 1) * m23Den2)
      let d_ia := getNat0 d_dcp ia
      if d_ia == 0 then false
      else match QInt.sumToCommon d_ia (t_c1 ++ [t_pm, t_mm, t_qd]) with
      | none => false
      | some tot => QInt.eqBool (QInt.mkPos tot d_ia) (getQInt0 w_dcp ia)

lemma checkDeltaCP_sound {n d K : ℕ} (D : SDP3DualCert n d K) (J2 : ℕ) (hJ2 : J2 ∈ J2List n)
    (eList : List ℤ) (hp2 : ∀ ia < (jsList n J2).length, D.p2 J2 ia = pow2Z (getInt0 eList ia))
    (Z_C1_0 Z_C1_1 Z_PMM Z_MMM Z_PTRC_0 Z_PTRC_1 W_M23 : SMat)
    (hC1_0 : ∀ r : Fin (subList n J2 0).length, Z_C1_0.toReal r.val r.val = D.Z_Comp1 J2 0 r r)
    (hC1_1 : ∀ r : Fin (subList n J2 1).length, Z_C1_1.toReal r.val r.val = D.Z_Comp1 J2 1 r r)
    (hPTRC_0 : ∀ r : Fin (subList n J2 0).length, Z_PTRC_0.toReal r.val r.val = D.Z_PTRComp J2 0 r r)
    (hPTRC_1 : ∀ r : Fin (subList n J2 1).length, Z_PTRC_1.toReal r.val r.val = D.Z_PTRComp J2 1 r r)
    (hPMM : ∀ r c : Fin (jsList n J2).length, Z_PMM.toReal r.val c.val = D.Z_CompPMM J2 r c)
    (hMMM : ∀ r c : Fin (jsList n J2).length, Z_MMM.toReal r.val c.val = D.Z_CompMMM J2 r c)
    (hM23_len : W_M23.rows.length = (jsList n J2).length)
    (hM23 : ∀ r c : Fin (jsList n J2).length, W_M23.toReal r.val c.val = M23HatR D.p2 n J2 r.val c.val)
    (d_TM : ℕ) (d_dcp : List ℕ) (w_dcp : List QInt) :
    let fs := factList (3 * n + 2)
    let js := jsList n J2
    let wHatList := (List.range js.length).map fun ia => wHatQ fs n J2 (getNat0 js ia) (getInt0 eList ia)
    let wHatInvList := (List.range js.length).map fun ia => wHatInvQ fs n J2 (getNat0 js ia) (getInt0 eList ia)
    checkDeltaCP n J2 js wHatList wHatInvList Z_C1_0 Z_C1_1 Z_PMM Z_MMM Z_PTRC_0 Z_PTRC_1 W_M23 d_TM d_dcp w_dcp = true →
    ∀ a : ℕ, D.delta_c_p J2 a =
      match posInJs n J2 a with
      | some ia => (getQInt0 w_dcp ia).toReal
      | none => 0 := by
  intro fs js wHatList wHatInvList hchk a
  unfold checkDeltaCP at hchk
  dsimp only at hchk
  set m := js.length
  by_cases hbad : (d_TM == 0 || d_TM % Z_PMM.den != 0 || d_TM % Z_MMM.den != 0) = true
  · rw [if_pos hbad] at hchk; cases hchk
  rw [if_neg hbad] at hchk
  have hTM_pos : 0 < d_TM := by
    by_contra h0; have : d_TM = 0 := by omega
    simp [this] at hbad
  have hdvdP : d_TM % Z_PMM.den = 0 := by
    by_contra hne; have : (d_TM % Z_PMM.den != 0) = true := by simpa using hne
    simp [this] at hbad
  have hdvdM : d_TM % Z_MMM.den = 0 := by
    by_contra hne; have : (d_TM % Z_MMM.den != 0) = true := by simpa using hne
    simp [this] at hbad
  have hqP : (Z_PMM.den : ℝ) * (((d_TM / Z_PMM.den : ℕ) : ℝ)) = (d_TM : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvdP)
  have hqM : (Z_MMM.den : ℝ) * (((d_TM / Z_MMM.den : ℕ) : ℝ)) = (d_TM : ℝ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvdM)
  rw [List.all_eq_true] at hchk
  unfold SDP3DualCert.delta_c_p
  cases hp : posInJs n J2 a with
  | none => rfl
  | some ia =>
    obtain ⟨hia_lt, hia_get⟩ := (posInJs_some_iff n J2 a ia).mp hp
    have ha_eq : getNat0 js ia = a := by
      rw [getNat0_eq_getElem' js ia hia_lt]; exact hia_get
    dsimp
    rw [dif_pos hia_lt]
    have hcell := hchk ia (List.mem_range.mpr hia_lt)
    set d_ia := getNat0 d_dcp ia
    by_cases hd0 : d_ia = 0
    · simp [hd0] at hcell
    have hd_ia_pos : 0 < d_ia := by omega
    have hbeq0 : (d_ia == 0) = false := beq_false_of_ne hd0
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hcell
    -- Recover the exact quadratic form value:
    set qP : ℤ := ((d_TM / Z_PMM.den : ℕ) : ℤ)
    set qM : ℤ := ((d_TM / Z_MMM.den : ℕ) : ℤ)
    set s12s : List ℤ := js.map (s12Int n)
    set T_rows : List (List ℤ) :=
      (List.range m).map fun r =>
        let sr := getInt0 s12s r
        let rP := getRow0 Z_PMM.rows r
        let rM := getRow0 Z_MMM.rows r
        (List.range m).map fun c =>
          let sc := getInt0 s12s c;
          -(getInt0 rP c * qP) + (1 + sr * sc) * (getInt0 rM c * qM)
    set M23_cols := transposeInt m W_M23.rows
    set MT_cols : List (List ℤ) :=
      (List.range m).map fun ia' =>
        let colM := getRow0 M23_cols ia'
        (List.range m).map fun r => dotZip (getRow0 T_rows r) colM
    have hT_val : ∀ r c : Fin m,
        (getMat0 T_rows r.val c.val : ℝ) / (d_TM : ℝ) =
        -D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 js r.val) * s12R n (getNat0 js c.val)) * D.Z_CompMMM J2 r c := by
      intro r c
      unfold T_rows getMat0
      rw [getRow0_map _ (List.range m) r.val (by simp [r.isLt])]
      simp only [List.getElem_range]
      rw [getInt0_map _ (List.range m) c.val (by simp [c.isLt])]
      simp only [List.getElem_range]
      have hs_eq : ∀ k : Fin m, (getInt0 s12s k.val : ℝ) = s12R n (getNat0 js k.val) := by
        intro k; unfold s12s
        rw [getInt0_map _ js k.val k.isLt, s12Int_toReal, getNat0_eq_getElem' js k.val k.isLt]
      rw [← hPMM r c, ← hMMM r c]
      unfold SMat.toReal SMat.entryInt getMat0
      push_cast
      rw [hs_eq r, hs_eq c]
      have hTMne : (d_TM : ℝ) ≠ 0 := by positivity
      have hPne := Z_PMM.den_cast_ne_zero; have hMne := Z_MMM.den_cast_ne_zero
      have h1 : (getInt0 (getRow0 Z_PMM.rows r.val) c.val : ℝ) * ((d_TM / Z_PMM.den : ℕ) : ℝ) / (d_TM : ℝ) =
          (getInt0 (getRow0 Z_PMM.rows r.val) c.val : ℝ) / (Z_PMM.den : ℝ) := by
        rw [div_eq_div_iff hTMne hPne]
        calc _ = (getInt0 (getRow0 Z_PMM.rows r.val) c.val : ℝ) * ((Z_PMM.den : ℝ) * ((d_TM / Z_PMM.den : ℕ) : ℝ)) := by ring
          _ = (getInt0 (getRow0 Z_PMM.rows r.val) c.val : ℝ) * (d_TM : ℝ) := by rw [hqP]
      have h2 : (getInt0 (getRow0 Z_MMM.rows r.val) c.val : ℝ) * ((d_TM / Z_MMM.den : ℕ) : ℝ) / (d_TM : ℝ) =
          (getInt0 (getRow0 Z_MMM.rows r.val) c.val : ℝ) / (Z_MMM.den : ℝ) := by
        rw [div_eq_div_iff hTMne hMne]
        calc _ = (getInt0 (getRow0 Z_MMM.rows r.val) c.val : ℝ) * ((Z_MMM.den : ℝ) * ((d_TM / Z_MMM.den : ℕ) : ℝ)) := by ring
          _ = (getInt0 (getRow0 Z_MMM.rows r.val) c.val : ℝ) * (d_TM : ℝ) := by rw [hqM]
      have hqPR : (qP : ℝ) = ((d_TM / Z_PMM.den : ℕ) : ℝ) := Int.cast_natCast _
      have hqMR : (qM : ℝ) = ((d_TM / Z_MMM.den : ℕ) : ℝ) := Int.cast_natCast _
      rw [hqPR, hqMR]
      calc _ = -((getInt0 (getRow0 Z_PMM.rows r.val) c.val : ℝ) * ((d_TM / Z_PMM.den : ℕ) : ℝ) / (d_TM : ℝ)) +
            (1 + s12R n (getNat0 js r.val) * s12R n (getNat0 js c.val)) *
            ((getInt0 (getRow0 Z_MMM.rows r.val) c.val : ℝ) * ((d_TM / Z_MMM.den : ℕ) : ℝ) / (d_TM : ℝ)) := by ring
        _ = _ := by rw [h1, h2]
    have hquad_val : (dotZip (getRow0 M23_cols ia) (getRow0 MT_cols ia) : ℝ) / ((d_TM * W_M23.den * W_M23.den : ℕ) : ℝ) =
        ∑ r : Fin m, ∑ c : Fin m,
          M23HatR D.p2 n J2 r.val ia * M23HatR D.p2 n J2 c.val ia *
          (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 js r.val) * s12R n (getNat0 js c.val)) * D.Z_CompMMM J2 r c) := by
      have hlenM : (getRow0 M23_cols ia).length ≤ m := by
        unfold M23_cols; rw [length_getRow0_transposeInt m W_M23.rows ia hia_lt, hM23_len]
      have hlenMT : (getRow0 MT_cols ia).length ≤ m := by
        unfold MT_cols; rw [getRow0_map _ (List.range m) ia (by rw [List.length_range]; exact hia_lt), List.length_map, List.length_range]
      rw [dotZip_eq_fin_sum m _ _ hlenM hlenMT]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hM_r : getInt0 (getRow0 M23_cols ia) r.val = W_M23.entryInt r.val ia := by
        unfold M23_cols SMat.entryInt
        exact getMat0_transposeInt m W_M23.rows ia r.val hia_lt (by omega)
      have hMT_r : getInt0 (getRow0 MT_cols ia) r.val =
          ∑ c : Fin m, getMat0 T_rows r.val c.val * W_M23.entryInt c.val ia := by
        unfold MT_cols
        rw [getRow0_map _ (List.range m) ia (by rw [List.length_range]; exact hia_lt)]
        simp only [List.getElem_range]
        rw [getInt0_map _ (List.range m) r.val (by simp [r.isLt])]
        simp only [List.getElem_range]
        have hlenTr : (getRow0 T_rows r.val).length ≤ m := by
          unfold T_rows; rw [getRow0_map _ (List.range m) r.val (by simp [r.isLt]), List.length_map, List.length_range]
        rw [dotZip_eq_fin_sum m _ _ hlenTr hlenM]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hMc : getInt0 (getRow0 M23_cols ia) c.val = W_M23.entryInt c.val ia := by
          unfold M23_cols SMat.entryInt
          exact getMat0_transposeInt m W_M23.rows ia c.val hia_lt (by omega)
        rw [hMc]; rfl
      rw [hM_r, hMT_r]
      push_cast
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← hT_val r c, ← hM23 r ⟨ia, hia_lt⟩, ← hM23 c ⟨ia, hia_lt⟩]
      unfold SMat.toReal
      have htm_ne : (d_TM : ℝ) ≠ 0 := by positivity
      have hwm_ne := W_M23.den_cast_ne_zero
      push_cast
      field_simp [htm_ne, hwm_ne]
    -- Match the sum of the 5 `QInt` terms in `hcell`:
    have hwq_eq : getQInt0 wHatList ia = wHatQ fs n J2 a (getInt0 eList ia) := by
      unfold wHatList; rw [getQInt0_map _ (List.range m) ia (by rw [List.length_range]; exact hia_lt)]; simp [ha_eq]
    have hwi_eq : getQInt0 wHatInvList ia = wHatInvQ fs n J2 a (getInt0 eList ia) := by
      unfold wHatInvList; rw [getQInt0_map _ (List.range m) ia (by rw [List.length_range]; exact hia_lt)]; simp [ha_eq]
    obtain ⟨hwqR, hwiR⟩ := wHatQ_toReal n J2 hJ2 (getInt0 eList ia) a (by rw [← ha_eq]; exact getNat0_jsList_mem n J2 ia hia_lt)
    have hwHat : wHatR D.p2 n J2 ia = wRawR n J2 a / (pow2Z (getInt0 eList ia)) ^ 2 := by
      unfold wHatR; rw [ha_eq, hp2 ia hia_lt]
    cases hs : QInt.sumToCommon d_ia _ with
    | none => rw [hs] at hcell; simp at hcell
    | some tot =>
      rw [hs] at hcell
      have heq := QInt.eqBool_sound _ _ hcell
      rw [QInt.mkPos_toReal tot d_ia hd_ia_pos] at heq
      have hsum := QInt.sumToCommon_sound d_ia hd_ia_pos _ tot hs
      rw [← heq, ← hsum]
      simp only [ha_eq, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      -- Match each of the 3 parts (`comp1_ptrc`, `pmm_mmm_diag`, `pmm_mmm_quad`):
      have hpar_le : (n - a) % 2 = 0 ∨ (n - a) % 2 = 1 := by omega
      rw [posInSubFast_eq n J2 ((n - a) % 2) ia hJ2 hpar_le]
      have hpart1 : (match posInSub n J2 ((n - a) % 2) ia with
          | some r =>
            if hr : r < (subList n J2 ((n - a) % 2)).length then
              (D.Z_Comp1 J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩ + D.Z_PTRComp J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩) /
                (((2 * a + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia)
            else 0
          | none => 0) =
          (List.map QInt.toReal (match posInSub n J2 ((n - a) % 2) ia with
          | some r =>
            if ((n - a) % 2 == 0) = true then
              [QInt.mkPos (Z_C1_0.entryInt r r * (getQInt0 wHatInvList ia).num) (Z_C1_0.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den),
               QInt.mkPos (Z_PTRC_0.entryInt r r * (getQInt0 wHatInvList ia).num) (Z_PTRC_0.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den)]
            else
              [QInt.mkPos (Z_C1_1.entryInt r r * (getQInt0 wHatInvList ia).num) (Z_C1_1.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den),
               QInt.mkPos (Z_PTRC_1.entryInt r r * (getQInt0 wHatInvList ia).num) (Z_PTRC_1.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den)]
          | none => [])).sum := by
        cases hps : posInSub n J2 ((n - a) % 2) ia with
        | none => simp
        | some r =>
          obtain ⟨hr, _⟩ := (posInSub_some_iff n J2 ((n - a) % 2) ia r).mp hps
          dsimp
          rw [dif_pos hr]
          have hwi_toR : (getQInt0 wHatInvList ia).toReal = 1 / wHatR D.p2 n J2 ia := by
            rw [hwi_eq, hwHat]; exact hwiR
          rcases hpar_le with h0 | h1
          · have hr0 : r < (subList n J2 0).length := by rw [← h0]; exact hr
            have hC : D.Z_Comp1 J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩ = Z_C1_0.toReal r r := by
              generalize hq : (n - a) % 2 = p0 at hr ⊢
              rw [hq] at h0; subst h0; exact (hC1_0 ⟨r, hr⟩).symm
            have hP : D.Z_PTRComp J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩ = Z_PTRC_0.toReal r r := by
              generalize hq : (n - a) % 2 = p0 at hr ⊢
              rw [hq] at h0; subst h0; exact (hPTRC_0 ⟨r, hr⟩).symm
            simp only [h0, beq_self_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hd1 : 0 < Z_C1_0.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
              Nat.mul_pos (Nat.mul_pos Z_C1_0.den_pos (by omega)) (QInt.den_pos _)
            have hd2 : 0 < Z_PTRC_0.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
              Nat.mul_pos (Nat.mul_pos Z_PTRC_0.den_pos (by omega)) (QInt.den_pos _)
            rw [QInt.mkPos_toReal _ _ hd1, QInt.mkPos_toReal _ _ hd2, hC, hP]
            unfold QInt.toReal at hwi_toR
            unfold SMat.toReal
            push_cast
            have h2a_ne : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
            have hwi_ne := (getQInt0 wHatInvList ia).den_cast_ne_zero
            have hc1_ne := Z_C1_0.den_cast_ne_zero
            have hpc_ne := Z_PTRC_0.den_cast_ne_zero
            calc _ = ((Z_C1_0.entryInt r r : ℝ) / (Z_C1_0.den : ℝ) + (Z_PTRC_0.entryInt r r : ℝ) / (Z_PTRC_0.den : ℝ)) /
                  (2 * (a : ℝ) + 1) * (1 / wHatR D.p2 n J2 ia) := by rw [← div_div, div_eq_mul_one_div]
              _ = ((Z_C1_0.entryInt r r : ℝ) / (Z_C1_0.den : ℝ) + (Z_PTRC_0.entryInt r r : ℝ) / (Z_PTRC_0.den : ℝ)) /
                  (2 * (a : ℝ) + 1) * (((getQInt0 wHatInvList ia).num : ℝ) / ((getQInt0 wHatInvList ia).den : ℝ)) := by rw [← hwi_toR]
              _ = _ := by field_simp [h2a_ne, hwi_ne, hc1_ne, hpc_ne]
          · have hC : D.Z_Comp1 J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩ = Z_C1_1.toReal r r := by
              generalize hq : (n - a) % 2 = p0 at hr ⊢
              rw [hq] at h1; subst h1; exact (hC1_1 ⟨r, hr⟩).symm
            have hP : D.Z_PTRComp J2 ((n - a) % 2) ⟨r, hr⟩ ⟨r, hr⟩ = Z_PTRC_1.toReal r r := by
              generalize hq : (n - a) % 2 = p0 at hr ⊢
              rw [hq] at h1; subst h1; exact (hPTRC_1 ⟨r, hr⟩).symm
            simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            have hd1 : 0 < Z_C1_1.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
              Nat.mul_pos (Nat.mul_pos Z_C1_1.den_pos (by omega)) (QInt.den_pos _)
            have hd2 : 0 < Z_PTRC_1.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
              Nat.mul_pos (Nat.mul_pos Z_PTRC_1.den_pos (by omega)) (QInt.den_pos _)
            rw [QInt.mkPos_toReal _ _ hd1, QInt.mkPos_toReal _ _ hd2, hC, hP]
            unfold QInt.toReal at hwi_toR
            unfold SMat.toReal
            push_cast
            have h2a_ne : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
            have hwi_ne := (getQInt0 wHatInvList ia).den_cast_ne_zero
            have hc1_ne := Z_C1_1.den_cast_ne_zero
            have hpc_ne := Z_PTRC_1.den_cast_ne_zero
            calc _ = ((Z_C1_1.entryInt r r : ℝ) / (Z_C1_1.den : ℝ) + (Z_PTRC_1.entryInt r r : ℝ) / (Z_PTRC_1.den : ℝ)) /
                  (2 * (a : ℝ) + 1) * (1 / wHatR D.p2 n J2 ia) := by rw [← div_div, div_eq_mul_one_div]
              _ = ((Z_C1_1.entryInt r r : ℝ) / (Z_C1_1.den : ℝ) + (Z_PTRC_1.entryInt r r : ℝ) / (Z_PTRC_1.den : ℝ)) /
                  (2 * (a : ℝ) + 1) * (((getQInt0 wHatInvList ia).num : ℝ) / ((getQInt0 wHatInvList ia).den : ℝ)) := by rw [← hwi_toR]
              _ = _ := by field_simp [h2a_ne, hwi_ne, hc1_ne, hpc_ne]
      have hwi_toR : (getQInt0 wHatInvList ia).toReal = 1 / wHatR D.p2 n J2 ia := by
        rw [hwi_eq, hwHat]; exact hwiR
      have hwq_toR : (getQInt0 wHatList ia).toReal = wHatR D.p2 n J2 ia := by
        rw [hwq_eq, hwHat]; exact hwqR
      have hdp1 : 0 < Z_PMM.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
        Nat.mul_pos (Nat.mul_pos Z_PMM.den_pos (by omega)) (QInt.den_pos _)
      have hdp2 : 0 < Z_MMM.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den :=
        Nat.mul_pos (Nat.mul_pos Z_MMM.den_pos (by omega)) (QInt.den_pos _)
      have hdp3 : 0 < (getQInt0 wHatList ia).den * (2 * a + 1) * (d_TM * W_M23.den * W_M23.den) :=
        Nat.mul_pos (Nat.mul_pos (QInt.den_pos _) (by omega)) (Nat.mul_pos (Nat.mul_pos hTM_pos W_M23.den_pos) W_M23.den_pos)
      have hpart2 : (-D.Z_CompPMM J2 ⟨ia, hia_lt⟩ ⟨ia, hia_lt⟩ + D.Z_CompMMM J2 ⟨ia, hia_lt⟩ ⟨ia, hia_lt⟩) /
          (((2 * a + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia) =
          (QInt.mkPos (-Z_PMM.entryInt ia ia * (getQInt0 wHatInvList ia).num) (Z_PMM.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den)).toReal +
          (QInt.mkPos (Z_MMM.entryInt ia ia * (getQInt0 wHatInvList ia).num) (Z_MMM.den * (2 * a + 1) * (getQInt0 wHatInvList ia).den)).toReal := by
        rw [QInt.mkPos_toReal _ _ hdp1, QInt.mkPos_toReal _ _ hdp2, ← hPMM ⟨ia, hia_lt⟩ ⟨ia, hia_lt⟩, ← hMMM ⟨ia, hia_lt⟩ ⟨ia, hia_lt⟩]
        unfold QInt.toReal at hwi_toR
        unfold SMat.toReal
        push_cast
        have h2a_ne : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
        have hwi_ne := (getQInt0 wHatInvList ia).den_cast_ne_zero
        have hpm_ne := Z_PMM.den_cast_ne_zero
        have hmm_ne := Z_MMM.den_cast_ne_zero
        calc _ = (-(Z_PMM.entryInt ia ia : ℝ) / (Z_PMM.den : ℝ) + (Z_MMM.entryInt ia ia : ℝ) / (Z_MMM.den : ℝ)) /
              (2 * (a : ℝ) + 1) * (1 / wHatR D.p2 n J2 ia) := by rw [← div_div, div_eq_mul_one_div]; ring
          _ = (-(Z_PMM.entryInt ia ia : ℝ) / (Z_PMM.den : ℝ) + (Z_MMM.entryInt ia ia : ℝ) / (Z_MMM.den : ℝ)) /
              (2 * (a : ℝ) + 1) * (((getQInt0 wHatInvList ia).num : ℝ) / ((getQInt0 wHatInvList ia).den : ℝ)) := by rw [← hwi_toR]
          _ = _ := by field_simp [h2a_ne, hwi_ne, hpm_ne, hmm_ne]
      have hpart3 : (wHatR D.p2 n J2 ia / ((2 * a + 1 : ℕ) : ℝ)) *
          (∑ r : Fin m, ∑ c : Fin m, M23HatR D.p2 n J2 r.val ia * M23HatR D.p2 n J2 c.val ia *
            (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 js r.val) * s12R n (getNat0 js c.val)) * D.Z_CompMMM J2 r c)) =
          (QInt.mkPos ((getQInt0 wHatList ia).num * dotZip (getRow0 M23_cols ia) (getRow0 MT_cols ia))
            ((getQInt0 wHatList ia).den * (2 * a + 1) * (d_TM * W_M23.den * W_M23.den))).toReal := by
        rw [QInt.mkPos_toReal _ _ hdp3, ← hquad_val, ← hwq_toR]
        unfold QInt.toReal; push_cast
        have h2a_ne : (2 * (a : ℝ) + 1) ≠ 0 := by positivity
        have hwq_ne := (getQInt0 wHatList ia).den_cast_ne_zero
        have htm_ne : (d_TM : ℝ) ≠ 0 := by positivity
        have hwm_ne := W_M23.den_cast_ne_zero
        field_simp [h2a_ne, hwq_ne, htm_ne, hwm_ne]
      have h123 := congrArg₂ (· + ·) (congrArg₂ (· + ·) hpart1 hpart2) hpart3
      exact h123.trans (by ring)

end PIQEC.SDP3Check
