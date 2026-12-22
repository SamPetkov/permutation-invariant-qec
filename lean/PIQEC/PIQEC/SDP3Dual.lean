import PIQEC.SDP3Def
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Decoupled Per-`J2` Dual Infeasibility Soundness Theorem for 3-Copy SU(2) SDP (`SDP3Dual`)

Proves:
  1. `trace_upperTri_congruence_symDD_nonneg`: if `P` is upper-triangular with nonzero diagonal,
     `Pᵀ A P` is symmetric diagonally dominant, and `M` is PSD, then `0 ≤ matInner A M`
     (spectral-theorem-free, using only `trace_DD_nonneg` and `upperTriInvAux`).
  2. `sdp3_infeasible_of_dual`: given any dual certificate `(u, v, R_other, P_X, c_p)` whose
     global `c_p` vector matches `c_p_base + ∑ δc_p`, whose per-`J2` stationarity residual
     `Z_X(J2, par)` passes `IsSymDD (P_Xᵀ Z_X P_X)`, and whose objective is strictly negative,
     `¬ SDP3Feasible n d K`.
-/

namespace PIQEC.SDP3Dual

open scoped BigOperators
open PIQEC.QRep PIQEC.SDP3Core PIQEC.DualLP PIQEC.DualLPFast PIQEC.SDP3Def

-- ============================================================
-- 1. Trace Positivity via Upper-Triangular Rump Congruence
-- ============================================================

theorem trace_congruence_symDD_nonneg {m : ℕ} (A M P Q : Fin m → Fin m → ℝ)
    (hPQ : ∀ i j : Fin m, ∑ k : Fin m, P i k * Q k j = if i = j then 1 else 0)
    (hDD : IsSymDD m (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b))
    (hM : IsPSD m M) :
    0 ≤ matInner A M := by
  let QMQ : Fin m → Fin m → ℝ := fun a b => ∑ i : Fin m, ∑ j : Fin m, Q a i * M i j * Q b j
  have hQMQ_psd : IsPSD m QMQ := by
    intro w
    let v : Fin m → ℝ := fun i => ∑ a : Fin m, Q a i * w a
    have hv := hM v
    have heq : (∑ a : Fin m, ∑ b : Fin m, w a * QMQ a b * w b) =
        ∑ i : Fin m, ∑ j : Fin m, v i * M i j * v j := by
      unfold QMQ v
      calc ∑ a : Fin m, ∑ b : Fin m, w a * (∑ i : Fin m, ∑ j : Fin m, Q a i * M i j * Q b j) * w b
          = ∑ a : Fin m, ∑ b : Fin m, ∑ i : Fin m, ∑ j : Fin m, (Q a i * w a) * M i j * (Q b j * w b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ a : Fin m, ∑ i : Fin m, ∑ b : Fin m, ∑ j : Fin m, (Q a i * w a) * M i j * (Q b j * w b) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ j : Fin m, (Q a i * w a) * M i j * (Q b j * w b) :=
              Finset.sum_comm
        _ = ∑ i : Fin m, ∑ a : Fin m, ∑ j : Fin m, ∑ b : Fin m, (Q a i * w a) * M i j * (Q b j * w b) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, ∑ a : Fin m, ∑ b : Fin m, (Q a i * w a) * M i j * (Q b j * w b) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin m, ∑ j : Fin m, (∑ a : Fin m, Q a i * w a) * M i j * (∑ b : Fin m, Q b j * w b) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
    rw [heq]; exact hv
  have hpos := trace_DD_nonneg _ QMQ hDD hQMQ_psd
  have hident : matInner (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b) QMQ = matInner A M := by
    unfold matInner QMQ
    calc ∑ a : Fin m, ∑ b : Fin m, (∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b) *
            (∑ i : Fin m, ∑ j : Fin m, Q a i * M i j * Q b j)
        = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            (P r a * Q a i) * (P c b * Q b j) * (A r c * M i j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ a : Fin m, ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m, ∑ b : Fin m,
            (P r a * Q a i) * (P c b * Q b j) * (A r c * M i j) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ a : Fin m, ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ j : Fin m,
            (P r a * Q a i) * (if c = j then 1 else 0) * (A r c * M i j) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
              Finset.sum_congr rfl fun j _ => ?_
            have hs : (∑ b : Fin m, (P r a * Q a i) * (P c b * Q b j) * (A r c * M i j)) =
                (P r a * Q a i) * (∑ b : Fin m, P c b * Q b j) * (A r c * M i j) := by
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [hs, hPQ c j]
      _ = ∑ a : Fin m, ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m,
            (P r a * Q a i) * (A r c * M i c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h; exact absurd (Finset.mem_univ c) h
      _ = ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m, ∑ a : Fin m,
            (P r a * Q a i) * (A r c * M i c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ c : Fin m, ∑ i : Fin m,
            (if r = i then 1 else 0) * (A r c * M i c) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ =>
              Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul, hPQ r i]
      _ = ∑ r : Fin m, ∑ c : Fin m, A r c * M r c := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single r]
            · simp
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ r) h
  linarith

theorem trace_upperTri_congruence_symDD_nonneg {m : ℕ} (A M P : Fin m → Fin m → ℝ)
    (hTri : ∀ i c : Fin m, c.val < i.val → P i c = 0)
    (hDiag : ∀ i : Fin m, P i i ≠ 0)
    (hDD : IsSymDD m (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b))
    (hM : IsPSD m M) :
    0 ≤ matInner A M := by
  let Q : Fin m → Fin m → ℝ := fun k j => upperTriInvAux P j m (fun _ => 0) k
  have hPQ : ∀ i j : Fin m, ∑ k : Fin m, P i k * Q k j = if i = j then 1 else 0 := fun i j =>
    upperTriInvAux_spec P hTri hDiag j m (le_refl m) i (by omega)
  exact trace_congruence_symDD_nonneg A M P Q hPQ hDD hM

-- ============================================================
-- 2. Combinatorial List / Index Helpers for `jsList` and `subList`
-- ============================================================

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons hd tl ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sum_map_comm {α β : Type*} (la : List α) (lb : List β) (f : α → β → ℝ) :
    (la.map fun a => (lb.map fun b => f a b).sum).sum =
      (lb.map fun b => (la.map fun a => f a b).sum).sum := by
  induction la with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

private lemma list_sum_fin_comm {α : Type*} {m : ℕ} (la : List α) (f : α → Fin m → ℝ) :
    (la.map fun a => ∑ i : Fin m, f a i).sum = ∑ i : Fin m, (la.map fun a => f a i).sum := by
  induction la with
  | nil => simp
  | cons hd tl ih => simp [ih, Finset.sum_add_distrib]

private lemma list_sum_nonneg_of_mem {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h hd (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    linarith

private lemma list_sum_eq_zero_of_mem {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, f x = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h hd (by simp), ih (fun x hx => h x (by simp [hx])), zero_add]

private lemma getNat0_eq_getElem (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    getNat0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getNat0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

private lemma getElem_cons_succ_of_eq {x : ℕ} {xs : List ℕ} {i j : ℕ}
    (hi : i < (x :: xs).length) (hj : j < xs.length) (h : i = j + 1) :
    (x :: xs)[i] = xs[j] := by
  subst h; rfl

private lemma posOfAux_some_iff (l : List ℕ) (hnd : l.Nodup) (a idx ia : ℕ) :
    posOfAux l a idx = some ia ↔ ∃ h : ia - idx < l.length, idx ≤ ia ∧ l[ia - idx] = a := by
  induction l generalizing idx with
  | nil => simp [posOfAux]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    unfold posOfAux
    by_cases hxa : (x == a) = true
    · have heq : x = a := by simpa using hxa
      subst heq
      simp only [hxa, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨by simp, le_refl _, by simp⟩
      · rintro ⟨hlt, hle, hget⟩
        by_cases h0 : ia = idx
        · exact h0.symm
        · have hj : ia - idx - 1 < xs.length := by simp at hlt; omega
          have hmem : xs[ia - idx - 1]'hj ∈ xs := List.getElem_mem hj
          have hval : xs[ia - idx - 1]'hj = x := by
            rw [← getElem_cons_succ_of_eq hlt hj (by omega)]; exact hget
          rw [hval] at hmem
          exact absurd hmem hnd.1
    · have hne : x ≠ a := by simpa using hxa
      simp only [hxa, Bool.false_eq_true, ↓reduceIte]
      rw [ih hnd.2 (idx + 1)]
      constructor
      · rintro ⟨hlt, hle, hget⟩
        refine ⟨by simp; omega, by omega, ?_⟩
        rw [getElem_cons_succ_of_eq (by simp; omega) hlt (by omega)]
        exact hget
      · rintro ⟨hlt, hle, hget⟩
        by_cases h0 : ia = idx
        · subst h0; simp at hget; exact absurd hget hne
        · have hj : ia - (idx + 1) < xs.length := by simp at hlt; omega
          refine ⟨hj, by omega, ?_⟩
          rw [← getElem_cons_succ_of_eq hlt hj (by omega)]
          exact hget

private lemma jsList_nodup (n J2 : ℕ) : (jsList n J2).Nodup :=
  (List.nodup_range).filter _

private lemma jsList_mem_le (n J2 a : ℕ) (ha : a ∈ jsList n J2) : a ≤ n := by
  unfold jsList at ha
  rw [List.mem_filter, List.mem_range] at ha
  omega

lemma posInJs_some_iff (n J2 a ia : ℕ) :
    posInJs n J2 a = some ia ↔ ∃ h : ia < (jsList n J2).length, (jsList n J2)[ia] = a := by
  unfold posInJs
  rw [posOfAux_some_iff (jsList n J2) (jsList_nodup n J2) a 0 ia]
  simp

lemma posInJs_getNat0 (n J2 : ℕ) (ia : Fin (jsList n J2).length) :
    posInJs n J2 (getNat0 (jsList n J2) ia.val) = some ia.val := by
  rw [posInJs_some_iff]
  exact ⟨ia.isLt, (getNat0_eq_getElem (jsList n J2) ia.val ia.isLt).symm⟩

private lemma subList_nodup (n J2 par : ℕ) : (subList n J2 par).Nodup :=
  (List.nodup_range).filter _

lemma subList_lt (n J2 par : ℕ) (r : Fin (subList n J2 par).length) :
    getNat0 (subList n J2 par) r.val < (jsList n J2).length ∧
    (n - getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) % 2 = par := by
  have hmem : (subList n J2 par)[r.val] ∈
      (List.range (jsList n J2).length).filter (fun ia => (n - getNat0 (jsList n J2) ia) % 2 == par) :=
    List.getElem_mem r.isLt
  rw [getNat0_eq_getElem _ r.val r.isLt]
  rw [List.mem_filter, List.mem_range] at hmem
  exact ⟨hmem.1, by simpa using hmem.2⟩

/-- Position of `ia` inside `subList n J2 par`. -/
def posInSub (n J2 par ia : ℕ) : Option ℕ := posOfAux (subList n J2 par) ia 0

lemma posInSub_some_iff (n J2 par ia r : ℕ) :
    posInSub n J2 par ia = some r ↔ ∃ h : r < (subList n J2 par).length, (subList n J2 par)[r] = ia := by
  unfold posInSub
  rw [posOfAux_some_iff (subList n J2 par) (subList_nodup n J2 par) ia 0 r]
  simp

private lemma sum_fin_eq_sum_subList (n J2 : ℕ) (f : ℕ → ℝ) :
    (∑ ia : Fin (jsList n J2).length, f ia.val) =
      (∑ r : Fin (subList n J2 0).length, f (getNat0 (subList n J2 0) r.val)) +
      (∑ r : Fin (subList n J2 1).length, f (getNat0 (subList n J2 1) r.val)) := by
  have hfin_list : ∀ (l : List ℕ) (g : ℕ → ℝ),
      (∑ i : Fin l.length, g (getNat0 l i.val)) = (l.map g).sum := by
    intro l g
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [Fin.sum_univ_succ, ← ih]
      rfl
  have hrange : (∑ ia : Fin (jsList n J2).length, f ia.val) = ((List.range (jsList n J2).length).map f).sum := by
    have h1 := hfin_list (List.range (jsList n J2).length) f
    rw [List.length_range] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getNat0_eq_getElem _ i.val (by simp)]; simp
  rw [hrange, hfin_list (subList n J2 0) f, hfin_list (subList n J2 1) f]
  unfold subList
  have hpart : ∀ (l : List ℕ) (p : ℕ → ℕ),
      (∀ x ∈ l, p x = 0 ∨ p x = 1) →
      (l.map f).sum = ((l.filter fun x => p x == 0).map f).sum + ((l.filter fun x => p x == 1).map f).sum := by
    intro l p hp
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rcases hp hd (by simp) with h0 | h1
      · simp [h0, ih (fun x hx => hp x (by simp [hx]))]; ring
      · simp [h1, ih (fun x hx => hp x (by simp [hx]))]; ring
  exact hpart (List.range (jsList n J2).length) (fun ia => (n - getNat0 (jsList n J2) ia) % 2)
    (fun _ _ => by omega)

private lemma sum_fin_pairs_eq_sum_subList_mul (n J2 : ℕ) (g x : ℕ → ℕ → ℝ)
    (hpar : ∀ r c : ℕ, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x r c = 0) :
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length, g r.val c.val * x r.val c.val) =
      (([0, 1] : List ℕ).map fun par =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          g (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val) *
          x (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val)).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [sum_fin_eq_sum_subList n J2 (fun r => ∑ c : Fin (jsList n J2).length, g r c.val * x r c.val)]
  congr 1
  · refine Finset.sum_congr rfl fun ri _ => ?_
    rw [sum_fin_eq_sum_subList n J2 (fun c => g (getNat0 (subList n J2 0) ri.val) c * x (getNat0 (subList n J2 0) ri.val) c)]
    have hzero : (∑ ci : Fin (subList n J2 1).length,
        g (getNat0 (subList n J2 0) ri.val) (getNat0 (subList n J2 1) ci.val) *
        x (getNat0 (subList n J2 0) ri.val) (getNat0 (subList n J2 1) ci.val)) = 0 := by
      apply Finset.sum_eq_zero; intro ci _
      have h0 := (subList_lt n J2 0 ri).2
      have h1 := (subList_lt n J2 1 ci).2
      rw [hpar _ _ (by omega), mul_zero]
    rw [hzero, add_zero]
  · refine Finset.sum_congr rfl fun ri _ => ?_
    rw [sum_fin_eq_sum_subList n J2 (fun c => g (getNat0 (subList n J2 1) ri.val) c * x (getNat0 (subList n J2 1) ri.val) c)]
    have hzero : (∑ ci : Fin (subList n J2 0).length,
        g (getNat0 (subList n J2 1) ri.val) (getNat0 (subList n J2 0) ci.val) *
        x (getNat0 (subList n J2 1) ri.val) (getNat0 (subList n J2 0) ci.val)) = 0 := by
      apply Finset.sum_eq_zero; intro ci _
      have h1 := (subList_lt n J2 1 ri).2
      have h0 := (subList_lt n J2 0 ci).2
      rw [hpar _ _ (by omega), mul_zero]
    rw [hzero, zero_add]

private lemma QHatR_symm (p2 : ℕ → ℕ → ℝ) (n J2 ia ib : ℕ) :
    QHatR p2 n J2 ia ib = QHatR p2 n J2 ib ia := by
  unfold QHatR
  set a := 2 * getNat0 (jsList n J2) ia
  set b := 2 * getNat0 (jsList n J2) ib
  have hr : exactRacahSum n n a n J2 b = exactRacahSum n n b n J2 a := by
    unfold exactRacahSum
    have ht : (triOk n n a && triOk n J2 b && triOk n n b && triOk n J2 a) =
              (triOk n n b && triOk n J2 a && triOk n n a && triOk n J2 b) := by
      cases triOk n n a <;> cases triOk n J2 b <;> cases triOk n n b <;> cases triOk n J2 a <;> rfl
    have hmin : max (max ((n + n + a) / 2) ((n + J2 + b) / 2)) (max ((n + n + b) / 2) ((n + J2 + a) / 2)) =
                max (max ((n + n + b) / 2) ((n + J2 + a) / 2)) (max ((n + n + a) / 2) ((n + J2 + b) / 2)) := by
      omega
    have hu2 : (n + a + J2 + b) / 2 = (n + b + J2 + a) / 2 := by congr 1; ring
    have hu3 : (a + n + b + n) / 2 = (b + n + a + n) / 2 := by congr 1; ring
    rw [ht]
    cases (triOk n n b && triOk n J2 a && triOk n n a && triOk n J2 b)
    · rfl
    · simp only [↓reduceIte, hmin, hu2, hu3]
      split_ifs
      · congr 1
        funext acc dt
        congr 2
        · congr 1; ring
        · congr 1; ring
      · rfl
  rw [hr]; ring

private lemma M23HatR_symm (p2 : ℕ → ℕ → ℝ) (n J2 ia ib : ℕ) :
    M23HatR p2 n J2 ia ib = M23HatR p2 n J2 ib ia := by
  unfold M23HatR
  refine Finset.sum_congr rfl fun ic _ => ?_
  rw [QHatR_symm p2 n J2 ia ic.val, QHatR_symm p2 n J2 ic.val ib]
  ring

private lemma subList_unique_pos (n J2 par : ℕ) (r : Fin (subList n J2 par).length) :
    posInSub n J2 par (getNat0 (subList n J2 par) r.val) = some r.val := by
  rw [posInSub_some_iff]
  exact ⟨r.isLt, (getNat0_eq_getElem _ r.val r.isLt).symm⟩

private lemma posInSub_exists_of_par_eq (n J2 par : ℕ) (ia : Fin (jsList n J2).length)
    (hp : (n - getNat0 (jsList n J2) ia.val) % 2 = par) :
    ∃ r : Fin (subList n J2 par).length,
      posInSub n J2 par ia.val = some r.val ∧
      getNat0 (subList n J2 par) r.val = ia.val := by
  have hmem : ia.val ∈ subList n J2 par := by
    unfold subList
    rw [List.mem_filter, List.mem_range]
    exact ⟨ia.isLt, by simp [hp]⟩
  obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hmem
  refine ⟨⟨r, hr⟩, ?_, ?_⟩
  · rw [posInSub_some_iff]; exact ⟨hr, hget⟩
  · rw [getNat0_eq_getElem _ r hr]; exact hget

private lemma sum_a_eq_sum_js (n J2 : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ a : Fin (n + 1), match posInJs n J2 a.val with | some ia => f a.val ia | none => 0) =
      ∑ ia : Fin (jsList n J2).length, f (getNat0 (jsList n J2) ia.val) ia.val := by
  have h1 : (∑ a : Fin (n + 1), match posInJs n J2 a.val with | some ia => f a.val ia | none => 0) =
      ∑ a : Fin (n + 1), ∑ ia : Fin (jsList n J2).length,
        if getNat0 (jsList n J2) ia.val = a.val then f a.val ia.val else 0 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    cases hp : posInJs n J2 a.val with
    | none =>
      symm; apply Finset.sum_eq_zero; intro ia _
      by_cases heq : getNat0 (jsList n J2) ia.val = a.val
      · have hpos := posInJs_getNat0 n J2 ia
        rw [heq, hp] at hpos; cases hpos
      · rw [if_neg heq]
    | some ia =>
      obtain ⟨hlt, hget⟩ := (posInJs_some_iff n J2 a.val ia).mp hp
      symm
      rw [Finset.sum_eq_single ⟨ia, hlt⟩]
      · rw [getNat0_eq_getElem _ ia hlt, hget, if_pos rfl]
      · intro jb _ hne
        by_cases heq : getNat0 (jsList n J2) jb.val = a.val
        · have hpos := posInJs_getNat0 n J2 jb
          rw [heq, hp] at hpos
          have : jb.val = ia := Option.some.inj hpos.symm
          exact absurd (Fin.ext this) hne
        · rw [if_neg heq]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ia _ => ?_
  have hle : getNat0 (jsList n J2) ia.val ≤ n := by
    rw [getNat0_eq_getElem _ ia.val ia.isLt]
    exact jsList_mem_le n J2 _ (List.getElem_mem ia.isLt)
  rw [Finset.sum_eq_single ⟨getNat0 (jsList n J2) ia.val, by omega⟩]
  · simp
  · intro a _ hne
    have hneq : getNat0 (jsList n J2) ia.val ≠ a.val := fun h => hne (Fin.ext h.symm)
    rw [if_neg hneq]
  · intro h; exact absurd (Finset.mem_univ _) h

-- ============================================================
-- 3. Decoupled Dual Certificate Structure & Modular Components
-- ============================================================

def kl3Cond (L u v : ℕ) : Prop :=
  (if u ≥ v then u - v ≤ L else v - u ≤ L) ∧ L ≤ u + v

instance (L u v : ℕ) : Decidable (kl3Cond L u v) := by
  unfold kl3Cond; infer_instance

/-- Complete real-valued 3-copy dual certificate (with Gram factors for all non-`X` blocks
    and upper-triangular Rump congruence factors `P_X` for all `X` blocks). -/
structure SDP3DualCert (n d K : ℕ) where
  p2 : ℕ → ℕ → ℝ
  u_trace : ℝ
  u_swap : ℝ
  u_KL2 : ℕ → ℝ
  u_Pi2 : ℕ → ℝ
  u_S23 : ℕ → ℕ → ℕ → ℝ
  u_KL3 : ℕ → ℕ → ℕ → ℝ
  vList : List (LPGeKind × ℝ)
  R_Comp1 : ℕ → ℕ → ℕ → ℕ → ℝ
  R_CompPMM : ℕ → ℕ → ℕ → ℝ
  R_CompMMM : ℕ → ℕ → ℕ → ℝ
  R_PTR : ℕ → ℕ → ℕ → ℕ → ℝ
  R_PTRComp : ℕ → ℕ → ℕ → ℕ → ℝ
  P_X : ℕ → ℕ → ℕ → ℕ → ℝ
  c_p : ℕ → ℝ

namespace SDP3DualCert

variable {n d K : ℕ} (D : SDP3DualCert n d K)

noncomputable def Z_Comp1 (J2 par : ℕ) (r c : Fin (subList n J2 par).length) : ℝ :=
  gramMat (fun i j : Fin (subList n J2 par).length => D.R_Comp1 J2 par i.val j.val) r c

noncomputable def Z_CompPMM (J2 : ℕ) (r c : Fin (jsList n J2).length) : ℝ :=
  gramMat (fun i j : Fin (jsList n J2).length => D.R_CompPMM J2 i.val j.val) r c

noncomputable def Z_CompMMM (J2 : ℕ) (r c : Fin (jsList n J2).length) : ℝ :=
  gramMat (fun i j : Fin (jsList n J2).length => D.R_CompMMM J2 i.val j.val) r c

noncomputable def Z_PTR (J2p par : ℕ) (r c : Fin (subList n J2p par).length) : ℝ :=
  gramMat (fun i j : Fin (subList n J2p par).length => D.R_PTR J2p par i.val j.val) r c

noncomputable def Z_PTRComp (J2p par : ℕ) (r c : Fin (subList n J2p par).length) : ℝ :=
  gramMat (fun i j : Fin (subList n J2p par).length => D.R_PTRComp J2p par i.val j.val) r c

noncomputable def c_p_base (a : Fin (n + 1)) : ℝ :=
  -D.u_trace
  - D.u_swap * (swapSign n a.val).toReal
  - (∑ L : Fin (min d (n + 1)),
      D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal)
  + D.u_Pi2 a.val
  + (D.vList.map fun (k, vval) =>
      match lpGeConstraint n d K k with
      | some (row, _) => vval * (row a).toReal
      | none => 0).sum

noncomputable def delta_c_p (J2 a : ℕ) : ℝ :=
  match posInJs n J2 a with
  | none => 0
  | some ia =>
    if hia : ia < (jsList n J2).length then
      let iaF : Fin (jsList n J2).length := ⟨ia, hia⟩
      let par := (n - a) % 2
      let w := wHatR D.p2 n J2 ia
      let comp1_ptrc :=
        match posInSub n J2 par ia with
        | some r =>
          if hr : r < (subList n J2 par).length then
            let rF : Fin (subList n J2 par).length := ⟨r, hr⟩
            (D.Z_Comp1 J2 par rF rF + D.Z_PTRComp J2 par rF rF) / (((2 * a + 1 : ℕ) : ℝ) * w)
          else 0
        | none => 0
      let pmm_mmm_diag :=
        (-D.Z_CompPMM J2 iaF iaF + D.Z_CompMMM J2 iaF iaF) / (((2 * a + 1 : ℕ) : ℝ) * w)
      let pmm_mmm_quad :=
        (w / ((2 * a + 1 : ℕ) : ℝ)) *
          ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
            M23HatR D.p2 n J2 r.val ia * M23HatR D.p2 n J2 c.val ia *
            (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c)
      comp1_ptrc + pmm_mmm_diag + pmm_mmm_quad
    else 0

noncomputable def obj_base : ℝ :=
  D.u_trace * ((K * K : ℕ) : ℝ) +
  D.u_swap * (K : ℝ) +
  (D.vList.map fun (k, vval) =>
    match lpGeConstraint n d K k with
    | some (_, c) => vval * c.toReal
    | none => 0).sum

noncomputable def delta_obj (J2 : ℕ) : ℝ :=
  ∑ r : Fin (jsList n J2).length,
    (D.Z_CompPMM J2 r r * (((K : ℝ) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val) +
     D.Z_CompMMM J2 r r * (((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val))

noncomputable def skewU (J2 ia ib : ℕ) : ℝ :=
  if ia < ib then D.u_S23 J2 ia ib
  else if ib < ia then -D.u_S23 J2 ib ia
  else 0

-- Modular stationarity pieces for `G_full`:
noncomputable def g_diag_cp (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let a := getNat0 (jsList n J2) r
  if ri = ci then ((J2 + 1 : ℕ) : ℝ) / (K : ℝ) * wHatR D.p2 n J2 r * D.c_p a else 0

noncomputable def g_pi2 (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let c := getNat0 (subList n J2 par) ci.val
  let a := getNat0 (jsList n J2) r
  let b := getNat0 (jsList n J2) c;
  -(((J2 + 1 : ℕ) : ℝ) / 2) * wHatR D.p2 n J2 r * wHatR D.p2 n J2 c *
    M23HatR D.p2 n J2 r c * (D.u_Pi2 a + D.u_Pi2 b)

noncomputable def g_s23 (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let c := getNat0 (subList n J2 par) ci.val
  let m := (jsList n J2).length
  let mu_rc := ∑ k : Fin m, M23HatR D.p2 n J2 r k.val * D.skewU J2 k.val c
  let mu_cr := ∑ k : Fin m, M23HatR D.p2 n J2 c k.val * D.skewU J2 k.val r;
  -(wHatR D.p2 n J2 r * mu_rc + wHatR D.p2 n J2 c * mu_cr) / 2

noncomputable def kl3_half (J2 p q : ℕ) : ℝ :=
  let m := (jsList n J2).length
  ∑ iu : Fin m, ∑ iv : Fin m,
    let u := getNat0 (jsList n J2) iu.val
    let v := getNat0 (jsList n J2) iv.val
    let wkl := ∑ L : Fin d, if kl3Cond L.val u v then D.u_KL3 L.val u v * w6KL3R D.p2 n J2 L.val iu.val iv.val else 0
    wkl * L_OR D.p2 n J2 iu.val p * R_OR D.p2 n K J2 q iv.val

noncomputable def g_kl3 (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let c := getNat0 (subList n J2 par) ci.val;
  -(D.kl3_half J2 r c + D.kl3_half J2 c r) / 2

noncomputable def g_local_psd (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let c := getNat0 (subList n J2 par) ci.val
  let m := (jsList n J2).length;
  -D.Z_Comp1 J2 par ri ci +
  (if hr : r < m then if hc : c < m then D.Z_CompPMM J2 ⟨r, hr⟩ ⟨c, hc⟩ - D.Z_CompMMM J2 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0)

noncomputable def g_ptr (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  let r := getNat0 (subList n J2 par) ri.val
  let c := getNat0 (subList n J2 par) ci.val
  let a := getNat0 (jsList n J2) r
  let b := getNat0 (jsList n J2) c
  ((J2List n).map fun J2p =>
    match posInJs n J2p a, posInJs n J2p b with
    | some ia_p, some ib_p =>
      match posInSub n J2p par ia_p, posInSub n J2p par ib_p with
      | some rp, some cp =>
        if hrp : rp < (subList n J2p par).length then
          if hcp : cp < (subList n J2p par).length then
            coeffPTRR D.p2 n J2 J2p r c ia_p ib_p *
              (D.Z_PTR J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩ - D.Z_PTRComp J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩)
          else 0
        else 0
      | _, _ => 0
    | _, _ => 0).sum

noncomputable def G_full (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  D.g_diag_cp J2 par ri ci + D.g_pi2 J2 par ri ci + D.g_s23 J2 par ri ci +
  D.g_kl3 J2 par ri ci + D.g_local_psd J2 par ri ci + D.g_ptr J2 par ri ci

noncomputable def Z_X_def (J2 par : ℕ) (ri ci : Fin (subList n J2 par).length) : ℝ :=
  -D.G_full J2 par ri ci

noncomputable def congrZX (J2 par : ℕ) (a b : Fin (subList n J2 par).length) : ℝ :=
  ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
    D.P_X J2 par r.val a.val * D.Z_X_def J2 par r c * D.P_X J2 par c.val b.val

end SDP3DualCert

-- ============================================================
-- 4. Named Primal Sum Helpers (eliminating anonymous match_k)
-- ============================================================

private noncomputable def sumSubX (n : ℕ) (x : ℕ → ℕ → ℕ → ℝ)
    (G : (J2 par : ℕ) → Fin (subList n J2 par).length → Fin (subList n J2 par).length → ℝ) : ℝ :=
  ((J2List n).map fun J2 =>
    (([0, 1] : List ℕ).map fun par =>
      ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
        G J2 par ri ci * x J2 (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val)).sum).sum

private noncomputable def pi2SumD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (a : ℕ) : ℝ :=
  ((J2List n).map fun J2 =>
    match posInJs n J2 a with
    | some ia =>
      ∑ ic : Fin (jsList n J2).length,
        ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia * wHatR D.p2 n J2 ic.val *
        M23HatR D.p2 n J2 ic.val ia * x J2 ic.val ia
    | none => 0).sum

private noncomputable def kl3SumD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (L u v : ℕ) : ℝ :=
  ((J2List n).map fun J2 =>
    match posInJs n J2 u, posInJs n J2 v with
    | some iu, some iv =>
      w6KL3R D.p2 n J2 L iu iv *
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
    | _, _ => 0).sum

private noncomputable def ptrSumD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ)
    (J2p ia_p ib_p : ℕ) : ℝ :=
  let a := getNat0 (jsList n J2p) ia_p
  let b := getNat0 (jsList n J2p) ib_p
  ((J2List n).map fun J2 =>
    match posInJs n J2 a, posInJs n J2 b with
    | some ia, some ib => coeffPTRR D.p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
    | _, _ => 0).sum

private noncomputable def s23SumD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2 =>
    ∑ ia : Fin (jsList n J2).length, ∑ ib : Fin (jsList n J2).length,
      if ia.val < ib.val then
        -D.u_S23 J2 ia.val ib.val *
          ∑ ic : Fin (jsList n J2).length,
            (M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val -
             wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val)
      else 0).sum

private noncomputable def vListSumD {n d K : ℕ} (D : SDP3DualCert n d K) (p : ℕ → ℝ) : ℝ :=
  (D.vList.map fun (k, vval) =>
    match lpGeConstraint n d K k with
    | some (row, c) => vval * ((∑ a : Fin (n + 1), (row a).toReal * p a.val) + c.toReal)
    | none => 0).sum

private noncomputable def traceComp1D {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2 =>
    (([0, 1] : List ℕ).map fun par =>
      matInner (D.Z_Comp1 J2 par) (fun r c =>
        let ia := getNat0 (subList n J2 par) r.val
        let ib := getNat0 (subList n J2 par) c.val
        let a := getNat0 (jsList n J2) ia
        (if r = c then p a / (((2 * a + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia) else 0) - x J2 ia ib)).sum).sum

private noncomputable def tracePMMD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2 =>
    matInner (D.Z_CompPMM J2) (fun r c =>
      let a := getNat0 (jsList n J2) r.val
      (if r = c then ((K : ℝ) / ((n + 1 : ℕ) : ℝ) - p a / ((2 * a + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0) -
      (∑ ia : Fin (jsList n J2).length,
        M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
        wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        p (getNat0 (jsList n J2) ia.val)) +
      x J2 r.val c.val)).sum

private noncomputable def traceMMMD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2 =>
    matInner (D.Z_CompMMM J2) (fun r c =>
      let a := getNat0 (jsList n J2) r.val
      (if r = c then ((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ) + p a / ((2 * a + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0) +
      (∑ ia : Fin (jsList n J2).length,
        (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
        M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
        wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        p (getNat0 (jsList n J2) ia.val)) -
      x J2 r.val c.val)).sum

private noncomputable def tracePTRD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2p =>
    (([0, 1] : List ℕ).map fun par =>
      matInner (D.Z_PTR J2p par) (fun r c =>
        ptrSumD D x J2p (getNat0 (subList n J2p par) r.val) (getNat0 (subList n J2p par) c.val))).sum).sum

private noncomputable def tracePTRCompD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2p =>
    (([0, 1] : List ℕ).map fun par =>
      matInner (D.Z_PTRComp J2p par) (fun r c =>
        let ia_p := getNat0 (subList n J2p par) r.val
        let ib_p := getNat0 (subList n J2p par) c.val
        let a := getNat0 (jsList n J2p) ia_p
        (if r = c then p a / (((2 * a + 1 : ℕ) : ℝ) * wHatR D.p2 n J2p ia_p) else 0) -
        ptrSumD D x J2p ia_p ib_p)).sum).sum

private noncomputable def ptrPrimalDiffD {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ((J2List n).map fun J2p =>
    (([0, 1] : List ℕ).map fun par =>
      ∑ rp : Fin (subList n J2p par).length, ∑ cp : Fin (subList n J2p par).length,
        (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) *
        ptrSumD D x J2p (getNat0 (subList n J2p par) rp.val) (getNat0 (subList n J2p par) cp.val)).sum).sum

-- ============================================================
-- 5. Independent Modular Algebraic Identities (each fast!)
-- ============================================================

private lemma match_posInSub_of_par {n d K : ℕ} (D : SDP3DualCert n d K) (J2 par : ℕ)
    (ri : Fin (subList n J2 par).length) :
    (let ia := getNat0 (subList n J2 par) ri.val
     let a := getNat0 (jsList n J2) ia
     let p0 := (n - a) % 2
     match posInSub n J2 p0 ia with
     | some r =>
       if hr : r < (subList n J2 p0).length then
         let rF : Fin (subList n J2 p0).length := ⟨r, hr⟩
         (D.Z_Comp1 J2 p0 rF rF + D.Z_PTRComp J2 p0 rF rF) / (((2 * a + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia)
       else 0
     | none => 0) =
    (D.Z_Comp1 J2 par ri ri + D.Z_PTRComp J2 par ri ri) /
      (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) ri.val) + 1 : ℕ) : ℝ) *
       wHatR D.p2 n J2 (getNat0 (subList n J2 par) ri.val)) := by
  dsimp only
  have hpar : (n - getNat0 (jsList n J2) (getNat0 (subList n J2 par) ri.val)) % 2 = par := (subList_lt n J2 par ri).2
  generalize hq : (n - getNat0 (jsList n J2) (getNat0 (subList n J2 par) ri.val)) % 2 = p0
  rw [hq] at hpar; subst hpar
  rw [subList_unique_pos n J2 p0 ri]
  dsimp only
  rw [dif_pos ri.isLt]

private lemma dual_base_exp {n d K : ℕ} (D : SDP3DualCert n d K) (p : ℕ → ℝ) :
    D.u_trace * (((K * K : ℕ) : ℝ) - ∑ a : Fin (n + 1), p a.val) +
    D.u_swap * ((K : ℝ) - ∑ a : Fin (n + 1), (swapSign n a.val).toReal * p a.val) +
    (∑ L : Fin (min d (n + 1)),
      D.u_KL2 L.val * (-(∑ a : Fin (n + 1), (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val))) +
    (∑ a : Fin (n + 1), D.u_Pi2 a.val * p a.val) +
    vListSumD D p =
    D.obj_base + ∑ a : Fin (n + 1), D.c_p_base a * p a.val := by
  have hv_exp : vListSumD D p =
      (D.vList.map fun (k, vval) => match lpGeConstraint n d K k with | some (_, c) => vval * c.toReal | none => 0).sum +
      ∑ a : Fin (n + 1), (D.vList.map fun (k, vval) => match lpGeConstraint n d K k with | some (row, _) => vval * (row a).toReal | none => 0).sum * p a.val := by
    unfold vListSumD
    induction D.vList with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨k, vval⟩
      cases hc : lpGeConstraint n d K k with
      | none => simp [hc, ih]
      | some rc =>
        rcases rc with ⟨row, c⟩
        simp only [List.map_cons, List.sum_cons, hc, ih, add_mul, Finset.sum_add_distrib]
        have hm : vval * (∑ a : Fin (n + 1), (row a).toReal * p a.val) =
            ∑ a : Fin (n + 1), vval * (row a).toReal * p a.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        rw [mul_add, hm]; ring
  rw [hv_exp]
  unfold SDP3DualCert.obj_base SDP3DualCert.c_p_base
  have hkl2 : (∑ L : Fin (min d (n + 1)),
      D.u_KL2 L.val * (-(∑ a : Fin (n + 1), (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val))) =
      -(∑ a : Fin (n + 1), (∑ L : Fin (min d (n + 1)),
        D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal) * p a.val) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ L : Fin (min d (n + 1)), D.u_KL2 L.val * (-(∑ a : Fin (n + 1), (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val))
        = ∑ L : Fin (min d (n + 1)), ∑ a : Fin (n + 1), -(D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val) := by
            refine Finset.sum_congr rfl fun L _ => ?_
            rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a : Fin (n + 1), ∑ L : Fin (min d (n + 1)), -(D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val) :=
            Finset.sum_comm
      _ = ∑ a : Fin (n + 1), -((∑ L : Fin (min d (n + 1)), D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal) * p a.val) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [hkl2]
  have htr : D.u_trace * (((K * K : ℕ) : ℝ) - ∑ a : Fin (n + 1), p a.val) =
      D.u_trace * ((K * K : ℕ) : ℝ) - ∑ a : Fin (n + 1), D.u_trace * p a.val := by
    rw [mul_sub, Finset.mul_sum]
  have hsw : D.u_swap * ((K : ℝ) - ∑ a : Fin (n + 1), (swapSign n a.val).toReal * p a.val) =
      D.u_swap * (K : ℝ) - ∑ a : Fin (n + 1), D.u_swap * (swapSign n a.val).toReal * p a.val := by
    rw [mul_sub, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  rw [htr, hsw]
  have hcomb : (∑ a : Fin (n + 1),
      (-D.u_trace - D.u_swap * (swapSign n a.val).toReal -
        (∑ L : Fin (min d (n + 1)), D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal) +
        D.u_Pi2 a.val + (D.vList.map fun (k, vval) => match lpGeConstraint n d K k with | some (row, _) => vval * (row a).toReal | none => 0).sum) * p a.val) =
      -(∑ a : Fin (n + 1), D.u_trace * p a.val)
      - (∑ a : Fin (n + 1), D.u_swap * (swapSign n a.val).toReal * p a.val)
      - (∑ a : Fin (n + 1), (∑ L : Fin (min d (n + 1)), D.u_KL2 L.val * (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal) * p a.val)
      + (∑ a : Fin (n + 1), D.u_Pi2 a.val * p a.val)
      + (∑ a : Fin (n + 1), (D.vList.map fun (k, vval) => match lpGeConstraint n d K k with | some (row, _) => vval * (row a).toReal | none => 0).sum * p a.val) := by
    simp_rw [add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hcomb]; ring

private lemma dual_cp_p_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) :
    (∑ a : Fin (n + 1), D.c_p a.val * pOfX D.p2 n K x a.val) = sumSubX n x D.g_diag_cp := by
  have h1 : (∑ a : Fin (n + 1), D.c_p a.val * pOfX D.p2 n K x a.val) =
      ((J2List n).map fun J2 =>
        ∑ a : Fin (n + 1), match posInJs n J2 a.val with
          | some ia => D.c_p a.val * (((J2 + 1 : ℕ) : ℝ) / (K : ℝ) * wHatR D.p2 n J2 ia * x J2 ia ia)
          | none => 0).sum := by
    rw [list_sum_fin_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold pOfX
    rw [← list_sum_map_mul_left]
    congr 1; refine List.map_congr_left fun J2 _ => ?_
    cases posInJs n J2 a.val <;> simp
  rw [h1]
  unfold sumSubX SDP3DualCert.g_diag_cp
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  rw [sum_a_eq_sum_js n J2 (fun a ia => D.c_p a * (((J2 + 1 : ℕ) : ℝ) / (K : ℝ) * wHatR D.p2 n J2 ia * x J2 ia ia))]
  rw [sum_fin_eq_sum_subList n J2 (fun ia => D.c_p (getNat0 (jsList n J2) ia) * (((J2 + 1 : ℕ) : ℝ) / (K : ℝ) * wHatR D.p2 n J2 ia * x J2 ia ia))]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  congr 1 <;>
  · refine Finset.sum_congr rfl fun ri _ => ?_
    rw [Finset.sum_eq_single ri]
    · simp; ring
    · intro ci _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ ri) h

private lemma dual_deltaCP_perJ2 {n d K : ℕ} (D : SDP3DualCert n d K) (p : ℕ → ℝ) (J2 : ℕ) :
    (∑ a : Fin (n + 1), D.delta_c_p J2 a.val * p a.val) =
    (([0, 1] : List ℕ).map fun par =>
      ∑ ri : Fin (subList n J2 par).length,
        (D.Z_Comp1 J2 par ri ri + D.Z_PTRComp J2 par ri ri) *
        (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) ri.val)) /
          (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) ri.val) + 1 : ℕ) : ℝ) *
           wHatR D.p2 n J2 (getNat0 (subList n J2 par) ri.val)))).sum +
    (∑ ia : Fin (jsList n J2).length,
      (-D.Z_CompPMM J2 ia ia + D.Z_CompMMM J2 ia ia) *
      (p (getNat0 (jsList n J2) ia.val) /
        (((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia.val))) +
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
      (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c) *
      (∑ ia : Fin (jsList n J2).length,
        M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
        wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        p (getNat0 (jsList n J2) ia.val))) := by
  have hlhs : (∑ a : Fin (n + 1), D.delta_c_p J2 a.val * p a.val) =
      ∑ ia : Fin (jsList n J2).length,
        let a := getNat0 (jsList n J2) ia.val
        let par := (n - a) % 2
        let w := wHatR D.p2 n J2 ia.val
        ((match posInSub n J2 par ia.val with
          | some r =>
            if hr : r < (subList n J2 par).length then
              let rF : Fin (subList n J2 par).length := ⟨r, hr⟩
              (D.Z_Comp1 J2 par rF rF + D.Z_PTRComp J2 par rF rF) / (((2 * a + 1 : ℕ) : ℝ) * w)
            else 0
          | none => 0) +
         (-D.Z_CompPMM J2 ia ia + D.Z_CompMMM J2 ia ia) / (((2 * a + 1 : ℕ) : ℝ) * w) +
         (w / ((2 * a + 1 : ℕ) : ℝ)) *
           ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
             M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
             (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c)) * p a := by
    have hrew := sum_a_eq_sum_js n J2 (fun a ia =>
      if hia : ia < (jsList n J2).length then
        let iaF : Fin (jsList n J2).length := ⟨ia, hia⟩
        let par := (n - a) % 2
        let w := wHatR D.p2 n J2 ia
        ((match posInSub n J2 par ia with
          | some r =>
            if hr : r < (subList n J2 par).length then
              let rF : Fin (subList n J2 par).length := ⟨r, hr⟩
              (D.Z_Comp1 J2 par rF rF + D.Z_PTRComp J2 par rF rF) / (((2 * a + 1 : ℕ) : ℝ) * w)
            else 0
          | none => 0) +
         (-D.Z_CompPMM J2 iaF iaF + D.Z_CompMMM J2 iaF iaF) / (((2 * a + 1 : ℕ) : ℝ) * w) +
         (w / ((2 * a + 1 : ℕ) : ℝ)) *
           ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
             M23HatR D.p2 n J2 r.val ia * M23HatR D.p2 n J2 c.val ia *
             (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c)) * p a
      else 0)
    have hl : (∑ a : Fin (n + 1), D.delta_c_p J2 a.val * p a.val) =
        ∑ a : Fin (n + 1), match posInJs n J2 a.val with
          | some ia =>
            if hia : ia < (jsList n J2).length then
              let iaF : Fin (jsList n J2).length := ⟨ia, hia⟩
              let par := (n - a.val) % 2
              let w := wHatR D.p2 n J2 ia
              ((match posInSub n J2 par ia with
                | some r =>
                  if hr : r < (subList n J2 par).length then
                    let rF : Fin (subList n J2 par).length := ⟨r, hr⟩
                    (D.Z_Comp1 J2 par rF rF + D.Z_PTRComp J2 par rF rF) / (((2 * a.val + 1 : ℕ) : ℝ) * w)
                  else 0
                | none => 0) +
               (-D.Z_CompPMM J2 iaF iaF + D.Z_CompMMM J2 iaF iaF) / (((2 * a.val + 1 : ℕ) : ℝ) * w) +
               (w / ((2 * a.val + 1 : ℕ) : ℝ)) *
                 ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
                   M23HatR D.p2 n J2 r.val ia * M23HatR D.p2 n J2 c.val ia *
                   (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c)) * p a.val
            else 0
          | none => 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold SDP3DualCert.delta_c_p
      cases posInJs n J2 a.val with
      | none => simp
      | some ia =>
        by_cases hia : ia < (jsList n J2).length <;> simp [hia]
    rw [hl, hrew]
    refine Finset.sum_congr rfl fun ia _ => by rw [dif_pos ia.isLt]
  rw [hlhs]
  have hsplit3 : ∀ (f1 f2 f3 g : Fin (jsList n J2).length → ℝ),
      (∑ ia : Fin (jsList n J2).length, (f1 ia + f2 ia + f3 ia) * g ia) =
      (∑ ia : Fin (jsList n J2).length, f1 ia * g ia) +
      (∑ ia : Fin (jsList n J2).length, f2 ia * g ia) +
      (∑ ia : Fin (jsList n J2).length, f3 ia * g ia) := by
    intro f1 f2 f3 g
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ia _ => by ring
  rw [hsplit3]
  congr 1
  · congr 1
    · rw [sum_fin_eq_sum_subList n J2 (fun ia =>
          let a := getNat0 (jsList n J2) ia
          let par := (n - a) % 2
          let w := wHatR D.p2 n J2 ia
          (match posInSub n J2 par ia with
           | some r =>
             if hr : r < (subList n J2 par).length then
               let rF : Fin (subList n J2 par).length := ⟨r, hr⟩
               (D.Z_Comp1 J2 par rF rF + D.Z_PTRComp J2 par rF rF) / (((2 * a + 1 : ℕ) : ℝ) * w)
             else 0
           | none => 0) * p a)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun ri _ => ?_
        rw [match_posInSub_of_par D J2 0 ri]; ring
      · refine Finset.sum_congr rfl fun ri _ => ?_
        rw [match_posInSub_of_par D J2 1 ri]; ring
    · refine Finset.sum_congr rfl fun ia _ => by ring
  · calc (∑ ia : Fin (jsList n J2).length,
          (wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
           ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
             M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
             (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c)) *
          p (getNat0 (jsList n J2) ia.val))
        = ∑ ia : Fin (jsList n J2).length, ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
            (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c) *
            (M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
             wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
             p (getNat0 (jsList n J2) ia.val)) := by
            refine Finset.sum_congr rfl fun ia _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ r : Fin (jsList n J2).length, ∑ ia : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
            (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c) *
            (M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
             wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
             p (getNat0 (jsList n J2) ia.val)) := Finset.sum_comm
      _ = ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length, ∑ ia : Fin (jsList n J2).length,
            (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c) *
            (M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
             wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
             p (getNat0 (jsList n J2) ia.val)) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = _ := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm

private lemma dual_pi2_x_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ)
    (hsym : ∀ J2 r c, x J2 r c = x J2 c r)
    (hpar : ∀ J2 r c, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x J2 r c = 0) :
    -(∑ a : Fin (n + 1), D.u_Pi2 a.val * pi2SumD D x a.val) = sumSubX n x D.g_pi2 := by
  have h1 : -(∑ a : Fin (n + 1), D.u_Pi2 a.val * pi2SumD D x a.val) =
      ((J2List n).map fun J2 =>
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          (-(((J2 + 1 : ℕ) : ℝ) / 2) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
           M23HatR D.p2 n J2 r.val c.val *
           (D.u_Pi2 (getNat0 (jsList n J2) r.val) + D.u_Pi2 (getNat0 (jsList n J2) c.val))) *
          x J2 r.val c.val).sum := by
    have hswap : (∑ a : Fin (n + 1), D.u_Pi2 a.val * pi2SumD D x a.val) =
        ((J2List n).map fun J2 =>
          ∑ a : Fin (n + 1), match posInJs n J2 a.val with
            | some ia => D.u_Pi2 a.val * ∑ ic : Fin (jsList n J2).length,
                ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia * wHatR D.p2 n J2 ic.val *
                M23HatR D.p2 n J2 ic.val ia * x J2 ic.val ia
            | none => 0).sum := by
      unfold pi2SumD
      rw [list_sum_fin_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← list_sum_map_mul_left]
      congr 1; refine List.map_congr_left fun J2 _ => ?_
      cases posInJs n J2 a.val <;> simp
    rw [hswap, ← neg_one_mul, ← list_sum_map_mul_left]
    congr 1; refine List.map_congr_left fun J2 _ => ?_
    rw [sum_a_eq_sum_js n J2 (fun a ia => D.u_Pi2 a * ∑ ic : Fin (jsList n J2).length,
        ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia * wHatR D.p2 n J2 ic.val *
        M23HatR D.p2 n J2 ic.val ia * x J2 ic.val ia)]
    have hA : (∑ ia : Fin (jsList n J2).length, D.u_Pi2 (getNat0 (jsList n J2) ia.val) *
        ∑ ic : Fin (jsList n J2).length,
          ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia.val * wHatR D.p2 n J2 ic.val *
          M23HatR D.p2 n J2 ic.val ia.val * x J2 ic.val ia.val) =
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
          M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) r.val) * x J2 r.val c.val := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [M23HatR_symm D.p2 n J2 c.val r.val, hsym J2 c.val r.val]; ring
    have hB : (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
          M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) r.val) * x J2 r.val c.val) =
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
          M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) c.val) * x J2 r.val c.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [M23HatR_symm D.p2 n J2 c.val r.val, hsym J2 c.val r.val]; ring
    have havg : -1 * (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
          M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) r.val) * x J2 r.val c.val) =
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          (-(((J2 + 1 : ℕ) : ℝ) / 2) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
           M23HatR D.p2 n J2 r.val c.val *
           (D.u_Pi2 (getNat0 (jsList n J2) r.val) + D.u_Pi2 (getNat0 (jsList n J2) c.val))) *
          x J2 r.val c.val := by
      have h2 : (2 : ℝ) * (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          (-(((J2 + 1 : ℕ) : ℝ) / 2) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
           M23HatR D.p2 n J2 r.val c.val *
           (D.u_Pi2 (getNat0 (jsList n J2) r.val) + D.u_Pi2 (getNat0 (jsList n J2) c.val))) *
          x J2 r.val c.val) =
          -(∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
            ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
            M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) r.val) * x J2 r.val c.val) -
          (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
            ((J2 + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val * wHatR D.p2 n J2 c.val *
            M23HatR D.p2 n J2 r.val c.val * D.u_Pi2 (getNat0 (jsList n J2) c.val) * x J2 r.val c.val) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      linarith [hB, h2]
    rw [hA, havg]
  rw [h1]
  unfold sumSubX SDP3DualCert.g_pi2
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  exact sum_fin_pairs_eq_sum_subList_mul n J2
    (fun r c => -(((J2 + 1 : ℕ) : ℝ) / 2) * wHatR D.p2 n J2 r * wHatR D.p2 n J2 c *
      M23HatR D.p2 n J2 r c * (D.u_Pi2 (getNat0 (jsList n J2) r) + D.u_Pi2 (getNat0 (jsList n J2) c)))
    (x J2) (hpar J2)

private lemma dual_s23_x_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ)
    (hsym : ∀ J2 r c, x J2 r c = x J2 c r)
    (hpar : ∀ J2 r c, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x J2 r c = 0) :
    s23SumD D x = sumSubX n x D.g_s23 := by
  unfold s23SumD sumSubX SDP3DualCert.g_s23
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  set m := (jsList n J2).length
  have h1 : (∑ ia : Fin m, ∑ ib : Fin m,
      if ia.val < ib.val then
        -D.u_S23 J2 ia.val ib.val *
          ∑ ic : Fin m,
            (M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val -
             wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val)
      else 0) =
      -(∑ r : Fin m, ∑ c : Fin m,
        wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) * x J2 r.val c.val) := by
    have hsplit : (∑ ia : Fin m, ∑ ib : Fin m,
        if ia.val < ib.val then
          -D.u_S23 J2 ia.val ib.val *
            ∑ ic : Fin m,
              (M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val -
               wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val)
        else 0) =
        (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
          if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0) +
        (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
          if ia.val < ib.val then D.u_S23 J2 ia.val ib.val * wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ia _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ib _ => ?_
      split_ifs with hlt
      · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ic _ => by ring
      · simp
    have hA : (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
          if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0) =
        ∑ r : Fin m, ∑ c : Fin m, ∑ k : Fin m,
          if k.val < c.val then -wHatR D.p2 n J2 r.val * M23HatR D.p2 n J2 r.val k.val * D.u_S23 J2 k.val c.val * x J2 r.val c.val else 0 := by
      calc (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
            if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0)
          = (∑ ia : Fin m, ∑ ic : Fin m, ∑ ib : Fin m,
            if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0) := by
              refine Finset.sum_congr rfl fun ia _ => Finset.sum_comm
        _ = (∑ ic : Fin m, ∑ ia : Fin m, ∑ ib : Fin m,
            if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0) :=
              Finset.sum_comm
        _ = (∑ ic : Fin m, ∑ ib : Fin m, ∑ ia : Fin m,
            if ia.val < ib.val then -D.u_S23 J2 ia.val ib.val * M23HatR D.p2 n J2 ia.val ic.val * wHatR D.p2 n J2 ic.val * x J2 ic.val ib.val else 0) := by
              refine Finset.sum_congr rfl fun ic _ => Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
              split_ifs with hlt
              · rw [M23HatR_symm D.p2 n J2 k.val r.val]; ring
              · rfl
    have hB : (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
          if ia.val < ib.val then D.u_S23 J2 ia.val ib.val * wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val else 0) =
        ∑ r : Fin m, ∑ c : Fin m, ∑ k : Fin m,
          if c.val < k.val then wHatR D.p2 n J2 r.val * M23HatR D.p2 n J2 r.val k.val * D.u_S23 J2 c.val k.val * x J2 r.val c.val else 0 := by
      calc (∑ ia : Fin m, ∑ ib : Fin m, ∑ ic : Fin m,
            if ia.val < ib.val then D.u_S23 J2 ia.val ib.val * wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val else 0)
          = (∑ ia : Fin m, ∑ ic : Fin m, ∑ ib : Fin m,
            if ia.val < ib.val then D.u_S23 J2 ia.val ib.val * wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val else 0) := by
              refine Finset.sum_congr rfl fun ia _ => Finset.sum_comm
        _ = (∑ ic : Fin m, ∑ ia : Fin m, ∑ ib : Fin m,
            if ia.val < ib.val then D.u_S23 J2 ia.val ib.val * wHatR D.p2 n J2 ic.val * M23HatR D.p2 n J2 ic.val ib.val * x J2 ia.val ic.val else 0) :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
              split_ifs with hlt
              · rw [hsym J2 c.val r.val]; ring
              · rfl
    rw [hsplit, hA, hB, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold SDP3DualCert.skewU
    by_cases h1 : k.val < c.val
    · have h2 : ¬ (c.val < k.val) := by omega
      simp only [h1, h2, ↓reduceIte, add_zero]; ring
    · by_cases h2 : c.val < k.val
      · simp only [h1, h2, ↓reduceIte, zero_add]; ring
      · simp only [h1, h2, ↓reduceIte, add_zero, mul_zero, zero_mul, neg_zero]
  rw [h1]
  have hsym_avg : -(∑ r : Fin m, ∑ c : Fin m,
        wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) * x J2 r.val c.val) =
      ∑ r : Fin m, ∑ c : Fin m,
        (-(wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) +
           wHatR D.p2 n J2 c.val * (∑ k : Fin m, M23HatR D.p2 n J2 c.val k.val * D.skewU J2 k.val r.val)) / 2) *
        x J2 r.val c.val := by
    have hsw : (∑ r : Fin m, ∑ c : Fin m,
          wHatR D.p2 n J2 c.val * (∑ k : Fin m, M23HatR D.p2 n J2 c.val k.val * D.skewU J2 k.val r.val) * x J2 r.val c.val) =
        ∑ r : Fin m, ∑ c : Fin m,
          wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) * x J2 r.val c.val := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hsym J2 c.val r.val]
    have h2 : (2 : ℝ) * (∑ r : Fin m, ∑ c : Fin m,
          (-(wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) +
             wHatR D.p2 n J2 c.val * (∑ k : Fin m, M23HatR D.p2 n J2 c.val k.val * D.skewU J2 k.val r.val)) / 2) *
          x J2 r.val c.val) =
        -(∑ r : Fin m, ∑ c : Fin m,
          wHatR D.p2 n J2 r.val * (∑ k : Fin m, M23HatR D.p2 n J2 r.val k.val * D.skewU J2 k.val c.val) * x J2 r.val c.val) -
        (∑ r : Fin m, ∑ c : Fin m,
          wHatR D.p2 n J2 c.val * (∑ k : Fin m, M23HatR D.p2 n J2 c.val k.val * D.skewU J2 k.val r.val) * x J2 r.val c.val) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  rw [hsym_avg]
  exact sum_fin_pairs_eq_sum_subList_mul n J2
    (fun r c => -(wHatR D.p2 n J2 r * (∑ k : Fin m, M23HatR D.p2 n J2 r k.val * D.skewU J2 k.val c) +
      wHatR D.p2 n J2 c * (∑ k : Fin m, M23HatR D.p2 n J2 c k.val * D.skewU J2 k.val r)) / 2)
    (x J2) (hpar J2)

private lemma dual_kl3_x_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ)
    (hsym : ∀ J2 r c, x J2 r c = x J2 c r)
    (hpar : ∀ J2 r c, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x J2 r c = 0) :
    (∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      if kl3Cond L.val u.val v.val then -D.u_KL3 L.val u.val v.val * kl3SumD D x L.val u.val v.val else 0) =
    sumSubX n x D.g_kl3 := by
  have h1 : (∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      if kl3Cond L.val u.val v.val then -D.u_KL3 L.val u.val v.val * kl3SumD D x L.val u.val v.val else 0) =
      ((J2List n).map fun J2 =>
        -(∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          D.kl3_half J2 r.val c.val * x J2 r.val c.val)).sum := by
    have hpull : (∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
        if kl3Cond L.val u.val v.val then -D.u_KL3 L.val u.val v.val * kl3SumD D x L.val u.val v.val else 0) =
        ((J2List n).map fun J2 =>
          ∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
            match posInJs n J2 u.val, posInJs n J2 v.val with
            | some iu, some iv =>
              if kl3Cond L.val u.val v.val then
                -D.u_KL3 L.val u.val v.val * w6KL3R D.p2 n J2 L.val iu iv *
                  ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
                    L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
              else 0
            | _, _ => 0).sum := by
      unfold kl3SumD
      rw [list_sum_fin_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [list_sum_fin_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [list_sum_fin_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hc : kl3Cond L.val u.val v.val
      · rw [if_pos hc, ← list_sum_map_mul_left]
        congr 1; refine List.map_congr_left fun J2 _ => ?_
        cases posInJs n J2 u.val with
        | none => simp
        | some iu =>
          cases posInJs n J2 v.val with
          | none => simp
          | some iv => dsimp only; rw [if_pos hc]; ring
      · rw [if_neg hc]
        symm; apply list_sum_eq_zero_of_mem; intro J2 _
        cases posInJs n J2 u.val with
        | none => rfl
        | some iu =>
          cases posInJs n J2 v.val with
          | none => rfl
          | some iv => dsimp only; rw [if_neg hc]
    rw [hpull]
    congr 1; refine List.map_congr_left fun J2 _ => ?_
    set m := (jsList n J2).length
    have huv : (∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
        match posInJs n J2 u.val, posInJs n J2 v.val with
        | some iu, some iv =>
          if kl3Cond L.val u.val v.val then
            -D.u_KL3 L.val u.val v.val * w6KL3R D.p2 n J2 L.val iu iv *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
          else 0
        | _, _ => 0) =
        ∑ L : Fin d, ∑ iu : Fin m, ∑ iv : Fin m,
          let u := getNat0 (jsList n J2) iu.val
          let v := getNat0 (jsList n J2) iv.val
          if kl3Cond L.val u v then
            -D.u_KL3 L.val u v * w6KL3R D.p2 n J2 L.val iu.val iv.val *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val
          else 0 := by
      refine Finset.sum_congr rfl fun L _ => ?_
      have hu1 : (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
          match posInJs n J2 u.val, posInJs n J2 v.val with
          | some iu, some iv =>
            if kl3Cond L.val u.val v.val then
              -D.u_KL3 L.val u.val v.val * w6KL3R D.p2 n J2 L.val iu iv *
                ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
            else 0
          | _, _ => 0) =
          ∑ u : Fin (n + 1), match posInJs n J2 u.val with
            | some iu => ∑ v : Fin (n + 1), match posInJs n J2 v.val with
              | some iv =>
                if kl3Cond L.val u.val v.val then
                  -D.u_KL3 L.val u.val v.val * w6KL3R D.p2 n J2 L.val iu iv *
                    ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
                else 0
              | none => 0
            | none => 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        cases posInJs n J2 u.val with
        | none => simp
        | some iu =>
          dsimp only
          refine Finset.sum_congr rfl fun v _ => by cases posInJs n J2 v.val <;> rfl
      rw [hu1, sum_a_eq_sum_js n J2 (fun u iu => ∑ v : Fin (n + 1), match posInJs n J2 v.val with
        | some iv => if kl3Cond L.val u v.val then
            -D.u_KL3 L.val u v.val * w6KL3R D.p2 n J2 L.val iu iv *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
          else 0
        | none => 0)]
      refine Finset.sum_congr rfl fun iu _ =>
        sum_a_eq_sum_js n J2 (fun v iv => if kl3Cond L.val (getNat0 (jsList n J2) iu.val) v then
            -D.u_KL3 L.val (getNat0 (jsList n J2) iu.val) v * w6KL3R D.p2 n J2 L.val iu.val iv *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv * x J2 r.val c.val
          else 0)
    rw [huv]
    calc (∑ L : Fin d, ∑ iu : Fin m, ∑ iv : Fin m,
          let u := getNat0 (jsList n J2) iu.val
          let v := getNat0 (jsList n J2) iv.val
          if kl3Cond L.val u v then
            -D.u_KL3 L.val u v * w6KL3R D.p2 n J2 L.val iu.val iv.val *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val
          else 0)
        = (∑ iu : Fin m, ∑ iv : Fin m, ∑ L : Fin d,
          let u := getNat0 (jsList n J2) iu.val
          let v := getNat0 (jsList n J2) iv.val
          if kl3Cond L.val u v then
            -D.u_KL3 L.val u v * w6KL3R D.p2 n J2 L.val iu.val iv.val *
              ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val
          else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun iu _ => Finset.sum_comm
      _ = ∑ iu : Fin m, ∑ iv : Fin m, ∑ r : Fin m, ∑ c : Fin m,
          -((∑ L : Fin d,
              let u := getNat0 (jsList n J2) iu.val
              let v := getNat0 (jsList n J2) iv.val
              if kl3Cond L.val u v then D.u_KL3 L.val u v * w6KL3R D.p2 n J2 L.val iu.val iv.val else 0) *
            L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val) := by
            refine Finset.sum_congr rfl fun iu _ => Finset.sum_congr rfl fun iv _ => ?_
            have hLmul : (∑ L : Fin d,
                if kl3Cond L.val (getNat0 (jsList n J2) iu.val) (getNat0 (jsList n J2) iv.val) then
                  -D.u_KL3 L.val (getNat0 (jsList n J2) iu.val) (getNat0 (jsList n J2) iv.val) *
                    w6KL3R D.p2 n J2 L.val iu.val iv.val *
                    ∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val
                else 0) =
                -(∑ L : Fin d,
                  if kl3Cond L.val (getNat0 (jsList n J2) iu.val) (getNat0 (jsList n J2) iv.val) then
                    D.u_KL3 L.val (getNat0 (jsList n J2) iu.val) (getNat0 (jsList n J2) iv.val) *
                      w6KL3R D.p2 n J2 L.val iu.val iv.val
                  else 0) *
                (∑ r : Fin m, ∑ c : Fin m, L_OR D.p2 n J2 iu.val r.val * R_OR D.p2 n K J2 c.val iv.val * x J2 r.val c.val) := by
              rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun L _ => ?_
              by_cases hc : kl3Cond L.val (getNat0 (jsList n J2) iu.val) (getNat0 (jsList n J2) iv.val)
              · rw [if_pos hc, if_pos hc]; ring
              · rw [if_neg hc, if_neg hc]; ring
            dsimp only
            rw [hLmul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = -(∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 r.val c.val * x J2 r.val c.val) := by
            unfold SDP3DualCert.kl3_half
            rw [← Finset.sum_neg_distrib]
            have hsw1 : ∀ (f : Fin m → Fin m → Fin m → Fin m → ℝ),
                (∑ iu, ∑ iv, ∑ r, ∑ c, f iu iv r c) = ∑ r, ∑ c, ∑ iu, ∑ iv, f iu iv r c := by
              intro f
              calc (∑ iu, ∑ iv, ∑ r, ∑ c, f iu iv r c)
                  = ∑ iu, ∑ r, ∑ iv, ∑ c, f iu iv r c := by refine Finset.sum_congr rfl fun iu _ => Finset.sum_comm
                _ = ∑ r, ∑ iu, ∑ iv, ∑ c, f iu iv r c := Finset.sum_comm
                _ = ∑ r, ∑ iu, ∑ c, ∑ iv, f iu iv r c := by refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun iu _ => Finset.sum_comm
                _ = ∑ r, ∑ c, ∑ iu, ∑ iv, f iu iv r c := by refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
            rw [hsw1]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun iu _ => ?_
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [h1]
  unfold sumSubX SDP3DualCert.g_kl3
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  set m := (jsList n J2).length
  have havg : -(∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 r.val c.val * x J2 r.val c.val) =
      ∑ r : Fin m, ∑ c : Fin m, (-(D.kl3_half J2 r.val c.val + D.kl3_half J2 c.val r.val) / 2) * x J2 r.val c.val := by
    have hsw : (∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 c.val r.val * x J2 r.val c.val) =
        ∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 r.val c.val * x J2 r.val c.val := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hsym J2 c.val r.val]
    have h2 : (2 : ℝ) * (∑ r : Fin m, ∑ c : Fin m, (-(D.kl3_half J2 r.val c.val + D.kl3_half J2 c.val r.val) / 2) * x J2 r.val c.val) =
        -(∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 r.val c.val * x J2 r.val c.val) -
        (∑ r : Fin m, ∑ c : Fin m, D.kl3_half J2 c.val r.val * x J2 r.val c.val) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    linarith
  rw [havg]
  exact sum_fin_pairs_eq_sum_subList_mul n J2
    (fun r c => -(D.kl3_half J2 r c + D.kl3_half J2 c r) / 2)
    (x J2) (hpar J2)

private lemma dual_ptr_x_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) :
    ptrPrimalDiffD D x = sumSubX n x D.g_ptr := by
  unfold ptrPrimalDiffD ptrSumD sumSubX SDP3DualCert.g_ptr
  have hsw1 : ∀ J2p : ℕ,
      (([0, 1] : List ℕ).map fun par =>
        ∑ rp : Fin (subList n J2p par).length, ∑ cp : Fin (subList n J2p par).length,
          let ia_p := getNat0 (subList n J2p par) rp.val
          let ib_p := getNat0 (subList n J2p par) cp.val
          let a := getNat0 (jsList n J2p) ia_p
          let b := getNat0 (jsList n J2p) ib_p
          (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) *
          ((J2List n).map fun J2 =>
            match posInJs n J2 a, posInJs n J2 b with
            | some ia, some ib => coeffPTRR D.p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
            | _, _ => 0).sum).sum =
      ((J2List n).map fun J2 =>
        (([0, 1] : List ℕ).map fun par =>
          ∑ rp : Fin (subList n J2p par).length, ∑ cp : Fin (subList n J2p par).length,
            let ia_p := getNat0 (subList n J2p par) rp.val
            let ib_p := getNat0 (subList n J2p par) cp.val
            let a := getNat0 (jsList n J2p) ia_p
            let b := getNat0 (jsList n J2p) ib_p
            match posInJs n J2 a, posInJs n J2 b with
            | some ia, some ib =>
              (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) * coeffPTRR D.p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
            | _, _ => 0).sum).sum := by
    intro J2p
    rw [list_sum_map_comm]
    congr 1; refine List.map_congr_left fun par _ => ?_
    rw [list_sum_fin_comm]
    refine Finset.sum_congr rfl fun rp _ => ?_
    rw [list_sum_fin_comm]
    refine Finset.sum_congr rfl fun cp _ => ?_
    rw [← list_sum_map_mul_left]
    congr 1; refine List.map_congr_left fun J2 _ => ?_
    dsimp only
    cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) rp.val)) with
    | none => simp
    | some ia =>
      cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) cp.val)) with
      | none => simp
      | some ib => dsimp only; ring
  dsimp only
  simp_rw [hsw1]
  rw [list_sum_map_comm]
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  rw [list_sum_map_comm]
  congr 1; refine List.map_congr_left fun par _ => ?_
  have hsw2 : ((J2List n).map fun J2p =>
      ∑ rp : Fin (subList n J2p par).length, ∑ cp : Fin (subList n J2p par).length,
        let ia_p := getNat0 (subList n J2p par) rp.val
        let ib_p := getNat0 (subList n J2p par) cp.val
        let a := getNat0 (jsList n J2p) ia_p
        let b := getNat0 (jsList n J2p) ib_p
        match posInJs n J2 a, posInJs n J2 b with
        | some ia, some ib =>
          (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) * coeffPTRR D.p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
        | _, _ => 0).sum =
      ((J2List n).map fun J2p =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          let r := getNat0 (subList n J2 par) ri.val
          let c := getNat0 (subList n J2 par) ci.val
          let a := getNat0 (jsList n J2) r
          let b := getNat0 (jsList n J2) c
          (match posInJs n J2p a, posInJs n J2p b with
           | some ia_p, some ib_p =>
             match posInSub n J2p par ia_p, posInSub n J2p par ib_p with
             | some rp, some cp =>
               if hrp : rp < (subList n J2p par).length then
                 if hcp : cp < (subList n J2p par).length then
                   coeffPTRR D.p2 n J2 J2p r c ia_p ib_p *
                     (D.Z_PTR J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩ - D.Z_PTRComp J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩)
                 else 0
               else 0
             | _, _ => 0
           | _, _ => 0) * x J2 r c).sum := by
    congr 1; refine List.map_congr_left fun J2p _ => ?_
    let F (rp cp : Fin (subList n J2p par).length) (ri ci : Fin (subList n J2 par).length) : ℝ :=
      let ia_p := getNat0 (subList n J2p par) rp.val
      let ib_p := getNat0 (subList n J2p par) cp.val
      let r := getNat0 (subList n J2 par) ri.val
      let c := getNat0 (subList n J2 par) ci.val
      if getNat0 (jsList n J2p) ia_p = getNat0 (jsList n J2) r ∧
         getNat0 (jsList n J2p) ib_p = getNat0 (jsList n J2) c then
        (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) * coeffPTRR D.p2 n J2 J2p r c ia_p ib_p * x J2 r c
      else 0
    have hL : (∑ rp : Fin (subList n J2p par).length, ∑ cp : Fin (subList n J2p par).length,
        let ia_p := getNat0 (subList n J2p par) rp.val
        let ib_p := getNat0 (subList n J2p par) cp.val
        let a := getNat0 (jsList n J2p) ia_p
        let b := getNat0 (jsList n J2p) ib_p
        match posInJs n J2 a, posInJs n J2 b with
        | some ia, some ib =>
          (D.Z_PTR J2p par rp cp - D.Z_PTRComp J2p par rp cp) * coeffPTRR D.p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
        | _, _ => 0) =
        ∑ rp, ∑ cp, ∑ ri, ∑ ci, F rp cp ri ci := by
      refine Finset.sum_congr rfl fun rp _ => Finset.sum_congr rfl fun cp _ => ?_
      dsimp only
      set ia_p := getNat0 (subList n J2p par) rp.val
      set ib_p := getNat0 (subList n J2p par) cp.val
      set a := getNat0 (jsList n J2p) ia_p
      set b := getNat0 (jsList n J2p) ib_p
      have hpar_a : (n - a) % 2 = par := (subList_lt n J2p par rp).2
      have hpar_b : (n - b) % 2 = par := (subList_lt n J2p par cp).2
      cases ha : posInJs n J2 a with
      | none =>
        dsimp only; symm; apply Finset.sum_eq_zero; intro ri _; apply Finset.sum_eq_zero; intro ci _
        dsimp only [F]; split_ifs with hc
        · have hr_lt := (subList_lt n J2 par ri).1
          have hpos := posInJs_getNat0 n J2 ⟨getNat0 (subList n J2 par) ri.val, hr_lt⟩
          rw [← hc.1, ha] at hpos; cases hpos
        · rfl
      | some ia =>
        obtain ⟨hia_lt, hia_eq⟩ := (posInJs_some_iff n J2 a ia).mp ha
        have hia_get : getNat0 (jsList n J2) ia = a := by rw [getNat0_eq_getElem _ ia hia_lt]; exact hia_eq
        have hpar_ia : (n - getNat0 (jsList n J2) ia) % 2 = par := by rw [hia_get]; exact hpar_a
        obtain ⟨ri', _, hri'⟩ := posInSub_exists_of_par_eq n J2 par ⟨ia, hia_lt⟩ hpar_ia
        cases hb : posInJs n J2 b with
        | none =>
          dsimp only; symm; apply Finset.sum_eq_zero; intro ri _; apply Finset.sum_eq_zero; intro ci _
          dsimp only [F]; split_ifs with hc
          · have hc_lt := (subList_lt n J2 par ci).1
            have hpos := posInJs_getNat0 n J2 ⟨getNat0 (subList n J2 par) ci.val, hc_lt⟩
            rw [← hc.2, hb] at hpos; cases hpos
          · rfl
        | some ib =>
          dsimp only
          obtain ⟨hib_lt, hib_eq⟩ := (posInJs_some_iff n J2 b ib).mp hb
          have hib_get : getNat0 (jsList n J2) ib = b := by rw [getNat0_eq_getElem _ ib hib_lt]; exact hib_eq
          have hpar_ib : (n - getNat0 (jsList n J2) ib) % 2 = par := by rw [hib_get]; exact hpar_b
          obtain ⟨ci', _, hci'⟩ := posInSub_exists_of_par_eq n J2 par ⟨ib, hib_lt⟩ hpar_ib
          symm
          rw [Finset.sum_eq_single ri']
          · rw [Finset.sum_eq_single ci']
            · dsimp only [F]; rw [hri', hci', hia_get, hib_get, if_pos ⟨rfl, rfl⟩]
            · intro ci _ hne; dsimp only [F]; split_ifs with hc
              · have hc_lt := (subList_lt n J2 par ci).1
                have hpos := posInJs_getNat0 n J2 ⟨getNat0 (subList n J2 par) ci.val, hc_lt⟩
                rw [← hc.2, hb] at hpos
                have heq_sub : getNat0 (subList n J2 par) ci.val = ib := Option.some.inj hpos.symm
                have hp1 := subList_unique_pos n J2 par ci
                have hp2 := subList_unique_pos n J2 par ci'
                rw [heq_sub] at hp1; rw [hci'] at hp2; rw [hp1] at hp2
                exact absurd (Fin.ext (Option.some.inj hp2)) hne
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro ri _ hne; apply Finset.sum_eq_zero; intro ci _
            dsimp only [F]; split_ifs with hc
            · have hr_lt := (subList_lt n J2 par ri).1
              have hpos := posInJs_getNat0 n J2 ⟨getNat0 (subList n J2 par) ri.val, hr_lt⟩
              rw [← hc.1, ha] at hpos
              have heq_sub : getNat0 (subList n J2 par) ri.val = ia := Option.some.inj hpos.symm
              have hp1 := subList_unique_pos n J2 par ri
              have hp2 := subList_unique_pos n J2 par ri'
              rw [heq_sub] at hp1; rw [hri'] at hp2; rw [hp1] at hp2
              exact absurd (Fin.ext (Option.some.inj hp2)) hne
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
        let r := getNat0 (subList n J2 par) ri.val
        let c := getNat0 (subList n J2 par) ci.val
        let a := getNat0 (jsList n J2) r
        let b := getNat0 (jsList n J2) c
        (match posInJs n J2p a, posInJs n J2p b with
         | some ia_p, some ib_p =>
           match posInSub n J2p par ia_p, posInSub n J2p par ib_p with
           | some rp, some cp =>
             if hrp : rp < (subList n J2p par).length then
               if hcp : cp < (subList n J2p par).length then
                 coeffPTRR D.p2 n J2 J2p r c ia_p ib_p *
                   (D.Z_PTR J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩ - D.Z_PTRComp J2p par ⟨rp, hrp⟩ ⟨cp, hcp⟩)
               else 0
             else 0
           | _, _ => 0
         | _, _ => 0) * x J2 r c) =
        ∑ ri, ∑ ci, ∑ rp, ∑ cp, F rp cp ri ci := by
      refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun ci _ => ?_
      dsimp only
      set r := getNat0 (subList n J2 par) ri.val
      set c := getNat0 (subList n J2 par) ci.val
      set a := getNat0 (jsList n J2) r
      set b := getNat0 (jsList n J2) c
      have hpar_a : (n - a) % 2 = par := (subList_lt n J2 par ri).2
      have hpar_b : (n - b) % 2 = par := (subList_lt n J2 par ci).2
      cases ha : posInJs n J2p a with
      | none =>
        dsimp only; rw [zero_mul]; symm; apply Finset.sum_eq_zero; intro rp _; apply Finset.sum_eq_zero; intro cp _
        dsimp only [F]; split_ifs with hc
        · have hp_lt := (subList_lt n J2p par rp).1
          have hpos := posInJs_getNat0 n J2p ⟨getNat0 (subList n J2p par) rp.val, hp_lt⟩
          rw [hc.1, ha] at hpos; cases hpos
        · rfl
      | some ia_p =>
        obtain ⟨hiap_lt, hiap_eq⟩ := (posInJs_some_iff n J2p a ia_p).mp ha
        have hiap_get : getNat0 (jsList n J2p) ia_p = a := by rw [getNat0_eq_getElem _ ia_p hiap_lt]; exact hiap_eq
        have hpar_iap : (n - getNat0 (jsList n J2p) ia_p) % 2 = par := by rw [hiap_get]; exact hpar_a
        obtain ⟨rp', hrp'_pos, hrp'_eq⟩ := posInSub_exists_of_par_eq n J2p par ⟨ia_p, hiap_lt⟩ hpar_iap
        cases hb : posInJs n J2p b with
        | none =>
          dsimp only; rw [zero_mul]; symm; apply Finset.sum_eq_zero; intro rp _; apply Finset.sum_eq_zero; intro cp _
          dsimp only [F]; split_ifs with hc
          · have hp_lt := (subList_lt n J2p par cp).1
            have hpos := posInJs_getNat0 n J2p ⟨getNat0 (subList n J2p par) cp.val, hp_lt⟩
            rw [hc.2, hb] at hpos; cases hpos
          · rfl
        | some ib_p =>
          dsimp only
          obtain ⟨hibp_lt, hibp_eq⟩ := (posInJs_some_iff n J2p b ib_p).mp hb
          have hibp_get : getNat0 (jsList n J2p) ib_p = b := by rw [getNat0_eq_getElem _ ib_p hibp_lt]; exact hibp_eq
          have hpar_ibp : (n - getNat0 (jsList n J2p) ib_p) % 2 = par := by rw [hibp_get]; exact hpar_b
          obtain ⟨cp', hcp'_pos, hcp'_eq⟩ := posInSub_exists_of_par_eq n J2p par ⟨ib_p, hibp_lt⟩ hpar_ibp
          rw [hrp'_pos, hcp'_pos]
          dsimp only
          rw [dif_pos rp'.isLt, dif_pos cp'.isLt]
          symm
          rw [Finset.sum_eq_single rp']
          · rw [Finset.sum_eq_single cp']
            · dsimp only [F]; rw [hrp'_eq, hcp'_eq, hiap_get, hibp_get, if_pos ⟨rfl, rfl⟩]; ring
            · intro cp _ hne; dsimp only [F]; split_ifs with hc
              · have hp_lt := (subList_lt n J2p par cp).1
                have hpos := posInJs_getNat0 n J2p ⟨getNat0 (subList n J2p par) cp.val, hp_lt⟩
                rw [hc.2, hb] at hpos
                have heq_sub : getNat0 (subList n J2p par) cp.val = ib_p := Option.some.inj hpos.symm
                have hp1 := subList_unique_pos n J2p par cp
                rw [heq_sub, hcp'_pos] at hp1
                exact absurd (Fin.ext (Option.some.inj hp1.symm)) hne
              · rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro rp _ hne; apply Finset.sum_eq_zero; intro cp _
            dsimp only [F]; split_ifs with hc
            · have hp_lt := (subList_lt n J2p par rp).1
              have hpos := posInJs_getNat0 n J2p ⟨getNat0 (subList n J2p par) rp.val, hp_lt⟩
              rw [hc.1, ha] at hpos
              have heq_sub : getNat0 (subList n J2p par) rp.val = ia_p := Option.some.inj hpos.symm
              have hp1 := subList_unique_pos n J2p par rp
              rw [heq_sub, hrp'_pos] at hp1
              exact absurd (Fin.ext (Option.some.inj hp1.symm)) hne
            · rfl
          · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR]
    calc (∑ rp, ∑ cp, ∑ ri, ∑ ci, F rp cp ri ci)
        = ∑ rp, ∑ ri, ∑ cp, ∑ ci, F rp cp ri ci := by refine Finset.sum_congr rfl fun rp _ => Finset.sum_comm
      _ = ∑ ri, ∑ rp, ∑ cp, ∑ ci, F rp cp ri ci := Finset.sum_comm
      _ = ∑ ri, ∑ rp, ∑ ci, ∑ cp, F rp cp ri ci := by refine Finset.sum_congr rfl fun ri _ => Finset.sum_congr rfl fun rp _ => Finset.sum_comm
      _ = ∑ ri, ∑ ci, ∑ rp, ∑ cp, F rp cp ri ci := by refine Finset.sum_congr rfl fun ri _ => Finset.sum_comm
  rw [hsw2, list_sum_fin_comm]
  refine Finset.sum_congr rfl fun ri _ => ?_
  rw [list_sum_fin_comm]
  refine Finset.sum_congr rfl fun ci _ => ?_
  rw [← list_sum_map_mul_right]

private lemma dual_pmm_mmm_exp {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ) (J2 : ℕ) :
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
      D.Z_CompPMM J2 r c *
        ((if r = c then ((K : ℝ) / ((n + 1 : ℕ) : ℝ) - p (getNat0 (jsList n J2) r.val) / ((2 * getNat0 (jsList n J2) r.val + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0) -
         (∑ ia : Fin (jsList n J2).length,
           M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
           wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
           p (getNat0 (jsList n J2) ia.val)) + x J2 r.val c.val)) +
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
      D.Z_CompMMM J2 r c *
        ((if r = c then ((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ) + p (getNat0 (jsList n J2) r.val) / ((2 * getNat0 (jsList n J2) r.val + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0) +
         (∑ ia : Fin (jsList n J2).length,
           (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
           M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
           wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
           p (getNat0 (jsList n J2) ia.val)) - x J2 r.val c.val)) =
    (∑ r : Fin (jsList n J2).length,
      (D.Z_CompPMM J2 r r * (((K : ℝ) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val) +
       D.Z_CompMMM J2 r r * (((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val))) +
    (∑ ia : Fin (jsList n J2).length,
      (-D.Z_CompPMM J2 ia ia + D.Z_CompMMM J2 ia ia) *
      (p (getNat0 (jsList n J2) ia.val) / (((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 ia.val))) +
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
      (-D.Z_CompPMM J2 r c + (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) * D.Z_CompMMM J2 r c) *
      (∑ ia : Fin (jsList n J2).length,
        M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
        wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        p (getNat0 (jsList n J2) ia.val))) +
    (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
      (D.Z_CompPMM J2 r c - D.Z_CompMMM J2 r c) * x J2 r.val c.val) := by
  have hd1 : ∀ r : Fin (jsList n J2).length,
      (∑ c : Fin (jsList n J2).length,
        (D.Z_CompPMM J2 r c * (if r = c then ((K : ℝ) / ((n + 1 : ℕ) : ℝ) - p (getNat0 (jsList n J2) r.val) / ((2 * getNat0 (jsList n J2) r.val + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0) +
         D.Z_CompMMM J2 r c * (if r = c then ((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ) + p (getNat0 (jsList n J2) r.val) / ((2 * getNat0 (jsList n J2) r.val + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val else 0))) =
      (D.Z_CompPMM J2 r r * (((K : ℝ) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val) +
       D.Z_CompMMM J2 r r * (((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ)) / wHatR D.p2 n J2 r.val)) +
      (-D.Z_CompPMM J2 r r + D.Z_CompMMM J2 r r) *
      (p (getNat0 (jsList n J2) r.val) / (((2 * getNat0 (jsList n J2) r.val + 1 : ℕ) : ℝ) * wHatR D.p2 n J2 r.val)) := by
    intro r
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]; ring
    · intro c _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← hd1 r, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfac : (∑ ia : Fin (jsList n J2).length,
      (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
      M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
      wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
      p (getNat0 (jsList n J2) ia.val)) =
      (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
      (∑ ia : Fin (jsList n J2).length,
        M23HatR D.p2 n J2 r.val ia.val * M23HatR D.p2 n J2 c.val ia.val *
        wHatR D.p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        p (getNat0 (jsList n J2) ia.val)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ia _ => by ring
  rw [hfac]; ring

private lemma dual_nonX_split {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) (p : ℕ → ℝ)
    (hpar : ∀ J2 r c, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x J2 r c = 0) :
    traceComp1D D x p + tracePMMD D x p + traceMMMD D x p + tracePTRD D x + tracePTRCompD D x p =
    ((J2List n).map fun J2 => D.delta_obj J2).sum +
    (∑ a : Fin (n + 1), ((J2List n).map fun J2 => D.delta_c_p J2 a.val).sum * p a.val) +
    sumSubX n x D.g_local_psd +
    ptrPrimalDiffD D x := by
  have hdelta_sum : (∑ a : Fin (n + 1), ((J2List n).map fun J2 => D.delta_c_p J2 a.val).sum * p a.val) =
      ((J2List n).map fun J2 => ∑ a : Fin (n + 1), D.delta_c_p J2 a.val * p a.val).sum := by
    rw [list_sum_fin_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← list_sum_map_mul_right]
  rw [hdelta_sum]
  unfold traceComp1D tracePMMD traceMMMD tracePTRD tracePTRCompD sumSubX SDP3DualCert.g_local_psd ptrPrimalDiffD
  simp_rw [← list_sum_map_add]
  congr 1; refine List.map_congr_left fun J2 _ => ?_
  rw [dual_deltaCP_perJ2 D p J2]
  unfold SDP3DualCert.delta_obj matInner
  have h1 : (([0, 1] : List ℕ).map fun par =>
      ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
        D.Z_Comp1 J2 par r c *
          ((if r = c then p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
              (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
               wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)) else 0) -
           x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val))).sum =
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, D.Z_Comp1 J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)))).sum +
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
          (-D.Z_Comp1 J2 par r c) * x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val)).sum := by
    rw [← list_sum_map_add]; congr 1; refine List.map_congr_left fun par _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiag : (∑ c : Fin (subList n J2 par).length, D.Z_Comp1 J2 par r c *
        (if r = c then p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)) else 0)) =
        D.Z_Comp1 J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val))) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have h2 : (([0, 1] : List ℕ).map fun par =>
      ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
        D.Z_PTR J2 par r c * ptrSumD D x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val)).sum +
      (([0, 1] : List ℕ).map fun par =>
      ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
        D.Z_PTRComp J2 par r c *
          ((if r = c then p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
              (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
               wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)) else 0) -
           ptrSumD D x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val))).sum =
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, D.Z_PTRComp J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)))).sum +
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, ∑ c : Fin (subList n J2 par).length,
          (D.Z_PTR J2 par r c - D.Z_PTRComp J2 par r c) *
          ptrSumD D x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val)).sum := by
    rw [← list_sum_map_add, ← list_sum_map_add]
    congr 1; refine List.map_congr_left fun par _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hdiag : (∑ c : Fin (subList n J2 par).length, D.Z_PTRComp J2 par r c *
        (if r = c then p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)) else 0)) =
        D.Z_PTRComp J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val))) := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro c _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  have h3 : (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
        (D.Z_CompPMM J2 r c - D.Z_CompMMM J2 r c) * x J2 r.val c.val) =
      (([0, 1] : List ℕ).map fun par =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          let r := getNat0 (subList n J2 par) ri.val
          let c := getNat0 (subList n J2 par) ci.val
          (if hr : r < (jsList n J2).length then
            if hc : c < (jsList n J2).length then D.Z_CompPMM J2 ⟨r, hr⟩ ⟨c, hc⟩ - D.Z_CompMMM J2 ⟨r, hr⟩ ⟨c, hc⟩ else 0
          else 0) * x J2 r c).sum := by
    have hl : (∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          (D.Z_CompPMM J2 r c - D.Z_CompMMM J2 r c) * x J2 r.val c.val) =
        ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
          (if hr : r.val < (jsList n J2).length then
            if hc : c.val < (jsList n J2).length then D.Z_CompPMM J2 ⟨r.val, hr⟩ ⟨c.val, hc⟩ - D.Z_CompMMM J2 ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
          else 0) * x J2 r.val c.val := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by simp [r.isLt, c.isLt]
    rw [hl]
    exact sum_fin_pairs_eq_sum_subList_mul n J2
      (fun r c => if hr : r < (jsList n J2).length then
        if hc : c < (jsList n J2).length then D.Z_CompPMM J2 ⟨r, hr⟩ ⟨c, hc⟩ - D.Z_CompMMM J2 ⟨r, hr⟩ ⟨c, hc⟩ else 0 else 0)
      (x J2) (hpar J2)
  have hpmm_mmm_exp := dual_pmm_mmm_exp D x p J2
  have hc1p : (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length,
          (D.Z_Comp1 J2 par r r + D.Z_PTRComp J2 par r r) *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)))).sum =
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, D.Z_Comp1 J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)))).sum +
      (([0, 1] : List ℕ).map fun par =>
        ∑ r : Fin (subList n J2 par).length, D.Z_PTRComp J2 par r r *
          (p (getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val)) /
            (((2 * getNat0 (jsList n J2) (getNat0 (subList n J2 par) r.val) + 1 : ℕ) : ℝ) *
             wHatR D.p2 n J2 (getNat0 (subList n J2 par) r.val)))).sum := by
    rw [← list_sum_map_add]; congr 1; refine List.map_congr_left fun par _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by ring
  have hloc : (([0, 1] : List ℕ).map fun par =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          (-D.Z_Comp1 J2 par ri ci +
           (if hr : getNat0 (subList n J2 par) ri.val < (jsList n J2).length then
              if hc : getNat0 (subList n J2 par) ci.val < (jsList n J2).length then
                D.Z_CompPMM J2 ⟨getNat0 (subList n J2 par) ri.val, hr⟩ ⟨getNat0 (subList n J2 par) ci.val, hc⟩ -
                D.Z_CompMMM J2 ⟨getNat0 (subList n J2 par) ri.val, hr⟩ ⟨getNat0 (subList n J2 par) ci.val, hc⟩
              else 0
            else 0)) * x J2 (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val)).sum =
      (([0, 1] : List ℕ).map fun par =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          (-D.Z_Comp1 J2 par ri ci) * x J2 (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val)).sum +
      (([0, 1] : List ℕ).map fun par =>
        ∑ ri : Fin (subList n J2 par).length, ∑ ci : Fin (subList n J2 par).length,
          (if hr : getNat0 (subList n J2 par) ri.val < (jsList n J2).length then
              if hc : getNat0 (subList n J2 par) ci.val < (jsList n J2).length then
                D.Z_CompPMM J2 ⟨getNat0 (subList n J2 par) ri.val, hr⟩ ⟨getNat0 (subList n J2 par) ci.val, hc⟩ -
                D.Z_CompMMM J2 ⟨getNat0 (subList n J2 par) ri.val, hr⟩ ⟨getNat0 (subList n J2 par) ci.val, hc⟩
              else 0
            else 0) * x J2 (getNat0 (subList n J2 par) ri.val) (getNat0 (subList n J2 par) ci.val)).sum := by
    rw [← list_sum_map_add]; congr 1; refine List.map_congr_left fun par _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ri _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ci _ => by ring
  linarith [h1, h2, h3, hpmm_mmm_exp, hc1p, hloc]

private lemma dual_cancel_x {n d K : ℕ} (D : SDP3DualCert n d K) (x : ℕ → ℕ → ℕ → ℝ) :
    sumSubX n x D.g_diag_cp + sumSubX n x D.g_pi2 + sumSubX n x D.g_s23 +
    sumSubX n x D.g_kl3 + sumSubX n x D.g_local_psd + sumSubX n x D.g_ptr +
    sumSubX n x D.Z_X_def = 0 := by
  have hadd : ∀ G1 G2, sumSubX n x G1 + sumSubX n x G2 =
      sumSubX n x (fun J2 par ri ci => G1 J2 par ri ci + G2 J2 par ri ci) := by
    intro G1 G2
    unfold sumSubX
    rw [← list_sum_map_add]; congr 1; refine List.map_congr_left fun J2 _ => ?_
    rw [← list_sum_map_add]; congr 1; refine List.map_congr_left fun par _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ri _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ci _ => by ring
  repeat rw [hadd]
  unfold sumSubX
  apply list_sum_eq_zero_of_mem; intro J2 _
  apply list_sum_eq_zero_of_mem; intro par _
  apply Finset.sum_eq_zero; intro ri _
  apply Finset.sum_eq_zero; intro ci _
  unfold SDP3DualCert.Z_X_def SDP3DualCert.G_full
  ring

-- ============================================================
-- 6. Master Decoupled 3-Copy SDP Infeasibility Theorem
-- ============================================================

/-- MASTER DECOUPLED 3-COPY SDP INFEASIBILITY THEOREM:
    If a dual certificate `D` has nonzero `p2`, valid nonnegative `vList`, upper-triangular
    nonzero-diagonal `P_X`, consistent global `c_p`, Rump-DD `P_Xᵀ Z_X P_X` on every `(J2, par)`,
    and strictly negative dual objective, then `¬ SDP3Feasible n d K`! -/
theorem sdp3_infeasible_of_dual {n d K : ℕ} (D : SDP3DualCert n d K)
    (hp2 : ∀ J2 ia, D.p2 J2 ia ≠ 0)
    (hv : ∀ item ∈ D.vList, (lpGeConstraint n d K item.1).isSome = true ∧ 0 ≤ item.2)
    (hP_tri : ∀ J2 ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      ∀ i c : Fin (subList n J2 par).length, c.val < i.val → D.P_X J2 par i.val c.val = 0)
    (hP_diag : ∀ J2 ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      ∀ i : Fin (subList n J2 par).length, D.P_X J2 par i.val i.val ≠ 0)
    (hcp : ∀ a : Fin (n + 1),
      D.c_p a.val = D.c_p_base a + ((J2List n).map fun J2 => D.delta_c_p J2 a.val).sum)
    (hZX_DD : ∀ J2 ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      IsSymDD (subList n J2 par).length (D.congrZX J2 par))
    (hObj : D.obj_base + ((J2List n).map fun J2 => D.delta_obj J2).sum < 0) :
    ¬ SDP3Feasible n d K := by
  intro hFeas
  obtain ⟨x, hsym, hpar, hEq, hGe, hS23, hPi2, hKL3, hX, hC1, hPMM, hMMM, hPTR, hPTRC⟩ :=
    sdp3Feasible_to_scaled D.p2 hp2 n d K hFeas
  set p : ℕ → ℝ := pOfX D.p2 n K x
  -- 1. Equality combinations sum to 0:
  have hTr0 : D.u_trace * (((K * K : ℕ) : ℝ) - ∑ a : Fin (n + 1), p a.val) = 0 := by
    have h := hEq .sumP (fun _ => qOne) (ofNat (K * K)) rfl
    simp only [qOne_toReal, one_mul, ofNat_toReal] at h
    rw [h, sub_self, mul_zero]
  have hSw0 : D.u_swap * ((K : ℝ) - ∑ a : Fin (n + 1), (swapSign n a.val).toReal * p a.val) = 0 := by
    have h := hEq .sumSwapP (fun J => swapSign n J.val) (ofNat K) rfl
    simp only [ofNat_toReal] at h
    rw [h, sub_self, mul_zero]
  have hKL2_0 : (∑ L : Fin (min d (n + 1)),
      D.u_KL2 L.val * (-(∑ a : Fin (n + 1), (qMul (qSub (qMul (ofNat K) (swapSign n a.val)) qOne) (lam2 n L.val a.val)).toReal * p a.val))) = 0 := by
    apply Finset.sum_eq_zero; intro L _
    have hcond : L.val < d ∧ L.val ≤ n := by omega
    have h := hEq (.kl L.val) (fun J => qMul (qSub (qMul (ofNat K) (swapSign n J.val)) qOne) (lam2 n L.val J.val)) qZero
      (by simp [lpEqConstraint, hcond])
    rw [qZero_toReal] at h
    rw [h, neg_zero, mul_zero]
  have hPi2_0 : (∑ a : Fin (n + 1), D.u_Pi2 a.val * p a.val) -
      (∑ a : Fin (n + 1), D.u_Pi2 a.val * pi2SumD D x a.val) = 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero; intro a _
    have h := hPi2 a
    have heq : pi2SumD D x a.val = p a.val := sub_eq_zero.mp h
    rw [heq]; ring
  have hS23_0 : s23SumD D x = 0 := by
    unfold s23SumD
    apply list_sum_eq_zero_of_mem; intro J2 hJ2
    apply Finset.sum_eq_zero; intro ia _
    apply Finset.sum_eq_zero; intro ib _
    split_ifs with hlt
    · rw [hS23 J2 hJ2 ia ib hlt, mul_zero]
    · rfl
  have hKL3_0 : (∑ L : Fin d, ∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      if kl3Cond L.val u.val v.val then -D.u_KL3 L.val u.val v.val * kl3SumD D x L.val u.val v.val else 0) = 0 := by
    apply Finset.sum_eq_zero; intro L _
    apply Finset.sum_eq_zero; intro u _
    apply Finset.sum_eq_zero; intro v _
    by_cases hc : kl3Cond L.val u.val v.val
    · rw [if_pos hc]
      have hk : kl3SumD D x L.val u.val v.val = 0 :=
        hKL3 L.val u.val v.val L.isLt (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt) hc.1 hc.2
      rw [hk, mul_zero]
    · rw [if_neg hc]
  -- 2. Linear inequality & 6 PSD block traces are ≥ 0:
  have hIn_nn : 0 ≤ vListSumD D p := by
    unfold vListSumD
    apply list_sum_nonneg_of_mem; intro item hmem
    rcases item with ⟨k, vval⟩
    obtain ⟨hsome, hnn⟩ := hv (k, vval) hmem
    dsimp only
    cases hc : lpGeConstraint n d K k with
    | none => simp [hc] at hsome
    | some rc => rcases rc with ⟨row, c⟩; exact mul_nonneg hnn (hGe k row c hc)
  have hC1_nn : 0 ≤ traceComp1D D x p := by
    unfold traceComp1D
    apply list_sum_nonneg_of_mem; intro J2 hJ2
    apply list_sum_nonneg_of_mem; intro par hparM
    exact trace_RTR_nonneg _ _ (hC1 J2 hJ2 par hparM)
  have hPMM_nn : 0 ≤ tracePMMD D x p := by
    unfold tracePMMD
    apply list_sum_nonneg_of_mem; intro J2 hJ2
    exact trace_RTR_nonneg _ _ (hPMM J2 hJ2)
  have hMMM_nn : 0 ≤ traceMMMD D x p := by
    unfold traceMMMD
    apply list_sum_nonneg_of_mem; intro J2 hJ2
    exact trace_RTR_nonneg _ _ (hMMM J2 hJ2)
  have hPTR_nn : 0 ≤ tracePTRD D x := by
    unfold tracePTRD
    apply list_sum_nonneg_of_mem; intro J2p hJ2p
    apply list_sum_nonneg_of_mem; intro par hparM
    exact trace_RTR_nonneg _ _ (hPTR J2p hJ2p par hparM)
  have hPTRC_nn : 0 ≤ tracePTRCompD D x p := by
    unfold tracePTRCompD
    apply list_sum_nonneg_of_mem; intro J2p hJ2p
    apply list_sum_nonneg_of_mem; intro par hparM
    exact trace_RTR_nonneg _ _ (hPTRC J2p hJ2p par hparM)
  have hX_nn : 0 ≤ sumSubX n x D.Z_X_def := by
    unfold sumSubX
    apply list_sum_nonneg_of_mem; intro J2 hJ2
    apply list_sum_nonneg_of_mem; intro par hparM
    exact trace_upperTri_congruence_symDD_nonneg _ _
      (fun r c => D.P_X J2 par r.val c.val)
      (hP_tri J2 hJ2 par hparM) (hP_diag J2 hJ2 par hparM) (hZX_DD J2 hJ2 par hparM)
      (hX J2 hJ2 par hparM)
  -- 3. Combine the 8 modular algebraic identities in 1 instant `linarith`!
  have hcp_sum : (∑ a : Fin (n + 1), D.c_p_base a * p a.val) +
      (∑ a : Fin (n + 1), ((J2List n).map fun J2 => D.delta_c_p J2 a.val).sum * p a.val) =
      ∑ a : Fin (n + 1), D.c_p a.val * p a.val := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcp a]; ring
  linarith [hTr0, hSw0, hKL2_0, hPi2_0, hS23_0, hKL3_0, hIn_nn,
            hC1_nn, hPMM_nn, hMMM_nn, hPTR_nn, hPTRC_nn, hX_nn,
            dual_base_exp D p, hcp_sum, dual_cp_p_exp D x,
            dual_nonX_split D x p hpar, dual_pi2_x_exp D x hsym hpar,
            dual_s23_x_exp D x hsym hpar, dual_kl3_x_exp D x hsym hpar,
            dual_ptr_x_exp D x, dual_cancel_x D x, hObj]

end PIQEC.SDP3Dual
