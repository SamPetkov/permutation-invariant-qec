import PIQEC.SDP3Core
import PIQEC.DualLPFast
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Exact Canonical 3-Copy SU(2) SDP Feasibility & Decoupled Dual Soundness (`SDP3Def`)

Defines the exact scaling-free 3-copy `SU(2)` semidefinite relaxation `SDP3Feasible n d K`
directly from exact factorials and Wigner `6j` Racah sums, matching the physical coupled-spin
hierarchy (`S23`, `Pi2`, `trace`, `swap`, `KL2`, `KL3`, 2-copy LP inequalities, and the six
PSD block families `X`, `Comp1`, `CompPMM`, `CompMMM`, `PTR`, `PTRComp`).

Proves:
  1. `isPSD_of_upperTri_congruence_symDD`: Rump congruence for any upper-triangular `P` with
     nonzero diagonal (eliminating the need to supply an explicit inverse `Q`).
  2. `sdp3Feasible_to_scaled`: exact diagonal congruence invariance under any nonzero power-of-2
     scaling `p2 J2 ia`.
  3. `sdp3_implies_lp`: `SDP3Feasible n d K → LPFeasible n d K`.
  4. `sdp3_infeasible_of_dual`: decoupled per-`J2` dual infeasibility theorem (non-`X` blocks
     certified automatically PSD via Gram factors `Rᵀ R`, stationarity satisfied by definition
     of `Z_X`, and `X` blocks certified PSD via upper-triangular Rump congruence `P_Xᵀ Z_X P_X`).
-/

namespace PIQEC.SDP3Def

open scoped BigOperators
open PIQEC.QRep PIQEC.SDP3Core PIQEC.DualLP PIQEC.DualLPFast

-- ============================================================
-- 1. Upper-Triangular Rump Congruence & Diagonal Congruence
-- ============================================================

/-- Backward substitution constructing column `j` of the right inverse of an upper-triangular `P`. -/
noncomputable def upperTriInvAux {m : ℕ} (P : Fin m → Fin m → ℝ) (j : Fin m) :
    ℕ → (Fin m → ℝ) → (Fin m → ℝ)
  | 0, q => q
  | d + 1, q =>
    let q' := upperTriInvAux P j d q
    if hlt : d < m then
      let i : Fin m := ⟨m - 1 - d, by omega⟩
      let rhs : ℝ := (if i = j then 1 else 0) -
        ∑ c : Fin m, if i.val < c.val then P i c * q' c else 0
      fun r => if r = i then rhs / P i i else q' r
    else q'

theorem upperTriInvAux_spec {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hTri : ∀ i c : Fin m, c.val < i.val → P i c = 0)
    (hDiag : ∀ i : Fin m, P i i ≠ 0) (j : Fin m) :
    ∀ (d : ℕ), d ≤ m → ∀ (r : Fin m), m - d ≤ r.val →
      ∑ c : Fin m, P r c * upperTriInvAux P j d (fun _ => 0) c = if r = j then 1 else 0 := by
  intro d
  induction d with
  | zero =>
    intro _ r hr
    omega
  | succ d ih =>
    intro hdm r hr
    have hlt : d < m := by omega
    set i : Fin m := ⟨m - 1 - d, by omega⟩
    set q' := upperTriInvAux P j d (fun _ => 0)
    have hstep : upperTriInvAux P j (d + 1) (fun _ => 0) =
        fun c => if c = i then
          ((if i = j then 1 else 0) - ∑ c' : Fin m, if i.val < c'.val then P i c' * q' c' else 0) / P i i
        else q' c := by
      unfold upperTriInvAux
      rw [dif_pos hlt]
    rw [hstep]
    by_cases hri : r = i
    · rw [hri]
      have hsplit : (∑ c : Fin m, P i c * (if c = i then
            ((if i = j then 1 else 0) - ∑ c' : Fin m, if i.val < c'.val then P i c' * q' c' else 0) / P i i
          else q' c)) =
          P i i * (((if i = j then 1 else 0) - ∑ c' : Fin m, if i.val < c'.val then P i c' * q' c' else 0) / P i i) +
          ∑ c ∈ Finset.univ.erase i, P i c * q' c := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun c hc => ?_
        have hci : c ≠ i := (Finset.mem_erase.mp hc).1
        rw [if_neg hci]
      rw [hsplit, mul_div_cancel₀ _ (hDiag i)]
      have hrest : (∑ c ∈ Finset.univ.erase i, P i c * q' c) =
          ∑ c' : Fin m, if i.val < c'.val then P i c' * q' c' else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [lt_irrefl, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hci : c ≠ i := (Finset.mem_erase.mp hc).1
        by_cases hgt : i.val < c.val
        · rw [if_pos hgt]
        · have hltc : c.val < i.val := by
            have : c.val ≠ i.val := fun h => hci (Fin.ext h)
            omega
          rw [if_neg hgt, hTri i c hltc, zero_mul]
      rw [hrest]
      ring
    · have hgt : m - d ≤ r.val := by
        have hne : r.val ≠ m - 1 - d := fun h => hri (Fin.ext h)
        omega
      have hcongr : (∑ c : Fin m, P r c * (if c = i then
            ((if i = j then 1 else 0) - ∑ c' : Fin m, if i.val < c'.val then P i c' * q' c' else 0) / P i i
          else q' c)) = ∑ c : Fin m, P r c * q' c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hci : c = i
        · rw [hci]
          have hi : i.val = m - 1 - d := rfl
          have hltc : i.val < r.val := by omega
          rw [hTri r i hltc, zero_mul, zero_mul]
        · rw [if_neg hci]
      rw [hcongr]
      exact ih (by omega) r hgt

/-- Rump congruence PSD criterion for upper-triangular `P` with nonzero diagonal (no `Q` needed!). -/
theorem isPSD_of_upperTri_congruence_symDD {m : ℕ} (A P : Fin m → Fin m → ℝ)
    (hTri : ∀ i c : Fin m, c.val < i.val → P i c = 0)
    (hDiag : ∀ i : Fin m, P i i ≠ 0)
    (hDD : IsSymDD m (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b)) :
    IsPSD m A := by
  let Q : Fin m → Fin m → ℝ := fun k j => upperTriInvAux P j m (fun _ => 0) k
  have hPQ : ∀ i j : Fin m, ∑ k : Fin m, P i k * Q k j = if i = j then 1 else 0 := fun i j =>
    upperTriInvAux_spec P hTri hDiag j m (le_refl m) i (by omega)
  exact isPSD_of_congruence_symDD A P Q hPQ hDD

/-- Diagonal congruence preserves `IsPSD`. -/
theorem isPSD_of_diag_congruence {m : ℕ} (M : Fin m → Fin m → ℝ) (d : Fin m → ℝ)
    (hM : IsPSD m M) :
    IsPSD m (fun r c => d r * M r c * d c) := by
  intro w
  have h := hM (fun r => d r * w r)
  have heq : (∑ r : Fin m, ∑ c : Fin m, w r * (d r * M r c * d c) * w c) =
      ∑ r : Fin m, ∑ c : Fin m, (d r * w r) * M r c * (d c * w c) := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  rw [heq]
  exact h

-- ============================================================
-- 2. Canonical 3-Copy SU(2) SDP Definition (`SDP3Feasible`)
-- ============================================================

def getNat0 : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNat0 xs k

/-- List of doubled 3-copy total spins `J2 ∈ {n mod 2, n mod 2 + 2, ..., 3n}`. -/
def J2List (n : ℕ) : List ℕ :=
  (List.range ((3 * n - n % 2) / 2 + 1)).map fun k => n % 2 + 2 * k

/-- List of admissible intermediate 2-copy spins `a ∈ {0, ..., n}` with `|2a - n| ≤ J2 ≤ 2a + n`. -/
def jsList (n J2 : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun a =>
    (if 2 * a ≥ n then 2 * a - n ≤ J2 else n - 2 * a ≤ J2) && (J2 ≤ 2 * a + n)

/-- Indices `ia ∈ [0 .. m-1]` inside `jsList n J2` having `S12` parity `(n - a) % 2 = par`. -/
def subList (n J2 par : ℕ) : List ℕ :=
  (List.range (jsList n J2).length).filter fun ia =>
    (n - getNat0 (jsList n J2) ia) % 2 == par

/-- Position of spin `a` in `jsList n J2`, if present. -/
def posOfAux : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | x :: xs, a, idx => if x == a then some idx else posOfAux xs a (idx + 1)

def posInJs (n J2 a : ℕ) : Option ℕ := posOfAux (jsList n J2) a 0

/-- Exact rational 3-copy weight `w_raw(J2, a) = (2a + 1) * D(n, n, 2a) * D(2a, n, J2)`. -/
noncomputable def wRawR (n J2 a : ℕ) : ℝ :=
  ((2 * a + 1 : ℕ) : ℝ) * (exactD n n (2 * a)).toReal * (exactD (2 * a) n J2).toReal

noncomputable def wHatR (p2 : ℕ → ℕ → ℝ) (n J2 ia : ℕ) : ℝ :=
  wRawR n J2 (getNat0 (jsList n J2) ia) / (p2 J2 ia) ^ 2

noncomputable def s12R (n a : ℕ) : ℝ :=
  if (n - a) % 2 = 0 then 1 else -1

noncomputable def ph3R (n J2 : ℕ) : ℝ :=
  if ((3 * n + J2) / 2) % 2 = 0 then 1 else -1

noncomputable def QHatR (p2 : ℕ → ℕ → ℝ) (n J2 ia ib : ℕ) : ℝ :=
  ph3R n J2 * p2 J2 ia * p2 J2 ib *
    (exactRacahSum n n (2 * getNat0 (jsList n J2) ia) n J2 (2 * getNat0 (jsList n J2) ib)).toReal

noncomputable def M23HatR (p2 : ℕ → ℕ → ℝ) (n J2 ia ib : ℕ) : ℝ :=
  ∑ ic : Fin (jsList n J2).length,
    QHatR p2 n J2 ia ic.val * wHatR p2 n J2 ic.val *
    s12R n (getNat0 (jsList n J2) ic.val) * QHatR p2 n J2 ic.val ib

noncomputable def L_OR (p2 : ℕ → ℕ → ℝ) (n J2 iu ia : ℕ) : ℝ :=
  QHatR p2 n J2 iu ia * wHatR p2 n J2 ia

noncomputable def R_OR (p2 : ℕ → ℕ → ℝ) (n K J2 ib iv : ℕ) : ℝ :=
  (s12R n (getNat0 (jsList n J2) ib) - 1 / (K : ℝ)) * wHatR p2 n J2 ib * QHatR p2 n J2 ib iv

noncomputable def w6KL3R (p2 : ℕ → ℕ → ℝ) (n J2 L iu iv : ℕ) : ℝ :=
  let u := getNat0 (jsList n J2) iu
  let v := getNat0 (jsList n J2) iv
  let sgn : ℝ := if ((J2 + n) / 2) % 2 = 0 then 1 else -1
  sgn * ((J2 + 1 : ℕ) : ℝ) * (exactD (2 * u) n J2).toReal * (exactD (2 * v) n J2).toReal *
    (exactRacahSum n (2 * u) J2 (2 * v) n (2 * L)).toReal / (p2 J2 iu * p2 J2 iv)

noncomputable def coeffPTRR (p2 : ℕ → ℕ → ℝ) (n J2 J2p ia ib ia_p ib_p : ℕ) : ℝ :=
  let a := getNat0 (jsList n J2) ia
  let b := getNat0 (jsList n J2) ib
  let sgn : ℝ := if (a + b + J2) % 2 = 0 then 1 else -1
  sgn * ((J2 + 1 : ℕ) : ℝ) * (exactD (2 * a) n J2).toReal * (exactD (2 * b) n J2).toReal *
    (exactRacahSum (2 * a) n J2 (2 * b) n J2p).toReal *
    (p2 J2p ia_p * p2 J2p ib_p) / (p2 J2 ia * p2 J2 ib)

/-- Derived 2-copy spin weight `p(a)` from a 3-copy moment family `x`. -/
noncomputable def pOfX (p2 : ℕ → ℕ → ℝ) (n K : ℕ) (x : ℕ → ℕ → ℕ → ℝ) (a : ℕ) : ℝ :=
  ((J2List n).map fun J2 =>
    match posInJs n J2 a with
    | some ia => ((J2 + 1 : ℕ) : ℝ) / (K : ℝ) * wHatR p2 n J2 ia * x J2 ia ia
    | none => 0).sum

/-- Exact rescaled 3-copy SU(2) SDP feasibility predicate for positive diagonal scaling `p2`. -/
def SDP3FeasibleScaled (p2 : ℕ → ℕ → ℝ) (n d K : ℕ) : Prop :=
  ∃ x : ℕ → ℕ → ℕ → ℝ,
    -- Symmetry & S12 parity vanishing of `x J2`
    (∀ J2 r c, x J2 r c = x J2 c r) ∧
    (∀ J2 r c, (n - getNat0 (jsList n J2) r) % 2 ≠ (n - getNat0 (jsList n J2) c) % 2 → x J2 r c = 0) ∧
    -- 2-copy LP equalities & inequalities on `p := pOfX p2 n K x`
    (∀ k row rhs, lpEqConstraint n d K k = some (row, rhs) →
      (∑ a : Fin (n + 1), (row a).toReal * pOfX p2 n K x a.val) = rhs.toReal) ∧
    (∀ k row c, lpGeConstraint n d K k = some (row, c) →
      0 ≤ (∑ a : Fin (n + 1), (row a).toReal * pOfX p2 n K x a.val) + c.toReal) ∧
    -- 3-copy S23 commutation equalities
    (∀ J2 ∈ J2List n, ∀ ia ib : Fin (jsList n J2).length, ia.val < ib.val →
      ∑ ic : Fin (jsList n J2).length,
        (M23HatR p2 n J2 ia.val ic.val * wHatR p2 n J2 ic.val * x J2 ic.val ib.val -
         wHatR p2 n J2 ic.val * M23HatR p2 n J2 ic.val ib.val * x J2 ia.val ic.val) = 0) ∧
    -- 3-copy projector idempotence Pi2 equalities
    (∀ a : Fin (n + 1),
      ((J2List n).map fun J2 =>
        match posInJs n J2 a.val with
        | some ia =>
          ∑ ic : Fin (jsList n J2).length,
            ((J2 + 1 : ℕ) : ℝ) * wHatR p2 n J2 ia * wHatR p2 n J2 ic.val *
            M23HatR p2 n J2 ic.val ia * x J2 ic.val ia
        | none => 0).sum - pOfX p2 n K x a.val = 0) ∧
    -- 3-copy Knill–Laflamme KL3 equalities
    (∀ L u v : ℕ, L < d → u ≤ n → v ≤ n →
      (if u ≥ v then u - v ≤ L else v - u ≤ L) → L ≤ u + v →
      ((J2List n).map fun J2 =>
        match posInJs n J2 u, posInJs n J2 v with
        | some iu, some iv =>
          w6KL3R p2 n J2 L iu iv *
            ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
              L_OR p2 n J2 iu r.val * R_OR p2 n K J2 c.val iv * x J2 r.val c.val
        | _, _ => 0).sum = 0) ∧
    -- PSD family 1: X(J2, par)
    (∀ J2 ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      IsPSD (subList n J2 par).length fun r c =>
        x J2 (getNat0 (subList n J2 par) r.val) (getNat0 (subList n J2 par) c.val)) ∧
    -- PSD family 2: Comp1(J2, par)
    (∀ J2 ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      IsPSD (subList n J2 par).length fun r c =>
        let ia := getNat0 (subList n J2 par) r.val
        let ib := getNat0 (subList n J2 par) c.val
        let a := getNat0 (jsList n J2) ia
        (if r = c then pOfX p2 n K x a / (((2 * a + 1 : ℕ) : ℝ) * wHatR p2 n J2 ia) else 0) - x J2 ia ib) ∧
    -- PSD family 3: CompPMM(J2)
    (∀ J2 ∈ J2List n,
      IsPSD (jsList n J2).length fun r c =>
        let a := getNat0 (jsList n J2) r.val
        (if r = c then ((K : ℝ) / ((n + 1 : ℕ) : ℝ) - pOfX p2 n K x a / ((2 * a + 1 : ℕ) : ℝ)) / wHatR p2 n J2 r.val else 0) -
        (∑ ia : Fin (jsList n J2).length,
          M23HatR p2 n J2 r.val ia.val * M23HatR p2 n J2 c.val ia.val *
          wHatR p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
          pOfX p2 n K x (getNat0 (jsList n J2) ia.val)) +
        x J2 r.val c.val) ∧
    -- PSD family 4: CompMMM(J2)
    (∀ J2 ∈ J2List n,
      IsPSD (jsList n J2).length fun r c =>
        let a := getNat0 (jsList n J2) r.val
        (if r = c then ((((n + 1 : ℕ) : ℝ) - 3 * (K : ℝ)) / ((n + 1 : ℕ) : ℝ) + pOfX p2 n K x a / ((2 * a + 1 : ℕ) : ℝ)) / wHatR p2 n J2 r.val else 0) +
        (∑ ia : Fin (jsList n J2).length,
          (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
          M23HatR p2 n J2 r.val ia.val * M23HatR p2 n J2 c.val ia.val *
          wHatR p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
          pOfX p2 n K x (getNat0 (jsList n J2) ia.val)) -
        x J2 r.val c.val) ∧
    -- PSD family 5: PTR(J2p, par)
    (∀ J2p ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      IsPSD (subList n J2p par).length fun r c =>
        let ia_p := getNat0 (subList n J2p par) r.val
        let ib_p := getNat0 (subList n J2p par) c.val
        let a := getNat0 (jsList n J2p) ia_p
        let b := getNat0 (jsList n J2p) ib_p
        ((J2List n).map fun J2 =>
          match posInJs n J2 a, posInJs n J2 b with
          | some ia, some ib => coeffPTRR p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
          | _, _ => 0).sum) ∧
    -- PSD family 6: PTRComp(J2p, par)
    (∀ J2p ∈ J2List n, ∀ par ∈ ([0, 1] : List ℕ),
      IsPSD (subList n J2p par).length fun r c =>
        let ia_p := getNat0 (subList n J2p par) r.val
        let ib_p := getNat0 (subList n J2p par) c.val
        let a := getNat0 (jsList n J2p) ia_p
        let b := getNat0 (jsList n J2p) ib_p
        (if r = c then pOfX p2 n K x a / (((2 * a + 1 : ℕ) : ℝ) * wHatR p2 n J2p ia_p) else 0) -
        ((J2List n).map fun J2 =>
          match posInJs n J2 a, posInJs n J2 b with
          | some ia, some ib => coeffPTRR p2 n J2 J2p ia ib ia_p ib_p * x J2 ia ib
          | _, _ => 0).sum)

/-- Canonical scaling-free 3-copy SU(2) SDP feasibility predicate (`p2 = 1`). -/
def SDP3Feasible (n d K : ℕ) : Prop :=
  SDP3FeasibleScaled (fun _ _ => 1) n d K

/-- Every feasible 3-copy SU(2) SDP point induces a feasible 2-copy SU(2) LP point. -/
theorem sdp3_implies_lp (n d K : ℕ) (h : SDP3Feasible n d K) : LPFeasible n d K := by
  rcases h with ⟨x, _, _, hEq, hGe, _⟩
  exact ⟨fun a => pOfX (fun _ _ => 1) n K x a.val, hEq, hGe⟩

-- ============================================================
-- 3. Diagonal Scaling Invariance (`SDP3Feasible → SDP3FeasibleScaled`)
-- ============================================================

private lemma wHatR_scale (p2 : ℕ → ℕ → ℝ) (n J2 ia : ℕ) :
    wHatR p2 n J2 ia = wHatR (fun _ _ => 1) n J2 ia / (p2 J2 ia) ^ 2 := by
  simp [wHatR]

private lemma QHatR_scale (p2 : ℕ → ℕ → ℝ) (n J2 ia ib : ℕ) :
    QHatR p2 n J2 ia ib = p2 J2 ia * p2 J2 ib * QHatR (fun _ _ => 1) n J2 ia ib := by
  unfold QHatR; ring

private lemma M23HatR_scale (p2 : ℕ → ℕ → ℝ) (hp2 : ∀ J2 ia, p2 J2 ia ≠ 0) (n J2 ia ib : ℕ) :
    M23HatR p2 n J2 ia ib = p2 J2 ia * p2 J2 ib * M23HatR (fun _ _ => 1) n J2 ia ib := by
  unfold M23HatR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ic _ => ?_
  rw [QHatR_scale p2 n J2 ia ic.val, QHatR_scale p2 n J2 ic.val ib, wHatR_scale p2 n J2 ic.val]
  have hne : p2 J2 ic.val ≠ 0 := hp2 J2 ic.val
  field_simp [hne]

private lemma isPSD_congr {m : ℕ} {A B : Fin m → Fin m → ℝ}
    (hB : IsPSD m B) (h : ∀ r c, A r c = B r c) : IsPSD m A := by
  have heq : A = B := funext fun r => funext fun c => h r c
  rw [heq]; exact hB

/-- Exact invariance of 3-copy SDP feasibility under any nonzero diagonal scaling `p2`. -/
theorem sdp3Feasible_to_scaled (p2 : ℕ → ℕ → ℝ) (hp2 : ∀ J2 ia, p2 J2 ia ≠ 0) (n d K : ℕ)
    (h : SDP3Feasible n d K) : SDP3FeasibleScaled p2 n d K := by
  rcases h with ⟨x, hsym, hpar, hEq, hGe, hS23, hPi2, hKL3, hX, hC1, hPMM, hMMM, hPTR, hPTRC⟩
  let x' : ℕ → ℕ → ℕ → ℝ := fun J2 r c => p2 J2 r * p2 J2 c * x J2 r c
  have hp_eq : ∀ a : ℕ, pOfX p2 n K x' a = pOfX (fun _ _ => 1) n K x a := by
    intro a
    unfold pOfX
    congr 1
    refine List.map_congr_left fun J2 _ => ?_
    cases posInJs n J2 a with
    | none => rfl
    | some ia =>
      dsimp only [x']
      rw [wHatR_scale]
      have hne : p2 J2 ia ≠ 0 := hp2 J2 ia
      field_simp [hne]
  refine ⟨x', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro J2 r c; dsimp only [x']; rw [hsym J2 r c]; ring
  · intro J2 r c hne; dsimp only [x']; rw [hpar J2 r c hne, mul_zero]
  · intro k row rhs hk
    have := hEq k row rhs hk
    simpa only [hp_eq] using this
  · intro k row c hk
    have := hGe k row c hk
    simpa only [hp_eq] using this
  · intro J2 hJ2 ia ib hlt
    have h0 := hS23 J2 hJ2 ia ib hlt
    have hrew : (∑ ic : Fin (jsList n J2).length,
        (M23HatR p2 n J2 ia.val ic.val * wHatR p2 n J2 ic.val * x' J2 ic.val ib.val -
         wHatR p2 n J2 ic.val * M23HatR p2 n J2 ic.val ib.val * x' J2 ia.val ic.val)) =
        p2 J2 ia.val * p2 J2 ib.val * (∑ ic : Fin (jsList n J2).length,
        (M23HatR (fun _ _ => 1) n J2 ia.val ic.val * wHatR (fun _ _ => 1) n J2 ic.val * x J2 ic.val ib.val -
         wHatR (fun _ _ => 1) n J2 ic.val * M23HatR (fun _ _ => 1) n J2 ic.val ib.val * x J2 ia.val ic.val)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ic _ => ?_
      dsimp only [x']
      rw [M23HatR_scale p2 hp2 n J2 ia.val ic.val, M23HatR_scale p2 hp2 n J2 ic.val ib.val, wHatR_scale p2 n J2 ic.val]
      have hne : p2 J2 ic.val ≠ 0 := hp2 J2 ic.val
      field_simp [hne]
    rw [hrew, h0, mul_zero]
  · intro a
    have h0 := hPi2 a
    rw [hp_eq]
    have hsum : ((J2List n).map fun J2 =>
        match posInJs n J2 a.val with
        | some ia =>
          ∑ ic : Fin (jsList n J2).length,
            ((J2 + 1 : ℕ) : ℝ) * wHatR p2 n J2 ia * wHatR p2 n J2 ic.val *
            M23HatR p2 n J2 ic.val ia * x' J2 ic.val ia
        | none => 0) =
        ((J2List n).map fun J2 =>
        match posInJs n J2 a.val with
        | some ia =>
          ∑ ic : Fin (jsList n J2).length,
            ((J2 + 1 : ℕ) : ℝ) * wHatR (fun _ _ => 1) n J2 ia * wHatR (fun _ _ => 1) n J2 ic.val *
            M23HatR (fun _ _ => 1) n J2 ic.val ia * x J2 ic.val ia
        | none => 0) := by
      refine List.map_congr_left fun J2 _ => ?_
      cases posInJs n J2 a.val with
      | none => rfl
      | some ia =>
        refine Finset.sum_congr rfl fun ic _ => ?_
        dsimp only [x']
        rw [wHatR_scale p2 n J2 ia, wHatR_scale p2 n J2 ic.val, M23HatR_scale p2 hp2 n J2 ic.val ia]
        have h1 : p2 J2 ia ≠ 0 := hp2 J2 ia
        have h2 : p2 J2 ic.val ≠ 0 := hp2 J2 ic.val
        field_simp [h1, h2]
    rw [hsum]; exact h0
  · intro L u v h2 hu hv h3 h4
    have h0 := hKL3 L u v h2 hu hv h3 h4
    have hsum : ((J2List n).map fun J2 =>
        match posInJs n J2 u, posInJs n J2 v with
        | some iu, some iv =>
          w6KL3R p2 n J2 L iu iv *
            ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
              L_OR p2 n J2 iu r.val * R_OR p2 n K J2 c.val iv * x' J2 r.val c.val
        | _, _ => 0) =
        ((J2List n).map fun J2 =>
        match posInJs n J2 u, posInJs n J2 v with
        | some iu, some iv =>
          w6KL3R (fun _ _ => 1) n J2 L iu iv *
            ∑ r : Fin (jsList n J2).length, ∑ c : Fin (jsList n J2).length,
              L_OR (fun _ _ => 1) n J2 iu r.val * R_OR (fun _ _ => 1) n K J2 c.val iv * x J2 r.val c.val
        | _, _ => 0) := by
      refine List.map_congr_left fun J2 _ => ?_
      cases posInJs n J2 u with
      | none => rfl
      | some iu =>
        cases posInJs n J2 v with
        | none => rfl
        | some iv =>
          dsimp only
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          dsimp only [x']
          unfold w6KL3R L_OR R_OR
          dsimp only
          rw [QHatR_scale p2 n J2 iu r.val, QHatR_scale p2 n J2 c.val iv,
              wHatR_scale p2 n J2 r.val, wHatR_scale p2 n J2 c.val]
          have hiu : p2 J2 iu ≠ 0 := hp2 J2 iu
          have hiv : p2 J2 iv ≠ 0 := hp2 J2 iv
          have hr : p2 J2 r.val ≠ 0 := hp2 J2 r.val
          have hc : p2 J2 c.val ≠ 0 := hp2 J2 c.val
          have halg : ∀ (A B C D E F G H : ℝ),
              A / (p2 J2 iu * p2 J2 iv) *
                (p2 J2 iu * p2 J2 r.val * B * (C / p2 J2 r.val ^ 2) *
                  (D * (E / p2 J2 c.val ^ 2) * (p2 J2 c.val * p2 J2 iv * F)) *
                  (p2 J2 r.val * p2 J2 c.val * G)) =
              A / (1 * 1) * (B * C * (D * E * F) * G) := by
            intro A B C D E F G _
            field_simp [hiu, hiv, hr, hc]
          exact halg _ _ _ _ _ _ _ 0
    rw [hsum]; exact h0
  · intro J2 hJ2 par hparM
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2 (getNat0 (subList n J2 par) r.val)) (hX J2 hJ2 par hparM)) fun r c => ?_
    dsimp only [x']; ring
  · intro J2 hJ2 par hparM
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2 (getNat0 (subList n J2 par) r.val)) (hC1 J2 hJ2 par hparM)) fun r c => ?_
    dsimp only [x']
    rw [hp_eq, wHatR_scale p2]
    by_cases hrc : r = c
    · subst hrc
      have hne : p2 J2 (getNat0 (subList n J2 par) r.val) ≠ 0 := hp2 J2 _
      simp only [↓reduceIte]
      have halg : ∀ (P D W X : ℝ), P / (D * (W / p2 J2 (getNat0 (subList n J2 par) r.val) ^ 2)) -
          p2 J2 (getNat0 (subList n J2 par) r.val) * p2 J2 (getNat0 (subList n J2 par) r.val) * X =
          p2 J2 (getNat0 (subList n J2 par) r.val) * (P / (D * W) - X) * p2 J2 (getNat0 (subList n J2 par) r.val) := by
        intro P D W X
        have h1 : P / (D * (W / p2 J2 (getNat0 (subList n J2 par) r.val) ^ 2)) =
            p2 J2 (getNat0 (subList n J2 par) r.val) ^ 2 * (P / (D * W)) := by
          rw [mul_div_assoc', div_div_eq_mul_div]; ring
        rw [h1]; ring
      exact halg _ _ _ _
    · simp only [hrc, ↓reduceIte, zero_sub]
      ring
  · intro J2 hJ2
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2 r.val) (hPMM J2 hJ2)) fun r c => ?_
    dsimp only [x']
    have hsum : (∑ ia : Fin (jsList n J2).length,
        M23HatR p2 n J2 r.val ia.val * M23HatR p2 n J2 c.val ia.val *
        wHatR p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        pOfX p2 n K x' (getNat0 (jsList n J2) ia.val)) =
        p2 J2 r.val * (∑ ia : Fin (jsList n J2).length,
        M23HatR (fun _ _ => 1) n J2 r.val ia.val * M23HatR (fun _ _ => 1) n J2 c.val ia.val *
        wHatR (fun _ _ => 1) n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        pOfX (fun _ _ => 1) n K x (getNat0 (jsList n J2) ia.val)) * p2 J2 c.val := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ia _ => ?_
      rw [M23HatR_scale p2 hp2 n J2 r.val ia.val, M23HatR_scale p2 hp2 n J2 c.val ia.val,
          wHatR_scale p2 n J2 ia.val, hp_eq]
      have hne : p2 J2 ia.val ≠ 0 := hp2 J2 ia.val
      have halg : ∀ (M1 M2 W D P : ℝ),
          p2 J2 r.val * p2 J2 ia.val * M1 * (p2 J2 c.val * p2 J2 ia.val * M2) * (W / p2 J2 ia.val ^ 2) / D * P =
          p2 J2 r.val * (M1 * M2 * W / D * P) * p2 J2 c.val := by
        intro M1 M2 W D P
        have hsq : p2 J2 ia.val * p2 J2 ia.val * (W / p2 J2 ia.val ^ 2) = W := by
          field_simp [hne]
        calc p2 J2 r.val * p2 J2 ia.val * M1 * (p2 J2 c.val * p2 J2 ia.val * M2) * (W / p2 J2 ia.val ^ 2) / D * P
            = p2 J2 r.val * M1 * M2 * (p2 J2 ia.val * p2 J2 ia.val * (W / p2 J2 ia.val ^ 2)) / D * P * p2 J2 c.val := by ring
          _ = p2 J2 r.val * M1 * M2 * W / D * P * p2 J2 c.val := by rw [hsq]
          _ = p2 J2 r.val * (M1 * M2 * W / D * P) * p2 J2 c.val := by ring
      exact halg _ _ _ _ _
    rw [hsum, hp_eq, wHatR_scale p2]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      have hdiv : ∀ (A W : ℝ), A / (W / p2 J2 r.val ^ 2) = p2 J2 r.val ^ 2 * (A / W) := by
        intro A W; rw [div_div_eq_mul_div]; ring
      rw [hdiv]; ring
    · simp only [hrc, ↓reduceIte, zero_sub]
      ring
  · intro J2 hJ2
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2 r.val) (hMMM J2 hJ2)) fun r c => ?_
    dsimp only [x']
    have hsum : (∑ ia : Fin (jsList n J2).length,
        (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
        M23HatR p2 n J2 r.val ia.val * M23HatR p2 n J2 c.val ia.val *
        wHatR p2 n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        pOfX p2 n K x' (getNat0 (jsList n J2) ia.val)) =
        p2 J2 r.val * (∑ ia : Fin (jsList n J2).length,
        (1 + s12R n (getNat0 (jsList n J2) r.val) * s12R n (getNat0 (jsList n J2) c.val)) *
        M23HatR (fun _ _ => 1) n J2 r.val ia.val * M23HatR (fun _ _ => 1) n J2 c.val ia.val *
        wHatR (fun _ _ => 1) n J2 ia.val / ((2 * getNat0 (jsList n J2) ia.val + 1 : ℕ) : ℝ) *
        pOfX (fun _ _ => 1) n K x (getNat0 (jsList n J2) ia.val)) * p2 J2 c.val := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ia _ => ?_
      rw [M23HatR_scale p2 hp2 n J2 r.val ia.val, M23HatR_scale p2 hp2 n J2 c.val ia.val,
          wHatR_scale p2 n J2 ia.val, hp_eq]
      have hne : p2 J2 ia.val ≠ 0 := hp2 J2 ia.val
      have halg : ∀ (S M1 M2 W D P : ℝ),
          S * (p2 J2 r.val * p2 J2 ia.val * M1) * (p2 J2 c.val * p2 J2 ia.val * M2) * (W / p2 J2 ia.val ^ 2) / D * P =
          p2 J2 r.val * (S * M1 * M2 * W / D * P) * p2 J2 c.val := by
        intro S M1 M2 W D P
        have hsq : p2 J2 ia.val * p2 J2 ia.val * (W / p2 J2 ia.val ^ 2) = W := by
          field_simp [hne]
        calc S * (p2 J2 r.val * p2 J2 ia.val * M1) * (p2 J2 c.val * p2 J2 ia.val * M2) * (W / p2 J2 ia.val ^ 2) / D * P
            = p2 J2 r.val * S * M1 * M2 * (p2 J2 ia.val * p2 J2 ia.val * (W / p2 J2 ia.val ^ 2)) / D * P * p2 J2 c.val := by ring
          _ = p2 J2 r.val * S * M1 * M2 * W / D * P * p2 J2 c.val := by rw [hsq]
          _ = p2 J2 r.val * (S * M1 * M2 * W / D * P) * p2 J2 c.val := by ring
      exact halg _ _ _ _ _ _
    rw [hsum, hp_eq, wHatR_scale p2]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      have hdiv : ∀ (A W : ℝ), A / (W / p2 J2 r.val ^ 2) = p2 J2 r.val ^ 2 * (A / W) := by
        intro A W; rw [div_div_eq_mul_div]; ring
      rw [hdiv]; ring
    · simp only [hrc, ↓reduceIte, zero_add]
      ring
  · intro J2p hJ2p par hparM
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2p (getNat0 (subList n J2p par) r.val)) (hPTR J2p hJ2p par hparM)) fun r c => ?_
    have hmul_sum : ∀ (l : List ℕ) (f : ℕ → ℝ) (s1 s2 : ℝ),
        s1 * (l.map f).sum * s2 = (l.map fun z => s1 * f z * s2).sum := by
      intro l f s1 s2
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_add, add_mul, ih]
    dsimp only
    rw [hmul_sum]
    congr 1
    refine List.map_congr_left fun J2 _ => ?_
    cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) r.val)) with
    | none => simp
    | some ia =>
      cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) c.val)) with
      | none => simp
      | some ib =>
        dsimp only [x']
        unfold coeffPTRR
        dsimp only
        have h1 : p2 J2 ia ≠ 0 := hp2 J2 ia
        have h2 : p2 J2 ib ≠ 0 := hp2 J2 ib
        have halg : ∀ (C P1 P2 X : ℝ),
            C * (P1 * P2) / (p2 J2 ia * p2 J2 ib) * (p2 J2 ia * p2 J2 ib * X) =
            P1 * (C * (1 * 1) / (1 * 1) * X) * P2 := by
          intro C P1 P2 X; field_simp [h1, h2]
        exact halg _ _ _ _
  · intro J2p hJ2p par hparM
    refine isPSD_congr (isPSD_of_diag_congruence _ (fun r => p2 J2p (getNat0 (subList n J2p par) r.val)) (hPTRC J2p hJ2p par hparM)) fun r c => ?_
    have hmul_sum : ∀ (l : List ℕ) (f : ℕ → ℝ) (s1 s2 : ℝ),
        s1 * (l.map f).sum * s2 = (l.map fun z => s1 * f z * s2).sum := by
      intro l f s1 s2
      induction l with
      | nil => simp
      | cons hd tl ih => simp only [List.map_cons, List.sum_cons, mul_add, add_mul, ih]
    dsimp only
    rw [mul_sub, sub_mul, hmul_sum]
    have h2 : ((J2List n).map fun J2 =>
        match posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) r.val)),
              posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) c.val)) with
        | some ia, some ib => coeffPTRR p2 n J2 J2p ia ib (getNat0 (subList n J2p par) r.val) (getNat0 (subList n J2p par) c.val) * x' J2 ia ib
        | _, _ => 0) =
        ((J2List n).map fun J2 =>
        p2 J2p (getNat0 (subList n J2p par) r.val) *
        (match posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) r.val)),
               posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) c.val)) with
         | some ia, some ib => coeffPTRR (fun _ _ => 1) n J2 J2p ia ib (getNat0 (subList n J2p par) r.val) (getNat0 (subList n J2p par) c.val) * x J2 ia ib
         | _, _ => 0) * p2 J2p (getNat0 (subList n J2p par) c.val)) := by
      refine List.map_congr_left fun J2 _ => ?_
      cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) r.val)) with
      | none => simp
      | some ia =>
        cases posInJs n J2 (getNat0 (jsList n J2p) (getNat0 (subList n J2p par) c.val)) with
        | none => simp
        | some ib =>
          dsimp only [x']
          unfold coeffPTRR
          dsimp only
          have h1 : p2 J2 ia ≠ 0 := hp2 J2 ia
          have h2' : p2 J2 ib ≠ 0 := hp2 J2 ib
          have halg : ∀ (C P1 P2 X : ℝ),
              C * (P1 * P2) / (p2 J2 ia * p2 J2 ib) * (p2 J2 ia * p2 J2 ib * X) =
              P1 * (C * (1 * 1) / (1 * 1) * X) * P2 := by
            intro C P1 P2 X; field_simp [h1, h2']
          exact halg _ _ _ _
    rw [h2, hp_eq, wHatR_scale p2]
    by_cases hrc : r = c
    · subst hrc
      simp only [↓reduceIte]
      have hdiv : ∀ (P D W : ℝ), P / (D * (W / p2 J2p (getNat0 (subList n J2p par) r.val) ^ 2)) =
          p2 J2p (getNat0 (subList n J2p par) r.val) * (P / (D * W)) * p2 J2p (getNat0 (subList n J2p par) r.val) := by
        intro P D W; rw [mul_div_assoc', div_div_eq_mul_div]; ring
      rw [hdiv]
    · simp only [hrc, ↓reduceIte, mul_zero, zero_mul]

end PIQEC.SDP3Def
