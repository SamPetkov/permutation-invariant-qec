import PIQEC.SDP3Def
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zero-GCD Exact Scaled Integer Arithmetic & Fast Recurrence Racah Engine (`SDP3Arith`)

Provides the pure-kernel computational primitives used by `SDP3Check` to verify
exact 3-copy `SU(2)` SDP infeasibility certificates with ZERO `native_decide`,
ZERO `sorry`, and ZERO `gcd` calls:
  1. `QInt` unreduced exact rationals with positive denominator `denm1 + 1` and
     exact common-denominator accumulation (`scaleToCommon` / `sumToCommon`).
  2. `pow2Z` exact power-of-2 scaling factors `2^e` (`e : ℤ`).
  3. `UTMat` transposed upper-triangular matrices (storing `cols[c]` of length `c + 1`)
     for exact Gram products `Uᵀ U` (`gramInt`) and Rump congruences `Pᵀ A P` (`congrInt`,
     `isSymDDInt`), both proven sound against `SDP3Core.gramMat` and `SDP3Core.IsSymDD`.
  4. `racahRec`: exact integer recurrence for Wigner `6j` Racah sums using `factList`
     only at `tmin`, proven identically equal to `DualLP.exactRacahSum`.
-/

namespace PIQEC.SDP3Arith

open scoped BigOperators
open PIQEC.QRep PIQEC.SDP3Core PIQEC.DualLP PIQEC.DualLPFast PIQEC.SDP3Def

-- ============================================================
-- 1. Safe List Indexing & Dot Product Helpers
-- ============================================================

def getInt0 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getInt0 xs k

def getRow0 : List (List ℤ) → ℕ → List ℤ
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getRow0 rs k

def getMat0 (M : List (List ℤ)) (r c : ℕ) : ℤ :=
  getInt0 (getRow0 M r) c

lemma getInt0_eq_getElem (l : List ℤ) (k : ℕ) (hk : k < l.length) :
    getInt0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getInt0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

lemma getInt0_of_ge (l : List ℤ) (k : ℕ) (hk : l.length ≤ k) :
    getInt0 l k = 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k => simp only [getInt0]; exact ih k (by simp at hk; omega)

lemma getRow0_eq_getElem (l : List (List ℤ)) (k : ℕ) (hk : k < l.length) :
    getRow0 l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k => simp only [getRow0, List.getElem_cons_succ]; exact ih k (by simpa using hk)

lemma getInt0_map {α : Type*} (f : α → ℤ) (l : List α) (k : ℕ) (hk : k < l.length) :
    getInt0 (l.map f) k = f (l[k]) := by
  rw [getInt0_eq_getElem _ k (by simpa using hk), List.getElem_map]

lemma getRow0_map {α : Type*} (f : α → List ℤ) (l : List α) (k : ℕ) (hk : k < l.length) :
    getRow0 (l.map f) k = f (l[k]) := by
  rw [getRow0_eq_getElem _ k (by simpa using hk), List.getElem_map]

/-- Tail-recursive integer dot product stopping at `min(len a, len b)`. -/
def dotZipAux : List ℤ → List ℤ → ℤ → ℤ
  | x :: xs, y :: ys, acc => dotZipAux xs ys (acc + x * y)
  | _, _, acc => acc

def dotZip (a b : List ℤ) : ℤ := dotZipAux a b 0

private lemma dotZipAux_add (a b : List ℤ) (acc : ℤ) :
    dotZipAux a b acc = acc + dotZipAux a b 0 := by
  induction a generalizing b acc with
  | nil => simp [dotZipAux]
  | cons x xs ih =>
    cases b with
    | nil => simp [dotZipAux]
    | cons y ys =>
      unfold dotZipAux
      rw [ih ys (acc + x * y), ih ys (0 + x * y)]
      ring

lemma dotZip_eq_fin_sum (m : ℕ) (a b : List ℤ) (ha : a.length ≤ m) (hb : b.length ≤ m) :
    dotZip a b = ∑ k : Fin m, getInt0 a k.val * getInt0 b k.val := by
  unfold dotZip
  induction m generalizing a b with
  | zero =>
    have ha0 : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ha0; simp [dotZipAux]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    cases a with
    | nil =>
      simp only [dotZipAux, getInt0, zero_mul, zero_add]
      symm; apply Finset.sum_eq_zero; intro k _; simp
    | cons x xs =>
      cases b with
      | nil =>
        simp only [dotZipAux, getInt0, mul_zero, zero_add]
        symm; apply Finset.sum_eq_zero; intro k _; simp
      | cons y ys =>
        unfold dotZipAux
        rw [dotZipAux_add xs ys (0 + x * y), zero_add]
        have h1 := ih xs ys (by simp at ha; omega) (by simp at hb; omega)
        rw [h1]
        rfl

/-- Transpose an `m × p` matrix stored as a list of rows (`m` rows of length `p`) into `p` columns. -/
def transposeInt (p : ℕ) (rows : List (List ℤ)) : List (List ℤ) :=
  (List.range p).map fun c => rows.map fun row => getInt0 row c

lemma getMat0_transposeInt (p : ℕ) (rows : List (List ℤ)) (c r : ℕ)
    (hc : c < p) (hr : r < rows.length) :
    getMat0 (transposeInt p rows) c r = getMat0 rows r c := by
  unfold getMat0 transposeInt
  rw [getRow0_map _ (List.range p) c (by simpa using hc)]
  simp only [List.getElem_range]
  rw [getInt0_map _ rows r hr, getRow0_eq_getElem rows r hr]

lemma length_getRow0_transposeInt (p : ℕ) (rows : List (List ℤ)) (c : ℕ) (hc : c < p) :
    (getRow0 (transposeInt p rows) c).length = rows.length := by
  unfold transposeInt
  rw [getRow0_map _ (List.range p) c (by simpa using hc), List.length_map]

-- ============================================================
-- 2. Unreduced Exact Rationals (`QInt`) & Common-Denominator Sum
-- ============================================================

structure QInt where
  num : ℤ
  denm1 : ℕ
  deriving Repr, DecidableEq

namespace QInt

def den (q : QInt) : ℕ := q.denm1 + 1

lemma den_pos (q : QInt) : 0 < q.den := Nat.succ_pos _

lemma den_cast_pos (q : QInt) : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos

lemma den_cast_ne_zero (q : QInt) : (q.den : ℝ) ≠ 0 := ne_of_gt q.den_cast_pos

noncomputable def toReal (q : QInt) : ℝ := (q.num : ℝ) / (q.den : ℝ)

def zero : QInt := ⟨0, 0⟩
def one : QInt := ⟨1, 0⟩
def ofInt (z : ℤ) : QInt := ⟨z, 0⟩
def ofNat (n : ℕ) : QInt := ⟨(n : ℤ), 0⟩

def mkPos (num : ℤ) (den : ℕ) : QInt := ⟨num, den - 1⟩

lemma mkPos_toReal (num : ℤ) (den : ℕ) (hd : 0 < den) :
    (mkPos num den).toReal = (num : ℝ) / (den : ℝ) := by
  unfold toReal mkPos QInt.den
  have h : den - 1 + 1 = den := by omega
  rw [h]

lemma zero_toReal : zero.toReal = 0 := by simp [toReal, zero, den]
lemma one_toReal : one.toReal = 1 := by simp [toReal, one, den]
lemma ofInt_toReal (z : ℤ) : (ofInt z).toReal = (z : ℝ) := by simp [toReal, ofInt, den]
lemma ofNat_toReal (n : ℕ) : (ofNat n).toReal = (n : ℝ) := by simp [toReal, ofNat, den]

def neg (q : QInt) : QInt := ⟨-q.num, q.denm1⟩
def add (a b : QInt) : QInt := ⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den - 1⟩
def sub (a b : QInt) : QInt := ⟨a.num * (b.den : ℤ) - b.num * (a.den : ℤ), a.den * b.den - 1⟩
def mul (a b : QInt) : QInt := ⟨a.num * b.num, a.den * b.den - 1⟩

lemma neg_toReal (q : QInt) : q.neg.toReal = -q.toReal := by
  unfold toReal neg den; push_cast; ring

lemma add_toReal (a b : QInt) : (a.add b).toReal = a.toReal + b.toReal := by
  unfold toReal add den
  have hpos : 0 < (a.denm1 + 1) * (b.denm1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have heq : (a.denm1 + 1) * (b.denm1 + 1) - 1 + 1 = (a.denm1 + 1) * (b.denm1 + 1) := by omega
  rw [heq]
  have ha : ((a.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb : ((b.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

lemma sub_toReal (a b : QInt) : (a.sub b).toReal = a.toReal - b.toReal := by
  unfold toReal sub den
  have hpos : 0 < (a.denm1 + 1) * (b.denm1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have heq : (a.denm1 + 1) * (b.denm1 + 1) - 1 + 1 = (a.denm1 + 1) * (b.denm1 + 1) := by omega
  rw [heq]
  have ha : ((a.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb : ((b.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

lemma mul_toReal (a b : QInt) : (a.mul b).toReal = a.toReal * b.toReal := by
  unfold toReal mul den
  have hpos : 0 < (a.denm1 + 1) * (b.denm1 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have heq : (a.denm1 + 1) * (b.denm1 + 1) - 1 + 1 = (a.denm1 + 1) * (b.denm1 + 1) := by omega
  rw [heq]
  have ha : ((a.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hb : ((b.denm1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp [ha, hb]

def eqBool (a b : QInt) : Bool := a.num * (b.den : ℤ) == b.num * (a.den : ℤ)
def lt0Bool (a : QInt) : Bool := decide (a.num < 0)
def ge0Bool (a : QInt) : Bool := decide (0 ≤ a.num)

lemma eqBool_sound (a b : QInt) (h : eqBool a b = true) : a.toReal = b.toReal := by
  unfold eqBool at h
  have hz : a.num * (b.den : ℤ) = b.num * (a.den : ℤ) := by simpa using h
  have hR : (a.num : ℝ) * (b.den : ℝ) = (b.num : ℝ) * (a.den : ℝ) := by exact_mod_cast hz
  unfold toReal
  rw [div_eq_div_iff a.den_cast_ne_zero b.den_cast_ne_zero]
  exact hR

lemma lt0Bool_sound (a : QInt) (h : lt0Bool a = true) : a.toReal < 0 := by
  unfold lt0Bool at h
  have hlt : a.num < 0 := of_decide_eq_true h
  have hR : (a.num : ℝ) < 0 := Int.cast_lt_zero.mpr hlt
  exact div_neg_of_neg_of_pos hR a.den_cast_pos

lemma ge0Bool_sound (a : QInt) (h : ge0Bool a = true) : 0 ≤ a.toReal := by
  unfold ge0Bool at h
  have hge : 0 ≤ a.num := of_decide_eq_true h
  have hR : (0 : ℝ) ≤ (a.num : ℝ) := by exact_mod_cast hge
  exact div_nonneg hR (le_of_lt a.den_cast_pos)

/-- Zero-GCD exact rescaling of `q` onto a target positive common denominator `D`. -/
def scaleToCommon (D : ℕ) (q : QInt) : Option ℤ :=
  if q.num == 0 then some 0
  else if D % q.den == 0 then some (q.num * ((D / q.den : ℕ) : ℤ)) else none

lemma scaleToCommon_sound (D : ℕ) (hD : 0 < D) (q : QInt) (v : ℤ)
    (h : scaleToCommon D q = some v) :
    q.toReal = (v : ℝ) / (D : ℝ) := by
  unfold scaleToCommon at h
  by_cases h0 : q.num = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp [toReal, h0]
  · have hbeq : (q.num == 0) = false := beq_false_of_ne h0
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hdvd
    have hm : D % q.den = 0 := by simpa using hdvd
    have hv : v = q.num * ((D / q.den : ℕ) : ℤ) := (Option.some.inj h).symm
    subst hv
    have hmul : q.den * (D / q.den) = D := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
    have hDne : (D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hD)
    have hmulR : (q.den : ℝ) * ((D / q.den : ℕ) : ℝ) = (D : ℝ) := by exact_mod_cast hmul
    unfold toReal
    rw [div_eq_div_iff q.den_cast_ne_zero hDne]
    push_cast
    calc (q.num : ℝ) * (D : ℝ) = (q.num : ℝ) * ((q.den : ℝ) * ((D / q.den : ℕ) : ℝ)) := by rw [hmulR]
      _ = (q.num : ℝ) * ((D / q.den : ℕ) : ℝ) * (q.den : ℝ) := by ring

/-- Zero-GCD exact sum of a list of `QInt`s onto a common denominator `D`. -/
def sumToCommonAux (D : ℕ) : List QInt → ℤ → Option ℤ
  | [], acc => some acc
  | q :: qs, acc =>
    match scaleToCommon D q with
    | some v => sumToCommonAux D qs (acc + v)
    | none => none

def sumToCommon (D : ℕ) (qs : List QInt) : Option ℤ := sumToCommonAux D qs 0

private lemma sumToCommonAux_sound (D : ℕ) (hD : 0 < D) (qs : List QInt) (acc tot : ℤ)
    (h : sumToCommonAux D qs acc = some tot) :
    (acc : ℝ) / (D : ℝ) + (qs.map QInt.toReal).sum = (tot : ℝ) / (D : ℝ) := by
  induction qs generalizing acc with
  | nil =>
    simp only [sumToCommonAux, Option.some.injEq] at h
    subst h; simp
  | cons q qs ih =>
    unfold sumToCommonAux at h
    cases hs : scaleToCommon D q with
    | none => rw [hs] at h; cases h
    | some v =>
      rw [hs] at h
      have hq := scaleToCommon_sound D hD q v hs
      have hih := ih (acc + v) h
      simp only [List.map_cons, List.sum_cons]
      have hadd : ((acc + v : ℤ) : ℝ) / (D : ℝ) = (acc : ℝ) / (D : ℝ) + (v : ℝ) / (D : ℝ) := by
        push_cast; ring
      rw [hq]; linarith

lemma sumToCommon_sound (D : ℕ) (hD : 0 < D) (qs : List QInt) (tot : ℤ)
    (h : sumToCommon D qs = some tot) :
    (qs.map QInt.toReal).sum = (tot : ℝ) / (D : ℝ) := by
  have h1 := sumToCommonAux_sound D hD qs 0 tot h
  simp only [Int.cast_zero, zero_div, zero_add] at h1
  exact h1

end QInt

-- ============================================================
-- 3. Exact Power-of-2 Scaling (`pow2Z`)
-- ============================================================

def pow2Num (e : ℤ) : ℕ := if 0 ≤ e then 2 ^ e.toNat else 1
def pow2Den (e : ℤ) : ℕ := if 0 ≤ e then 1 else 2 ^ (-e).toNat

lemma pow2Num_pos (e : ℤ) : 0 < pow2Num e := by
  unfold pow2Num; split_ifs <;> positivity

lemma pow2Den_pos (e : ℤ) : 0 < pow2Den e := by
  unfold pow2Den; split_ifs <;> positivity

noncomputable def pow2Z (e : ℤ) : ℝ := (pow2Num e : ℝ) / (pow2Den e : ℝ)

lemma pow2Z_pos (e : ℤ) : 0 < pow2Z e :=
  div_pos (Nat.cast_pos.mpr (pow2Num_pos e)) (Nat.cast_pos.mpr (pow2Den_pos e))

lemma pow2Z_ne_zero (e : ℤ) : pow2Z e ≠ 0 := ne_of_gt (pow2Z_pos e)

lemma pow2Z_eq_shift (eMin e : ℤ) (hle : eMin ≤ e) :
    pow2Z e = pow2Z eMin * ((2 ^ (e - eMin).toNat : ℕ) : ℝ) := by
  unfold pow2Z pow2Num pow2Den
  by_cases h1 : 0 ≤ eMin
  · have h2 : 0 ≤ e := by omega
    simp only [h1, h2, ↓reduceIte, Nat.cast_one, div_one]
    have hexp : e.toNat = eMin.toNat + (e - eMin).toNat := by omega
    rw [hexp, pow_add]; push_cast; ring
  · by_cases h2 : 0 ≤ e
    · simp only [h1, h2, ↓reduceIte, Nat.cast_one, div_one]
      have hexp : (e - eMin).toNat = e.toNat + (-eMin).toNat := by omega
      rw [hexp, pow_add]; push_cast
      have hne : ((2 : ℝ) ^ (-eMin).toNat) ≠ 0 := by positivity
      field_simp [hne]
    · simp only [h1, h2, ↓reduceIte, Nat.cast_one]
      have hexp : (-eMin).toNat = (-e).toNat + (e - eMin).toNat := by omega
      rw [hexp, pow_add]; push_cast
      have hne1 : ((2 : ℝ) ^ (-e).toNat) ≠ 0 := by positivity
      have hne2 : ((2 : ℝ) ^ (e - eMin).toNat) ≠ 0 := by positivity
      field_simp [hne1, hne2]

-- ============================================================
-- 4. Scaled Integer Matrices (`SMat`) & Transposed Upper-Triangular (`UTMat`)
-- ============================================================

structure SMat where
  denm1 : ℕ
  rows : List (List ℤ)
  deriving Repr, DecidableEq

namespace SMat

def den (M : SMat) : ℕ := M.denm1 + 1
lemma den_pos (M : SMat) : 0 < M.den := Nat.succ_pos _
lemma den_cast_pos (M : SMat) : (0 : ℝ) < (M.den : ℝ) := Nat.cast_pos.mpr M.den_pos
lemma den_cast_ne_zero (M : SMat) : (M.den : ℝ) ≠ 0 := ne_of_gt M.den_cast_pos

def entryInt (M : SMat) (r c : ℕ) : ℤ := getMat0 M.rows r c
noncomputable def toReal (M : SMat) (r c : ℕ) : ℝ := (M.entryInt r c : ℝ) / (M.den : ℝ)

def eqBool (m p : ℕ) (A B : SMat) : Bool :=
  (List.range m).all fun r =>
    let rowA := getRow0 A.rows r
    let rowB := getRow0 B.rows r
    (List.range p).all fun c =>
      getInt0 rowA c * (B.den : ℤ) == getInt0 rowB c * (A.den : ℤ)

lemma eqBool_sound (m p : ℕ) (A B : SMat) (h : eqBool m p A B = true) :
    ∀ r < m, ∀ c < p, A.toReal r c = B.toReal r c := by
  intro r hr c hc
  unfold eqBool at h
  rw [List.all_eq_true] at h
  have h1 := h r (List.mem_range.mpr hr)
  rw [List.all_eq_true] at h1
  have h2 := h1 c (List.mem_range.mpr hc)
  have hz : getInt0 (getRow0 A.rows r) c * (B.den : ℤ) = getInt0 (getRow0 B.rows r) c * (A.den : ℤ) := by
    simpa using h2
  have hR : (A.entryInt r c : ℝ) * (B.den : ℝ) = (B.entryInt r c : ℝ) * (A.den : ℝ) := by
    unfold entryInt getMat0; exact_mod_cast hz
  unfold toReal
  rw [div_eq_div_iff A.den_cast_ne_zero B.den_cast_ne_zero]
  exact hR

end SMat

/-- Transposed upper-triangular scaled matrix: `cols[c]` holds column `c` entries `0..c`. -/
structure UTMat where
  denm1 : ℕ
  cols : List (List ℤ)
  deriving Repr, DecidableEq

namespace UTMat

def den (U : UTMat) : ℕ := U.denm1 + 1
lemma den_pos (U : UTMat) : 0 < U.den := Nat.succ_pos _
lemma den_cast_pos (U : UTMat) : (0 : ℝ) < (U.den : ℝ) := Nat.cast_pos.mpr U.den_pos
lemma den_cast_ne_zero (U : UTMat) : (U.den : ℝ) ≠ 0 := ne_of_gt U.den_cast_pos

def entryInt (U : UTMat) (k c : ℕ) : ℤ :=
  if k ≤ c then getInt0 (getRow0 U.cols c) k else 0

noncomputable def toReal (U : UTMat) (k c : ℕ) : ℝ :=
  (U.entryInt k c : ℝ) / (U.den : ℝ)

lemma toReal_upperTri (U : UTMat) (k c : ℕ) (hlt : c < k) : U.toReal k c = 0 := by
  unfold toReal entryInt
  have hle : ¬ (k ≤ c) := by omega
  simp [hle]

def validCols (m : ℕ) (U : UTMat) : Bool :=
  (U.cols.length == m) &&
  (List.range m).all fun c => (getRow0 U.cols c).length == c + 1

lemma validCols_len (m : ℕ) (U : UTMat) (h : validCols m U = true) (c : ℕ) (hc : c < m) :
    (getRow0 U.cols c).length = c + 1 := by
  unfold validCols at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  simpa using h.2 c (List.mem_range.mpr hc)

lemma entryInt_eq_getInt0 (m : ℕ) (U : UTMat) (hv : validCols m U = true) (k c : ℕ) (hc : c < m) :
    U.entryInt k c = getInt0 (getRow0 U.cols c) k := by
  unfold entryInt
  by_cases hle : k ≤ c
  · rw [if_pos hle]
  · rw [if_neg hle]
    have hlen := validCols_len m U hv c hc
    exact (getInt0_of_ge (getRow0 U.cols c) k (by omega)).symm

def diagNonzero (m : ℕ) (U : UTMat) : Bool :=
  (List.range m).all fun i => getInt0 (getRow0 U.cols i) i != 0

lemma diagNonzero_sound (m : ℕ) (U : UTMat) (h : diagNonzero m U = true) :
    ∀ i : Fin m, U.toReal i.val i.val ≠ 0 := by
  intro i
  unfold diagNonzero at h
  rw [List.all_eq_true] at h
  have hi := h i.val (List.mem_range.mpr i.isLt)
  have hne : getInt0 (getRow0 U.cols i.val) i.val ≠ 0 := by simpa using hi
  unfold toReal entryInt
  simp only [le_refl, ↓reduceIte]
  exact div_ne_zero (Int.cast_ne_zero.mpr hne) U.den_cast_ne_zero

/-- Exact integer Gram matrix `Uᵀ U` (`m^3/6` ops via upper-triangular `dotZip`). -/
def gramRows (m : ℕ) (U : UTMat) : List (List ℤ) :=
  let cols := U.cols
  (List.range m).map fun r =>
    let colR := getRow0 cols r
    (List.range m).map fun c =>
      dotZip colR (getRow0 cols c)

def gramSMat (m : ℕ) (U : UTMat) : SMat :=
  ⟨U.den * U.den - 1, gramRows m U⟩

lemma gramSMat_toReal (m : ℕ) (U : UTMat) (hv : validCols m U = true) (r c : Fin m) :
    (gramSMat m U).toReal r.val c.val =
      gramMat (fun i j : Fin m => U.toReal i.val j.val) r c := by
  unfold gramSMat SMat.toReal SMat.entryInt SMat.den gramRows getMat0
  have hpos : 0 < U.den * U.den := Nat.mul_pos U.den_pos U.den_pos
  have hden : U.den * U.den - 1 + 1 = U.den * U.den := by omega
  rw [hden]
  rw [getRow0_map _ (List.range m) r.val (by simp [r.isLt])]
  simp only [List.getElem_range]
  rw [getInt0_map _ (List.range m) c.val (by simp [c.isLt])]
  simp only [List.getElem_range]
  have hlenR : (getRow0 U.cols r.val).length ≤ m := by rw [validCols_len m U hv r.val r.isLt]; omega
  have hlenC : (getRow0 U.cols c.val).length ≤ m := by rw [validCols_len m U hv c.val c.isLt]; omega
  rw [dotZip_eq_fin_sum m _ _ hlenR hlenC]
  unfold gramMat
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← entryInt_eq_getInt0 m U hv k.val r.val r.isLt,
      ← entryInt_eq_getInt0 m U hv k.val c.val c.isLt]
  unfold toReal
  ring

/-- Exact integer Rump congruence `B = Pᵀ A P` for upper-triangular `P` and `m × m` integer `A`. -/
def congrRows (m : ℕ) (P : UTMat) (A : List (List ℤ)) : List (List ℤ) :=
  -- Step 1: `T_cols[b][r] = ∑_{c ≤ b} A[r][c] * P[c, b] = dotZip A[r] P.cols[b]`
  let T_cols : List (List ℤ) :=
    (List.range m).map fun b =>
      let colP := getRow0 P.cols b
      (List.range m).map fun r => dotZip (getRow0 A r) colP
  -- Step 2: `B[a][b] = ∑_{r ≤ a} P[r, a] * T_cols[b][r] = dotZip P.cols[a] T_cols[b]`
  (List.range m).map fun a =>
    let colPa := getRow0 P.cols a
    (List.range m).map fun b => dotZip colPa (getRow0 T_cols b)

lemma congrRows_spec (m : ℕ) (P : UTMat) (hvP : validCols m P = true)
    (A : List (List ℤ)) (hA_len : ∀ r < m, (getRow0 A r).length = m) (a b : Fin m) :
    getMat0 (congrRows m P A) a.val b.val =
      ∑ r : Fin m, ∑ c : Fin m, P.entryInt r.val a.val * getMat0 A r.val c.val * P.entryInt c.val b.val := by
  unfold congrRows getMat0
  dsimp only
  set T_cols : List (List ℤ) :=
    (List.range m).map fun b =>
      let colP := getRow0 P.cols b
      (List.range m).map fun r => dotZip (getRow0 A r) colP
  rw [getRow0_map _ (List.range m) a.val (by simp [a.isLt])]
  simp only [List.getElem_range]
  rw [getInt0_map _ (List.range m) b.val (by simp [b.isLt])]
  simp only [List.getElem_range]
  have hlenPa : (getRow0 P.cols a.val).length ≤ m := by rw [validCols_len m P hvP a.val a.isLt]; omega
  have hlenTb : (getRow0 T_cols b.val).length ≤ m := by
    unfold T_cols
    rw [getRow0_map _ (List.range m) b.val (by simp [b.isLt]), List.length_map, List.length_range]
  rw [dotZip_eq_fin_sum m _ _ hlenPa hlenTb]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← entryInt_eq_getInt0 m P hvP r.val a.val a.isLt]
  have hTb_r : getInt0 (getRow0 T_cols b.val) r.val =
      ∑ c : Fin m, getMat0 A r.val c.val * P.entryInt c.val b.val := by
    unfold T_cols
    rw [getRow0_map _ (List.range m) b.val (by simp [b.isLt])]
    simp only [List.getElem_range]
    rw [getInt0_map _ (List.range m) r.val (by simp [r.isLt])]
    simp only [List.getElem_range]
    have hlenAr : (getRow0 A r.val).length ≤ m := le_of_eq (hA_len r.val r.isLt)
    have hlenPb : (getRow0 P.cols b.val).length ≤ m := by rw [validCols_len m P hvP b.val b.isLt]; omega
    rw [dotZip_eq_fin_sum m _ _ hlenAr hlenPb]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← entryInt_eq_getInt0 m P hvP c.val b.val b.isLt]
    rfl
  rw [hTb_r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold getMat0; ring

/-- Pure-integer symmetric diagonal dominance check on `m × m` matrix `B`. -/
def isSymDDInt (m : ℕ) (B : List (List ℤ)) : Bool :=
  (List.range m).all fun a =>
    let rowA := getRow0 B a
    let diag := getInt0 rowA a
    let symOk := (List.range m).all fun b => getInt0 rowA b == getMat0 B b a
    let offSum := (List.range m).foldl (fun acc b =>
      if b == a then acc else acc + (getInt0 rowA b).natAbs) (0 : ℕ)
    symOk && decide ((offSum : ℤ) ≤ diag)

private lemma foldl_natAbs_eq_fin_sum (m a : ℕ) (rowA : List ℤ) :
    (((List.range m).foldl (fun acc b =>
        if b == a then acc else acc + (getInt0 rowA b).natAbs) (0 : ℕ) : ℕ) : ℝ) =
      ∑ b : Fin m, if b.val = a then (0 : ℝ) else |(getInt0 rowA b.val : ℝ)| := by
  have hgen : ∀ (k : ℕ) (acc : ℕ),
      ((List.range k).foldl (fun acc b =>
          if b == a then acc else acc + (getInt0 rowA b).natAbs) acc : ℕ) =
        acc + (List.range k).foldl (fun acc b =>
          if b == a then acc else acc + (getInt0 rowA b).natAbs) 0 := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil, ih acc]
      split_ifs <;> omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hma : m = a
    · subst hma; simp only [beq_self_eq_true, ↓reduceIte, add_zero, ih]
    · have hbeq : (m == a) = false := beq_false_of_ne hma
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hma, Nat.cast_add, ih]
      congr 1
      have habs : ∀ z : ℤ, ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := fun z => by
        cases z with
        | ofNat k => simp
        | negSucc k =>
          have hneg : ((Int.negSucc k : ℤ) : ℝ) < 0 := by
            rw [Int.cast_negSucc]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          rw [abs_of_neg hneg, Int.cast_negSucc, Int.natAbs_negSucc]
          push_cast; ring
      exact habs (getInt0 rowA m)

/-- Soundness of pure-integer Rump congruence + symmetric diagonal dominance check! -/
theorem congrSymDD_sound (m : ℕ) (P : UTMat) (A_S : SMat)
    (hvP : validCols m P = true)
    (hA_len : ∀ r < m, (getRow0 A_S.rows r).length = m)
    (hDD : isSymDDInt m (congrRows m P A_S.rows) = true) :
    IsSymDD m (fun a b => ∑ r : Fin m, ∑ c : Fin m, P.toReal r.val a.val * A_S.toReal r.val c.val * P.toReal c.val b.val) := by
  set B := congrRows m P A_S.rows
  set D : ℝ := (A_S.den : ℝ) * (P.den : ℝ) ^ 2
  have hD_pos : 0 < D := by
    unfold D; exact mul_pos A_S.den_cast_pos (pow_pos P.den_cast_pos 2)
  have hB_eq : ∀ a b : Fin m,
      (∑ r : Fin m, ∑ c : Fin m, P.toReal r.val a.val * A_S.toReal r.val c.val * P.toReal c.val b.val) =
      (getMat0 B a.val b.val : ℝ) / D := by
    intro a b
    rw [congrRows_spec m P hvP A_S.rows hA_len a b]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold UTMat.toReal SMat.toReal SMat.entryInt D
    ring
  unfold isSymDDInt at hDD
  rw [List.all_eq_true] at hDD
  constructor
  · intro a b
    dsimp only
    rw [hB_eq a b, hB_eq b a]
    have ha := hDD a.val (List.mem_range.mpr a.isLt)
    rw [Bool.and_eq_true, List.all_eq_true] at ha
    have hsym := ha.1 b.val (List.mem_range.mpr b.isLt)
    have hz : getMat0 B a.val b.val = getMat0 B b.val a.val := by simpa [getMat0] using hsym
    rw [hz]
  · intro a
    dsimp only
    have ha := hDD a.val (List.mem_range.mpr a.isLt)
    rw [Bool.and_eq_true] at ha
    have hleZ : ((((List.range m).foldl (fun acc b =>
        if b == a.val then acc else acc + (getInt0 (getRow0 B a.val) b).natAbs) (0 : ℕ) : ℕ) : ℤ)) ≤
        getMat0 B a.val a.val := of_decide_eq_true ha.2
    have hleR : (((List.range m).foldl (fun acc b =>
        if b == a.val then acc else acc + (getInt0 (getRow0 B a.val) b).natAbs) (0 : ℕ) : ℕ) : ℝ) ≤
        (getMat0 B a.val a.val : ℝ) := by exact_mod_cast hleZ
    rw [foldl_natAbs_eq_fin_sum m a.val (getRow0 B a.val)] at hleR
    rw [hB_eq a a]
    have hsum_eq : (∑ c ∈ Finset.univ.erase a,
        |∑ r : Fin m, ∑ c_1 : Fin m, P.toReal r.val a.val * A_S.toReal r.val c_1.val * P.toReal c_1.val c.val|) =
        (∑ b : Fin m, if b.val = a.val then (0 : ℝ) else |(getInt0 (getRow0 B a.val) b.val : ℝ)|) / D := by
      have herase : (∑ b : Fin m, if b.val = a.val then (0 : ℝ) else |(getInt0 (getRow0 B a.val) b.val : ℝ)|) =
          ∑ c ∈ Finset.univ.erase a, |(getInt0 (getRow0 B a.val) c.val : ℝ)| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hne : c.val ≠ a.val := fun h => (Finset.mem_erase.mp hc).1 (Fin.ext h)
        rw [if_neg hne]
      rw [herase, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hB_eq a c, abs_div, abs_of_pos hD_pos]
      rfl
    rw [hsum_eq]
    exact div_le_div_of_nonneg_right hleR (le_of_lt hD_pos)

end UTMat

-- ============================================================
-- 5. Fast Recurrence Exact Racah Engine (`racahRec`)
-- ============================================================

def racahRecLoop (s1 s2 s3 s4 u1 u2 u3 : ℕ) : ℕ → ℕ → ℕ → ℤ → ℤ
  | _, 0, _, acc => acc
  | t, rem + 1, term, acc =>
    let t1 := t + 1
    let num := term * (t1 + 1) * (u1 - t) * (u2 - t) * (u3 - t)
    let den := (t1 - s1) * (t1 - s2) * (t1 - s3) * (t1 - s4)
    let term1 := num / den
    let acc1 := if t1 % 2 == 0 then acc + (term1 : ℤ) else acc - (term1 : ℤ)
    racahRecLoop s1 s2 s3 s4 u1 u2 u3 t1 rem term1 acc1

/-- Exact Wigner `6j` Racah integer using `factList` ONLY at `tmin`, then the recurrence! -/
def racahRec (fs : List ℕ) (a2 b2 c2 d2 e2 f2 : ℕ) : ℤ :=
  if triOk a2 b2 c2 && triOk a2 e2 f2 && triOk d2 b2 f2 && triOk d2 e2 c2 then
    let s1 := (a2 + b2 + c2) / 2
    let s2 := (a2 + e2 + f2) / 2
    let s3 := (d2 + b2 + f2) / 2
    let s4 := (d2 + e2 + c2) / 2
    let u1 := (a2 + b2 + d2 + e2) / 2
    let u2 := (b2 + c2 + e2 + f2) / 2
    let u3 := (c2 + a2 + f2 + d2) / 2
    let tmin := max (max s1 s2) (max s3 s4)
    let tmax := min u1 (min u2 u3)
    if tmin ≤ tmax then
      let num0 := getNat fs (tmin + 1)
      let den0 :=
        getNat fs (tmin - s1) * getNat fs (tmin - s2) *
        getNat fs (tmin - s3) * getNat fs (tmin - s4) *
        getNat fs (u1 - tmin) * getNat fs (u2 - tmin) *
        getNat fs (u3 - tmin)
      let term0 := num0 / den0
      let acc0 : ℤ := if tmin % 2 == 0 then (term0 : ℤ) else -(term0 : ℤ)
      racahRecLoop s1 s2 s3 s4 u1 u2 u3 tmin (tmax - tmin) term0 acc0
    else 0
  else 0

private def racahDen (s1 s2 s3 s4 u1 u2 u3 t : ℕ) : ℕ :=
  (t - s1).factorial * (t - s2).factorial * (t - s3).factorial * (t - s4).factorial *
  (u1 - t).factorial * (u2 - t).factorial * (u3 - t).factorial

private lemma racahDen_pos (s1 s2 s3 s4 u1 u2 u3 t : ℕ) :
    0 < racahDen s1 s2 s3 s4 u1 u2 u3 t := by
  unfold racahDen
  repeat apply Nat.mul_pos
  all_goals exact Nat.factorial_pos _

private lemma racahDen_dvd (s1 s2 s3 s4 u1 u2 u3 t : ℕ)
    (hs1 : s1 ≤ t) (hs2 : s2 ≤ t) (hs3 : s3 ≤ t) (hs4 : s4 ≤ t)
    (hu1 : t ≤ u1) (hu2 : t ≤ u2) (hu3 : t ≤ u3)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3) :
    racahDen s1 s2 s3 s4 u1 u2 u3 t ∣ (t + 1).factorial := by
  have hsum : (t - s1) + (t - s2) + (t - s3) + (t - s4) + (u1 - t) + (u2 - t) + (u3 - t) = t := by omega
  have h7 : racahDen s1 s2 s3 s4 u1 u2 u3 t ∣ t.factorial := by
    unfold racahDen
    have h1 := Nat.factorial_mul_factorial_dvd_factorial_add (t - s1) (t - s2)
    have h2 := dvd_trans (Nat.mul_dvd_mul_right h1 _) (Nat.factorial_mul_factorial_dvd_factorial_add _ (t - s3))
    have h3 := dvd_trans (Nat.mul_dvd_mul_right h2 _) (Nat.factorial_mul_factorial_dvd_factorial_add _ (t - s4))
    have h4 := dvd_trans (Nat.mul_dvd_mul_right h3 _) (Nat.factorial_mul_factorial_dvd_factorial_add _ (u1 - t))
    have h5 := dvd_trans (Nat.mul_dvd_mul_right h4 _) (Nat.factorial_mul_factorial_dvd_factorial_add _ (u2 - t))
    have h6 := dvd_trans (Nat.mul_dvd_mul_right h5 _) (Nat.factorial_mul_factorial_dvd_factorial_add _ (u3 - t))
    simpa only [hsum] using h6
  rw [Nat.factorial_succ]
  exact dvd_trans h7 (dvd_mul_left _ _)

private lemma racahTerm_step (s1 s2 s3 s4 u1 u2 u3 t : ℕ)
    (hs1 : s1 ≤ t) (hs2 : s2 ≤ t) (hs3 : s3 ≤ t) (hs4 : s4 ≤ t)
    (hu1 : t + 1 ≤ u1) (hu2 : t + 1 ≤ u2) (hu3 : t + 1 ≤ u3)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3) :
    ((t + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 t) * (t + 1 + 1) * (u1 - t) * (u2 - t) * (u3 - t) /
      ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) =
    (t + 1 + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) := by
  set T0 := (t + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 t
  set T1 := (t + 1 + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1)
  have hT0 : T0 * racahDen s1 s2 s3 s4 u1 u2 u3 t = (t + 1).factorial :=
    Nat.div_mul_cancel (racahDen_dvd s1 s2 s3 s4 u1 u2 u3 t hs1 hs2 hs3 hs4 (by omega) (by omega) (by omega) hbal)
  have hT1 : T1 * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) = (t + 1 + 1).factorial :=
    Nat.div_mul_cancel (racahDen_dvd s1 s2 s3 s4 u1 u2 u3 (t + 1) (by omega) (by omega) (by omega) (by omega) hu1 hu2 hu3 hbal)
  have hDrel : racahDen s1 s2 s3 s4 u1 u2 u3 t * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) =
      racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) * ((u1 - t) * (u2 - t) * (u3 - t)) := by
    unfold racahDen
    have hf1 : (t + 1 - s1).factorial = (t + 1 - s1) * (t - s1).factorial := by
      have : t + 1 - s1 = (t - s1) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hf2 : (t + 1 - s2).factorial = (t + 1 - s2) * (t - s2).factorial := by
      have : t + 1 - s2 = (t - s2) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hf3 : (t + 1 - s3).factorial = (t + 1 - s3) * (t - s3).factorial := by
      have : t + 1 - s3 = (t - s3) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hf4 : (t + 1 - s4).factorial = (t + 1 - s4) * (t - s4).factorial := by
      have : t + 1 - s4 = (t - s4) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hg1 : (u1 - t).factorial = (u1 - t) * (u1 - (t + 1)).factorial := by
      have : u1 - t = (u1 - (t + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hg2 : (u2 - t).factorial = (u2 - t) * (u2 - (t + 1)).factorial := by
      have : u2 - t = (u2 - (t + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hg3 : (u3 - t).factorial = (u3 - t) * (u3 - (t + 1)).factorial := by
      have : u3 - t = (u3 - (t + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    rw [hf1, hf2, hf3, hf4, hg1, hg2, hg3]; ring
  have hmul : T0 * (t + 1 + 1) * (u1 - t) * (u2 - t) * (u3 - t) * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) =
      T1 * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) := by
    calc T0 * (t + 1 + 1) * (u1 - t) * (u2 - t) * (u3 - t) * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1)
        = T0 * (t + 1 + 1) * (racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) * ((u1 - t) * (u2 - t) * (u3 - t))) := by ring
      _ = T0 * (t + 1 + 1) * (racahDen s1 s2 s3 s4 u1 u2 u3 t * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4))) := by rw [← hDrel]
      _ = ((t + 1 + 1) * (T0 * racahDen s1 s2 s3 s4 u1 u2 u3 t)) * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) := by ring
      _ = (t + 1 + 1).factorial * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) := by
            rw [hT0, ← Nat.factorial_succ]
      _ = (T1 * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1)) * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) := by rw [← hT1]
      _ = T1 * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) * racahDen s1 s2 s3 s4 u1 u2 u3 (t + 1) := by ring
  have hcancel : T0 * (t + 1 + 1) * (u1 - t) * (u2 - t) * (u3 - t) =
      T1 * ((t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4)) :=
    Nat.eq_of_mul_eq_mul_right (racahDen_pos s1 s2 s3 s4 u1 u2 u3 (t + 1)) hmul
  have hdpos : 0 < (t + 1 - s1) * (t + 1 - s2) * (t + 1 - s3) * (t + 1 - s4) := by
    repeat apply Nat.mul_pos
    all_goals omega
  rw [hcancel, Nat.mul_div_cancel _ hdpos]

private lemma racahRecLoop_eq_sum (s1 s2 s3 s4 u1 u2 u3 : ℕ)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3) :
    ∀ (rem t : ℕ) (acc : ℤ),
      s1 ≤ t → s2 ≤ t → s3 ≤ t → s4 ≤ t →
      t + rem ≤ u1 → t + rem ≤ u2 → t + rem ≤ u3 →
      racahRecLoop s1 s2 s3 s4 u1 u2 u3 t rem ((t + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 t) acc =
        acc + ∑ k : Fin rem,
          let tk := t + 1 + k.val
          let val : ℤ := ((tk + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tk : ℕ)
          if tk % 2 == 0 then val else -val := by
  intro rem
  induction rem with
  | zero => intro t acc _ _ _ _ _ _ _; simp [racahRecLoop]
  | succ rem ih =>
    intro t acc hs1 hs2 hs3 hs4 hu1 hu2 hu3
    unfold racahRecLoop
    dsimp only
    rw [racahTerm_step s1 s2 s3 s4 u1 u2 u3 t hs1 hs2 hs3 hs4 (by omega) (by omega) (by omega) hbal]
    rw [ih (t + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
    have hshift : (∑ k : Fin rem,
        let tk := t + 1 + 1 + k.val
        let val : ℤ := ((tk + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tk : ℕ)
        if tk % 2 == 0 then val else -val) =
        ∑ k : Fin rem,
        let tk := t + 1 + (k.val + 1)
        let val : ℤ := ((tk + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tk : ℕ)
        if tk % 2 == 0 then val else -val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : t + 1 + 1 + k.val = t + 1 + (k.val + 1) := by omega
      simp only [heq]
    rw [hshift]
    split_ifs <;> ring

private lemma racahIntLoop_eq_sum (M s1 s2 s3 s4 u1 u2 u3 tmin : ℕ)
    (hs1 : s1 ≤ tmin) (hs2 : s2 ≤ tmin) (hs3 : s3 ≤ tmin) (hs4 : s4 ≤ tmin)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3) :
    ∀ (k : ℕ) (acc : ℤ),
      tmin + k ≤ u1 + 1 → tmin + k ≤ u2 + 1 → tmin + k ≤ u3 + 1 → tmin + k ≤ M →
      racahIntLoop (factList M) s1 s2 s3 s4 u1 u2 u3 tmin k acc =
        acc + ∑ j : Fin k,
          let tj := tmin + j.val
          let val : ℤ := ((tj + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tj : ℕ)
          if tj % 2 == 0 then val else -val := by
  intro k
  induction k with
  | zero => intro acc _ _ _ _; simp [racahIntLoop]
  | succ k ih =>
    intro acc hu1 hu2 hu3 hM
    unfold racahIntLoop
    dsimp only
    rw [getNat_factList M (tmin + k + 1) (by omega),
        getNat_factList M (tmin + k - s1) (by omega),
        getNat_factList M (tmin + k - s2) (by omega),
        getNat_factList M (tmin + k - s3) (by omega),
        getNat_factList M (tmin + k - s4) (by omega),
        getNat_factList M (u1 - (tmin + k)) (by omega),
        getNat_factList M (u2 - (tmin + k)) (by omega),
        getNat_factList M (u3 - (tmin + k)) (by omega)]
    rw [ih _ (by omega) (by omega) (by omega) (by omega)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    unfold racahDen
    split_ifs <;> ring

/-- Exact identity: `racahRec (factList M)` equals `exactRacahInt (factList M)`, hence `exactRacahSum`! -/
theorem racahRec_toReal (M a2 b2 c2 d2 e2 f2 : ℕ)
    (hM : (a2 + b2 + d2 + e2) / 2 + 1 ≤ M) :
    (racahRec (factList M) a2 b2 c2 d2 e2 f2 : ℝ) =
      (exactRacahSum a2 b2 c2 d2 e2 f2).toReal := by
  rw [← exactRacahInt_toReal M a2 b2 c2 d2 e2 f2 hM]
  congr 1
  unfold racahRec exactRacahInt
  by_cases ht : (triOk a2 b2 c2 && triOk a2 e2 f2 && triOk d2 b2 f2 && triOk d2 e2 c2) = true
  · simp only [ht, ↓reduceIte]
    set s1 := (a2 + b2 + c2) / 2
    set s2 := (a2 + e2 + f2) / 2
    set s3 := (d2 + b2 + f2) / 2
    set s4 := (d2 + e2 + c2) / 2
    set u1 := (a2 + b2 + d2 + e2) / 2
    set u2 := (b2 + c2 + e2 + f2) / 2
    set u3 := (c2 + a2 + f2 + d2) / 2
    set tmin := max (max s1 s2) (max s3 s4)
    set tmax := min u1 (min u2 u3)
    have hp1 : (a2 + b2 + c2) % 2 = 0 := by
      simp only [Bool.and_eq_true, triOk, beq_iff_eq] at ht; exact ht.1.1.1.1.1
    have hp2 : (a2 + e2 + f2) % 2 = 0 := by
      simp only [Bool.and_eq_true, triOk, beq_iff_eq] at ht; exact ht.1.1.2.1.1
    have hp3 : (d2 + b2 + f2) % 2 = 0 := by
      simp only [Bool.and_eq_true, triOk, beq_iff_eq] at ht; exact ht.1.2.1.1
    have hp4 : (d2 + e2 + c2) % 2 = 0 := by
      simp only [Bool.and_eq_true, triOk, beq_iff_eq] at ht; exact ht.2.1.1
    have hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3 := by omega
    by_cases hle : tmin ≤ tmax
    · simp only [hle, ↓reduceIte]
      have hM_tmin : tmin + 1 ≤ M := by omega
      rw [getNat_factList M (tmin + 1) hM_tmin,
          getNat_factList M (tmin - s1) (by omega),
          getNat_factList M (tmin - s2) (by omega),
          getNat_factList M (tmin - s3) (by omega),
          getNat_factList M (tmin - s4) (by omega),
          getNat_factList M (u1 - tmin) (by omega),
          getNat_factList M (u2 - tmin) (by omega),
          getNat_factList M (u3 - tmin) (by omega)]
      have hL := racahRecLoop_eq_sum s1 s2 s3 s4 u1 u2 u3 hbal (tmax - tmin) tmin
        (if tmin % 2 == 0 then (((tmin + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) : ℤ)
         else -(((tmin + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) : ℤ))
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hR := racahIntLoop_eq_sum M s1 s2 s3 s4 u1 u2 u3 tmin
        (by omega) (by omega) (by omega) (by omega) hbal (tmax - tmin + 1) 0
        (by omega) (by omega) (by omega) (by omega)
      change racahRecLoop s1 s2 s3 s4 u1 u2 u3 tmin (tmax - tmin)
          ((tmin + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tmin)
          (if tmin % 2 == 0 then (((tmin + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) : ℤ)
           else -(((tmin + 1).factorial / racahDen s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) : ℤ)) = _
      rw [hL, hR, zero_add, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : tmin + 1 + k.val = tmin + (k.val + 1) := by omega
      simp only [heq]
    · simp only [hle, ↓reduceIte]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]

end PIQEC.SDP3Arith
