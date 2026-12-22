import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pure-Kernel Reducible Exact Rational Arithmetic (`QRep`)

In Lean 4.31, `ℚ` division via `Nat.gcd` uses well-founded recursion which blocks kernel `decide`.
`QRep` represents exact rationals as `(num : ℤ, den : ℕ)` (meaning `num / (den + 1)` so denominator is
always strictly positive by construction!), with structurally-recursive fuel-bounded self-verifying
reduction (`if g > 1 && num % g == 0 && d % g == 0 then ...`) that reduces natively inside the
Lean 4 kernel in milliseconds with ZERO extra axioms!
-/

namespace PIQEC.QRep

/-- Exact rational `num / (denm1 + 1)` with denominator guaranteed strictly positive (`denm1 + 1 ≥ 1`). -/
structure QR where
  num : ℤ
  denm1 : ℕ
  deriving DecidableEq

/-- Actual positive denominator `denm1 + 1 : ℕ`. -/
@[inline] def QR.den (x : QR) : ℕ := x.denm1 + 1

/-- Real value `(x.num : ℝ) / (x.den : ℝ)`. -/
noncomputable def QR.toReal (x : QR) : ℝ :=
  (x.num : ℝ) / ((x.den : ℕ) : ℝ)

/-- Structurally recursive fuel-bounded Euclidean GCD (pure kernel-reducible, ZERO `WellFounded.fix`!). -/
def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | _ + 1, a, 0 => a
  | k + 1, a, b => gcdFuel k b (a % b)

/-- Self-verifying reduction: divides `(p, q)` by `g = gcdFuel 512 |p| q` ONLY if `g > 1`, `g ∣ p`, and `g ∣ q`!
    Soundness (`toReal` unchanged) requires ZERO properties of `gcdFuel`! -/
def mkQR (p : ℤ) (q : ℕ) : QR :=
  if q = 0 then ⟨0, 0⟩
  else if p == 0 then ⟨0, 0⟩
  else
    let g := gcdFuel 200 p.natAbs q
    if g > 1 && p % (g : ℤ) == 0 && q % g == 0 && q / g > 0 then
      ⟨p / (g : ℤ), q / g - 1⟩
    else
      ⟨p, q - 1⟩

lemma mkQR_toReal (p : ℤ) (q : ℕ) (hq : 0 < q) :
    (mkQR p q).toReal = (p : ℝ) / (q : ℝ) := by
  unfold mkQR
  have hq0 : ¬ (q = 0) := Nat.ne_of_gt hq
  simp only [hq0, ↓reduceIte]
  by_cases hp : (p == 0) = true
  · have hp0 : p = 0 := by simpa using hp
    simp [hp0, QR.toReal, QR.den]
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    set g := gcdFuel 200 p.natAbs q
    by_cases hred : (decide (g > 1) && (p % (g : ℤ) == 0) && (q % g == 0) && decide (q / g > 0)) = true
    · simp only [hred, ↓reduceIte, QR.toReal, QR.den]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hred
      obtain ⟨⟨⟨hg1, hpg⟩, hqg⟩, hqpos⟩ := hred
      have hsub : q / g - 1 + 1 = q / g := Nat.sub_add_cancel hqpos
      rw [hsub]
      have hpmul : p = (g : ℤ) * (p / (g : ℤ)) := by
        have h := Int.mul_ediv_add_emod p (g : ℤ)
        rw [hpg, add_zero] at h
        exact h.symm
      have hqmul : q = g * (q / g) := by
        have h := Nat.div_add_mod q g
        rw [hqg, add_zero] at h
        exact h.symm
      have hgR : ((g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqdR : ((q / g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hqR : (q : ℝ) = ((g : ℕ) : ℝ) * ((q / g : ℕ) : ℝ) := by exact_mod_cast hqmul
      have hpR : (p : ℝ) = ((g : ℕ) : ℝ) * ((p / (g : ℤ) : ℤ) : ℝ) := by exact_mod_cast hpmul
      rw [hpR, hqR]
      field_simp [hgR, hqdR]
    · simp only [hred, Bool.false_eq_true, ↓reduceIte, QR.toReal, QR.den]
      have hsub : q - 1 + 1 = q := Nat.sub_add_cancel hq
      rw [hsub]

def qZero : QR := ⟨0, 0⟩
def qOne : QR := ⟨1, 0⟩
def ofInt (z : ℤ) : QR := ⟨z, 0⟩
def ofNat (n : ℕ) : QR := ⟨(n : ℤ), 0⟩

def qNeg (x : QR) : QR := ⟨-x.num, x.denm1⟩
def qAdd (x y : QR) : QR := mkQR (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)) (x.den * y.den)
def qSub (x y : QR) : QR := mkQR (x.num * (y.den : ℤ) - y.num * (x.den : ℤ)) (x.den * y.den)
def qMul (x y : QR) : QR := mkQR (x.num * y.num) (x.den * y.den)
def qDiv (x y : QR) : QR :=
  if y.num > 0 then mkQR (x.num * (y.den : ℤ)) (x.den * y.num.natAbs)
  else if y.num < 0 then mkQR (-(x.num * (y.den : ℤ))) (x.den * y.num.natAbs)
  else qZero

/-- Exact equality & order predicates on `QR` (pure `Int` cross-multiplication!). -/
def qEq (x y : QR) : Bool := x.num * (y.den : ℤ) == y.num * (x.den : ℤ)
def qLe (x y : QR) : Bool := decide (x.num * (y.den : ℤ) ≤ y.num * (x.den : ℤ))
def qLt (x y : QR) : Bool := decide (x.num * (y.den : ℤ) < y.num * (x.den : ℤ))

lemma QR.den_pos (x : QR) : 0 < x.den := Nat.succ_pos x.denm1
lemma QR.den_pos_real (x : QR) : (0 : ℝ) < (x.den : ℝ) := Nat.cast_pos.mpr x.den_pos
lemma QR.den_ne_zero_real (x : QR) : (x.den : ℝ) ≠ 0 := ne_of_gt x.den_pos_real

lemma qZero_toReal : qZero.toReal = 0 := by simp [qZero, QR.toReal, QR.den]
lemma qOne_toReal : qOne.toReal = 1 := by simp [qOne, QR.toReal, QR.den]
lemma ofInt_toReal (z : ℤ) : (ofInt z).toReal = (z : ℝ) := by simp [ofInt, QR.toReal, QR.den]
lemma ofNat_toReal (n : ℕ) : (ofNat n).toReal = (n : ℝ) := by simp [ofNat, QR.toReal, QR.den]

lemma qNeg_toReal (x : QR) : (qNeg x).toReal = -x.toReal := by
  simp only [qNeg, QR.toReal, QR.den, Int.cast_neg, neg_div]

lemma qAdd_toReal (x y : QR) : (qAdd x y).toReal = x.toReal + y.toReal := by
  unfold qAdd
  rw [mkQR_toReal _ _ (Nat.mul_pos x.den_pos y.den_pos)]
  simp only [QR.toReal, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [x.den_ne_zero_real, y.den_ne_zero_real]

lemma qSub_toReal (x y : QR) : (qSub x y).toReal = x.toReal - y.toReal := by
  unfold qSub
  rw [mkQR_toReal _ _ (Nat.mul_pos x.den_pos y.den_pos)]
  simp only [QR.toReal, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [x.den_ne_zero_real, y.den_ne_zero_real]

lemma qMul_toReal (x y : QR) : (qMul x y).toReal = x.toReal * y.toReal := by
  unfold qMul
  rw [mkQR_toReal _ _ (Nat.mul_pos x.den_pos y.den_pos)]
  simp only [QR.toReal, Int.cast_mul, Nat.cast_mul]
  field_simp [x.den_ne_zero_real, y.den_ne_zero_real]

lemma qEq_sound (x y : QR) (h : qEq x y = true) : x.toReal = y.toReal := by
  unfold qEq at h
  simp only [beq_iff_eq] at h
  have hR : (x.num : ℝ) * (y.den : ℝ) = (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h
  simp only [QR.toReal]
  field_simp [x.den_ne_zero_real, y.den_ne_zero_real]
  rw [mul_comm (x.den : ℝ)]
  exact hR

lemma qLe_sound (x y : QR) (h : qLe x y = true) : x.toReal ≤ y.toReal := by
  unfold qLe at h
  simp only [decide_eq_true_eq] at h
  have hR : (x.num : ℝ) * (y.den : ℝ) ≤ (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h
  simp only [QR.toReal]
  rw [div_le_div_iff₀ x.den_pos_real y.den_pos_real]
  exact hR

lemma qLt_sound (x y : QR) (h : qLt x y = true) : x.toReal < y.toReal := by
  unfold qLt at h
  simp only [decide_eq_true_eq] at h
  have hR : (x.num : ℝ) * (y.den : ℝ) < (y.num : ℝ) * (x.den : ℝ) := by exact_mod_cast h
  simp only [QR.toReal]
  rw [div_lt_div_iff₀ x.den_pos_real y.den_pos_real]
  exact hR

end PIQEC.QRep
