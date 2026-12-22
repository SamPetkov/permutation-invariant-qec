import PIQEC.Existence28
import Mathlib.Tactic.FinCases

/-!
# Direct Physical Local Matrix-Unit KL Verification & Exact Distance `d = 6` (`LocalErrors28`)

Closes the physical local-error bridge for the octahedral `((28, 2, 6))` PI qubit code `(v0_code, v1_code)`:
  1. Defines the computational-basis Dicke amplitude `dickeAmp n v k = v k / √(C(n, k))` and
     the exact `t`-site local matrix-unit compression
       `G_{vw}^{(t)}(r, s) = ∑_{k=0}^{n-t} C(n - t, k) conj(a_v(k + r)) a_w(k + s)`
     representing `⟨v | (|x⟩⟨y| ⊗ I_{n-t}) | w⟩` for arbitrary `t`-qubit computational strings
     `x, y ∈ {0, 1}^t` with Hamming weights `|x| = r`, `|y| = s` on any `t`-qubit subset.
     Since matrix units span the entire algebra of weight-`≤ t` local operators on `(ℂ²)^{⊗n}`,
     this bypasses any informal multipole-equivalence assumption.
  2. Proves `local_matrix_units_kl_28_6`: ALL `t ≤ 5`, `r ≤ t`, `s ≤ t` local matrix-unit
     Knill–Laflamme conditions hold identically for `(v0_code, v1_code)`.
  3. Proves `weight6_z6_fails_28_6`: the weight-6 Pauli operator `Z^{⊗6}` strictly separates
     `v0_code` and `v1_code` (`weight6ZExp v0_code ≠ weight6ZExp v1_code`), certifying that the
     exact quantum error-correcting distance of `(v0_code, v1_code)` is `d = 6` inside the Lean 4 kernel.
-/

namespace PIQEC.LocalErrors28

open scoped BigOperators
open PIQEC PIQEC.Existence28

/-- Normalized computational-basis bitstring amplitude for weight `k` in `Sym^n(ℂ²)`:
    each weight-`k` bitstring `|x⟩` has amplitude `v k / √(C(n, k))`. -/
noncomputable def dickeAmp (n : ℕ) (v : Fin (n + 1) → ℂ) (k : Fin (n + 1)) : ℂ :=
  v k / ((Real.sqrt (Nat.choose n k.val : ℝ) : ℝ) : ℂ)

/-- Exact `t`-site local matrix-unit compression `⟨v | (|x⟩⟨y| ⊗ I_{n-t}) | w⟩`
    for permutation-invariant states `v, w ∈ Sym^n(ℂ²)` and `|x| = r`, `|y| = s`. -/
noncomputable def localMatrixUnitComp (n t r s : ℕ) (ht : t ≤ n) (hr : r ≤ t) (hs : s ≤ t)
    (v w : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k : Fin (n - t + 1),
    (Nat.choose (n - t) k.val : ℂ) *
    starRingEnd ℂ (dickeAmp n v ⟨k.val + r, by omega⟩) *
    dickeAmp n w ⟨k.val + s, by omega⟩

/-- Exact physical expectation value `⟨v | Z^{⊗6} ⊗ I_{22} | v⟩` on `Sym^{28}(ℂ²)`. -/
noncomputable def weight6ZExp (v : Fin 29 → ℂ) : ℂ :=
  ∑ r : Fin 7,
    ((-1 : ℂ) ^ r.val) * (Nat.choose 6 r.val : ℂ) *
    localMatrixUnitComp 28 6 r.val r.val (by omega) (by omega) (by omega) v v

private lemma choose_mul_metricWeight (n k : ℕ) (hk : k ≤ n) :
    Nat.choose n k * metricWeight n k = Nat.factorial n := by
  unfold metricWeight
  rw [← mul_assoc]
  exact Nat.choose_mul_factorial_mul_factorial hk

/-- Square-root cancellation for Schwinger-boson amplitudes:
    `dickeAmp n (diagD n * u) k = (metricWeight n k / √(n!)) * u k`. -/
lemma dickeAmp_diagD (n : ℕ) (u : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    dickeAmp n (mulVecC (diagD n) u) k =
    (((metricWeight n k.val : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) * u k := by
  unfold dickeAmp mulVecC diagD
  have hdiag : (∑ j : Fin (n + 1),
      Matrix.diagonal (fun m : Fin (n + 1) => ((Real.sqrt (metricWeight n m.val : ℝ) : ℝ) : ℂ)) k j * u j) =
      ((Real.sqrt (metricWeight n k.val : ℝ) : ℝ) : ℂ) * u k := by
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hch_pos : (0 : ℝ) < (Nat.choose n k.val : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hmw_pos : (0 : ℝ) < (metricWeight n k.val : ℝ) :=
    Nat.cast_pos.mpr (metricWeight_pos n k.val)
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hrel : (Nat.choose n k.val : ℝ) * (metricWeight n k.val : ℝ) = (Nat.factorial n : ℝ) := by
    exact_mod_cast choose_mul_metricWeight n k.val hk
  have hsqrt_rel : Real.sqrt (metricWeight n k.val : ℝ) / Real.sqrt (Nat.choose n k.val : ℝ) =
      (metricWeight n k.val : ℝ) / Real.sqrt (Nat.factorial n : ℝ) := by
    have hs1 : Real.sqrt (Nat.choose n k.val : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hch_pos)
    have hs2 : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfac_pos)
    rw [div_eq_div_iff hs1 hs2]
    rw [← Real.sqrt_mul (le_of_lt hmw_pos)]
    have hmul : (metricWeight n k.val : ℝ) * (Nat.factorial n : ℝ) =
        (metricWeight n k.val : ℝ) ^ 2 * (Nat.choose n k.val : ℝ) := by
      rw [← hrel]; ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hmw_pos)]
  rw [mul_div_right_comm]
  congr 1
  exact_mod_cast hsqrt_rel

/-- Exact reduction of `localMatrixUnitComp` on `diagD n * u` and `diagD n * w` to an integer-weighted sum! -/
theorem localMatrixUnitComp_diagD (n t r s : ℕ) (ht : t ≤ n) (hr : r ≤ t) (hs : s ≤ t)
    (u w : Fin (n + 1) → ℂ) :
    localMatrixUnitComp n t r s ht hr hs (mulVecC (diagD n) u) (mulVecC (diagD n) w) =
    (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) *
    ∑ k : Fin (n - t + 1),
      ((Nat.choose (n - t) k.val * metricWeight n (k.val + r) * metricWeight n (k.val + s) : ℕ) : ℂ) *
      starRingEnd ℂ (u ⟨k.val + r, by omega⟩) * w ⟨k.val + s, by omega⟩ := by
  unfold localMatrixUnitComp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dickeAmp_diagD, dickeAmp_diagD, map_mul, Complex.conj_ofReal]
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsq : Real.sqrt (Nat.factorial n : ℝ) * Real.sqrt (Nat.factorial n : ℝ) = (Nat.factorial n : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hfac_pos)
  have hne : Real.sqrt (Nat.factorial n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfac_pos)
  have hreal :
      (Nat.choose (n - t) k.val : ℝ) *
      ((metricWeight n (k.val + r) : ℝ) / Real.sqrt (Nat.factorial n : ℝ)) *
      ((metricWeight n (k.val + s) : ℝ) / Real.sqrt (Nat.factorial n : ℝ)) =
      (Nat.factorial n : ℝ)⁻¹ *
      ((Nat.choose (n - t) k.val * metricWeight n (k.val + r) * metricWeight n (k.val + s) : ℕ) : ℝ) := by
    push_cast
    field_simp [hne, ne_of_gt hfac_pos]
    rw [Real.sq_sqrt (le_of_lt hfac_pos)]
    ring
  have hC :
      ((Nat.choose (n - t) k.val : ℂ) *
       (((metricWeight n (k.val + r) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
       (((metricWeight n (k.val + s) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)) =
      (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) *
      ((Nat.choose (n - t) k.val * metricWeight n (k.val + r) * metricWeight n (k.val + s) : ℕ) : ℂ) := by
    exact_mod_cast hreal
  calc
    (Nat.choose (n - t) k.val : ℂ) *
        ((((metricWeight n (k.val + r) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          starRingEnd ℂ (u ⟨k.val + r, by omega⟩)) *
        ((((metricWeight n (k.val + s) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          w ⟨k.val + s, by omega⟩)
      = ((Nat.choose (n - t) k.val : ℂ) *
          (((metricWeight n (k.val + r) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ) *
          (((metricWeight n (k.val + s) : ℝ) / Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)) *
        starRingEnd ℂ (u ⟨k.val + r, by omega⟩) * w ⟨k.val + s, by omega⟩ := by ring
    _ = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) *
        ((Nat.choose (n - t) k.val * metricWeight n (k.val + r) * metricWeight n (k.val + s) : ℕ) : ℂ) *
        starRingEnd ℂ (u ⟨k.val + r, by omega⟩) * w ⟨k.val + s, by omega⟩ := by rw [hC]
    _ = (((Nat.factorial n : ℝ)⁻¹ : ℝ) : ℂ) *
        (((Nat.choose (n - t) k.val * metricWeight n (k.val + r) * metricWeight n (k.val + s) : ℕ) : ℂ) *
          starRingEnd ℂ (u ⟨k.val + r, by omega⟩) * w ⟨k.val + s, by omega⟩) := by ring

/-- Structural recursion sum over `List Z4`. -/
def z4SumList : List Z4 → Z4
  | [] => z4Zero
  | x :: xs => z4Add x (z4SumList xs)

lemma evalR_z4SumList (w : ℝ) : ∀ l : List Z4, evalR w (z4SumList l) = (l.map (evalR w)).sum
  | [] => by simp [z4SumList, evalR_zero]
  | x :: xs => by simp [z4SumList, evalR_add, evalR_z4SumList w xs]

def localMUTermRe (t r s : ℕ) (ht : t ≤ 28) (hr : r ≤ t) (hs : s ≤ t)
    (uRe uIm wRe wIm : Fin 29 → Z4) (k : Fin (28 - t + 1)) : Z4 :=
  let idxU : Fin 29 := ⟨k.val + r, by omega⟩
  let idxW : Fin 29 := ⟨k.val + s, by omega⟩
  let ur := uRe idxU; let ui := uIm idxU
  let wr := wRe idxW; let wi := wIm idxW
  if (z4IsZero ur && z4IsZero ui) || (z4IsZero wr && z4IsZero wi) then z4Zero
  else
    let coeff : ℤ := ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℤ)
    z4Scale coeff (z4Add (z4MulScaled ur wr) (z4MulScaled ui wi))

def localMUTermIm (t r s : ℕ) (ht : t ≤ 28) (hr : r ≤ t) (hs : s ≤ t)
    (uRe uIm wRe wIm : Fin 29 → Z4) (k : Fin (28 - t + 1)) : Z4 :=
  let idxU : Fin 29 := ⟨k.val + r, by omega⟩
  let idxW : Fin 29 := ⟨k.val + s, by omega⟩
  let ur := uRe idxU; let ui := uIm idxU
  let wr := wRe idxW; let wi := wIm idxW
  if (z4IsZero ur && z4IsZero ui) || (z4IsZero wr && z4IsZero wi) then z4Zero
  else
    let coeff : ℤ := ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℤ)
    z4Scale coeff (z4Sub (z4MulScaled ur wi) (z4MulScaled ui wr))

def localMUSum (t r s : ℕ) (ht : t ≤ 28) (hr : r ≤ t) (hs : s ≤ t)
    (uRe uIm wRe wIm : Fin 29 → Z4) : Z4 × Z4 :=
  (z4SumList ((List.finRange (28 - t + 1)).map (localMUTermRe t r s ht hr hs uRe uIm wRe wIm)),
   z4SumList ((List.finRange (28 - t + 1)).map (localMUTermIm t r s ht hr hs uRe uIm wRe wIm)))

private lemma list_finRange_map_sum {m : ℕ} (f : Fin m → ℝ) :
    ((List.finRange m).map f).sum = ∑ k : Fin m, f k := by
  have h1 : (List.finRange m).toFinset = Finset.univ := by ext i; simp
  rw [← h1, List.sum_toFinset f (List.nodup_finRange m)]

private lemma csum_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

private lemma csum_im {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma evalC_localMUSum (t r s : ℕ) (ht : t ≤ 28) (hr : r ≤ t) (hs : s ≤ t)
    (uRe uIm wRe wIm : Fin 29 → Z4) :
    evalC w2_real (localMUSum t r s ht hr hs uRe uIm wRe wIm) =
    ((((A_q : ℝ) ^ 2 : ℝ) : ℂ)) *
    ∑ k : Fin (28 - t + 1),
      ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
      starRingEnd ℂ (evalC w2_real (uRe ⟨k.val + r, by omega⟩, uIm ⟨k.val + r, by omega⟩)) *
      evalC w2_real (wRe ⟨k.val + s, by omega⟩, wIm ⟨k.val + s, by omega⟩) := by
  apply Complex.ext
  · change evalR w2_real (localMUSum t r s ht hr hs uRe uIm wRe wIm).1 = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        csum_re, Finset.mul_sum]
    unfold localMUSum
    dsimp only
    rw [evalR_z4SumList, List.map_map, list_finRange_map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, localMUTermRe]
    by_cases hz : ((z4IsZero (uRe ⟨k.val + r, by omega⟩) && z4IsZero (uIm ⟨k.val + r, by omega⟩)) ||
                   (z4IsZero (wRe ⟨k.val + s, by omega⟩) && z4IsZero (wIm ⟨k.val + s, by omega⟩))) = true
    · rw [if_pos hz, evalR_zero]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hre := evalR_of_z4IsZero w2_real _ h1
        have him := evalR_of_z4IsZero w2_real _ h2
        have hu0 : evalC w2_real (uRe ⟨k.val + r, by omega⟩, uIm ⟨k.val + r, by omega⟩) = 0 := by
          apply Complex.ext <;> simp [evalC, hre, him]
        simp [hu0]
      · have hre := evalR_of_z4IsZero w2_real _ h1
        have him := evalR_of_z4IsZero w2_real _ h2
        have hw0 : evalC w2_real (wRe ⟨k.val + s, by omega⟩, wIm ⟨k.val + s, by omega⟩) = 0 := by
          apply Complex.ext <;> simp [evalC, hre, him]
        simp [hw0]
    · rw [if_neg hz, evalR_scale, evalR_add, evalR_mulScaled, evalR_mulScaled]
      simp only [Int.cast_natCast, evalC, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
      ring
  · change evalR w2_real (localMUSum t r s ht hr hs uRe uIm wRe wIm).2 = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        csum_im, Finset.mul_sum]
    unfold localMUSum
    dsimp only
    rw [evalR_z4SumList, List.map_map, list_finRange_map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, localMUTermIm]
    by_cases hz : ((z4IsZero (uRe ⟨k.val + r, by omega⟩) && z4IsZero (uIm ⟨k.val + r, by omega⟩)) ||
                   (z4IsZero (wRe ⟨k.val + s, by omega⟩) && z4IsZero (wIm ⟨k.val + s, by omega⟩))) = true
    · rw [if_pos hz, evalR_zero]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hre := evalR_of_z4IsZero w2_real _ h1
        have him := evalR_of_z4IsZero w2_real _ h2
        have hu0 : evalC w2_real (uRe ⟨k.val + r, by omega⟩, uIm ⟨k.val + r, by omega⟩) = 0 := by
          apply Complex.ext <;> simp [evalC, hre, him]
        simp [hu0]
      · have hre := evalR_of_z4IsZero w2_real _ h1
        have him := evalR_of_z4IsZero w2_real _ h2
        have hw0 : evalC w2_real (wRe ⟨k.val + s, by omega⟩, wIm ⟨k.val + s, by omega⟩) = 0 := by
          apply Complex.ext <;> simp [evalC, hre, him]
        simp [hw0]
    · rw [if_neg hz, evalR_scale, evalR_sub, evalR_mulScaled, evalR_mulScaled]
      simp only [Int.cast_natCast, evalC, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im]
      ring

/-- Kernel-decidable check of ALL 273 local matrix-unit KL identities for `0 ≤ t ≤ 5`, `0 ≤ r, s ≤ t`. -/
def checkAllLocalMU : Bool :=
  (List.finRange 6).all fun t =>
    (List.finRange (t.val + 1)).all fun r =>
      (List.finRange (t.val + 1)).all fun s =>
        let ht : t.val ≤ 28 := by omega
        let hr : r.val ≤ t.val := by omega
        let hs : s.val ≤ t.val := by omega
        let g00 := localMUSum t.val r.val s.val ht hr hs u0Re u0Im u0Re u0Im
        let g11 := localMUSum t.val r.val s.val ht hr hs u1Re u1Im u1Re u1Im
        let g01 := localMUSum t.val r.val s.val ht hr hs u0Re u0Im u1Re u1Im
        let g10 := localMUSum t.val r.val s.val ht hr hs u1Re u1Im u0Re u0Im
        z4Eq (z4Scale 3 g00.1) g11.1 && z4Eq (z4Scale 3 g00.2) g11.2 &&
        z4Eq g01.1 z4Zero && z4Eq g01.2 z4Zero &&
        z4Eq g10.1 z4Zero && z4Eq g10.2 z4Zero

set_option maxRecDepth 8192 in
lemma checkAllLocalMU_true : checkAllLocalMU = true := by decide +kernel

/-- Exact integer polynomial for `A_q^2 * 28! * 3 * N0_real * (weight6ZExp v0_code - weight6ZExp v1_code).re`. -/
def z6DiffPoly : Z4 :=
  z4SumList ((List.finRange 7).map fun r =>
    let coeff : ℤ := (if r.val % 2 == 0 then 1 else -1) * (Nat.choose 6 r.val : ℤ)
    let g00 := (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1
    let g11 := (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1
    z4Scale coeff (z4Sub (z4Scale 3 g00) g11))

/-- Pure-integer check proving `z6DiffPoly = c0 + c2 * w₂²` with `c2 < 0` and `c0 + c2 * 617897 < 0`! -/
def checkZ6Neg : Bool :=
  let p := z6DiffPoly
  (p.2.1 == 0) && (p.2.2.2 == 0) && decide (p.2.2.1 < 0) && decide (p.1 + p.2.2.1 * 617897 < 0)

set_option maxRecDepth 8192 in
lemma checkZ6Neg_true : checkZ6Neg = true := by decide +kernel

/-- Elementary lower bound `617897 < t_real = w₂²` proved directly from `disc_q > (617897*A_q - half_B)²`! -/
lemma t_real_gt_617897 : (617897 : ℝ) < t_real := by
  unfold t_real
  rw [lt_div_iff₀ A_q_pos]
  have h1 : (617897 : ℝ) * (A_q : ℝ) - (half_B : ℝ) < Real.sqrt (disc_q : ℝ) := by
    have hsq_lt : ((617897 : ℝ) * (A_q : ℝ) - (half_B : ℝ)) ^ 2 < (disc_q : ℝ) := by
      unfold A_q half_B disc_q; norm_num
    have hpos_lhs : (0 : ℝ) < (617897 : ℝ) * (A_q : ℝ) - (half_B : ℝ) := by
      unfold A_q half_B; norm_num
    have hsd : Real.sqrt (disc_q : ℝ) ^ 2 = (disc_q : ℝ) := Real.sq_sqrt (le_of_lt disc_q_pos)
    have hs_pos : (0 : ℝ) ≤ Real.sqrt (disc_q : ℝ) := Real.sqrt_nonneg _
    nlinarith
  linarith

private lemma localMatrixUnitComp_smul_left (n t r s : ℕ) (ht : t ≤ n) (hr : r ≤ t) (hs : s ≤ t)
    (c : ℝ) (v w : Fin (n + 1) → ℂ) :
    localMatrixUnitComp n t r s ht hr hs (fun k => (c : ℂ) * v k) w =
    (c : ℂ) * localMatrixUnitComp n t r s ht hr hs v w := by
  unfold localMatrixUnitComp dickeAmp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc, map_mul, Complex.conj_ofReal]
  ring

private lemma localMatrixUnitComp_smul_right (n t r s : ℕ) (ht : t ≤ n) (hr : r ≤ t) (hs : s ≤ t)
    (c : ℝ) (v w : Fin (n + 1) → ℂ) :
    localMatrixUnitComp n t r s ht hr hs v (fun k => (c : ℂ) * w k) =
    (c : ℂ) * localMatrixUnitComp n t r s ht hr hs v w := by
  unfold localMatrixUnitComp dickeAmp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_div_assoc]
  ring

private lemma A_q_sq_ne_zero_C' : ((((A_q : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
  have hA2 : (0 : ℝ) < (A_q : ℝ) ^ 2 := pow_pos A_q_pos 2
  exact_mod_cast ne_of_gt hA2

private lemma inv_sqrt_ratio_3' (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ : ℝ) * ((Real.sqrt x)⁻¹ : ℝ) =
    ((Real.sqrt (3 * x))⁻¹ : ℝ) * ((Real.sqrt (3 * x))⁻¹ : ℝ) * 3 := by
  have hsq1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  have hsq3 : Real.sqrt (3 * x) * Real.sqrt (3 * x) = 3 * x := Real.mul_self_sqrt (by linarith)
  have hne1 : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hne3 : Real.sqrt (3 * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  field_simp [hne1, hne3]
  nlinarith [hsq1, hsq3]

/-- MAIN LOCAL-ERROR THEOREM: `(v0_code, v1_code)` satisfies ALL physical local matrix-unit
    Knill–Laflamme equations for every weight `0 ≤ t ≤ 5` and all `0 ≤ r, s ≤ t`. -/
theorem local_matrix_units_kl_28_6 (t r s : ℕ) (ht : t ≤ 5) (hr : r ≤ t) (hs : s ≤ t) :
    localMatrixUnitComp 28 t r s (by omega) hr hs v0_code v0_code =
      localMatrixUnitComp 28 t r s (by omega) hr hs v1_code v1_code ∧
    localMatrixUnitComp 28 t r s (by omega) hr hs v0_code v1_code = 0 ∧
    localMatrixUnitComp 28 t r s (by omega) hr hs v1_code v0_code = 0 := by
  have hall := checkAllLocalMU_true
  unfold checkAllLocalMU at hall
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
  have hchk := hall ⟨t, by omega⟩ ⟨r, by show r < t + 1; omega⟩ ⟨s, by show s < t + 1; omega⟩
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨hd1, hd2⟩, ho01_1⟩, ho01_2⟩, ho10_1⟩, ho10_2⟩ := hchk
  have hd1R := evalR_eq_of_z4Eq w2_real _ _ hd1
  have hd2R := evalR_eq_of_z4Eq w2_real _ _ hd2
  rw [evalR_scale] at hd1R hd2R
  have ho01_1R := evalR_eq_of_z4Eq w2_real _ _ ho01_1
  have ho01_2R := evalR_eq_of_z4Eq w2_real _ _ ho01_2
  have ho10_1R := evalR_eq_of_z4Eq w2_real _ _ ho10_1
  have ho10_2R := evalR_eq_of_z4Eq w2_real _ _ ho10_2
  rw [evalR_zero] at ho01_1R ho01_2R ho10_1R ho10_2R
  have h00 := localMatrixUnitComp_diagD 28 t r s (by omega) hr hs
    (fun i => evalC w2_real (u0Re i, u0Im i)) (fun i => evalC w2_real (u0Re i, u0Im i))
  have h11 := localMatrixUnitComp_diagD 28 t r s (by omega) hr hs
    (fun i => evalC w2_real (u1Re i, u1Im i)) (fun i => evalC w2_real (u1Re i, u1Im i))
  have h01 := localMatrixUnitComp_diagD 28 t r s (by omega) hr hs
    (fun i => evalC w2_real (u0Re i, u0Im i)) (fun i => evalC w2_real (u1Re i, u1Im i))
  have h10 := localMatrixUnitComp_diagD 28 t r s (by omega) hr hs
    (fun i => evalC w2_real (u1Re i, u1Im i)) (fun i => evalC w2_real (u0Re i, u0Im i))
  have hq00 := evalC_localMUSum t r s (by omega) hr hs u0Re u0Im u0Re u0Im
  have hq11 := evalC_localMUSum t r s (by omega) hr hs u1Re u1Im u1Re u1Im
  have hq01 := evalC_localMUSum t r s (by omega) hr hs u0Re u0Im u1Re u1Im
  have hq10 := evalC_localMUSum t r s (by omega) hr hs u1Re u1Im u0Re u0Im
  refine ⟨?_, ?_, ?_⟩
  · have hscaleQ : evalC w2_real (localMUSum t r s (by omega) hr hs u1Re u1Im u1Re u1Im) =
        (3 : ℂ) * evalC w2_real (localMUSum t r s (by omega) hr hs u0Re u0Im u0Re u0Im) := by
      apply Complex.ext <;> simp [evalC, ← hd1R, ← hd2R]
    have hsum_ratio :
        (∑ k : Fin (28 - t + 1),
          ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
          starRingEnd ℂ (evalC w2_real (u1Re ⟨k.val + r, by omega⟩, u1Im ⟨k.val + r, by omega⟩)) *
          evalC w2_real (u1Re ⟨k.val + s, by omega⟩, u1Im ⟨k.val + s, by omega⟩)) =
        (3 : ℂ) * (∑ k : Fin (28 - t + 1),
          ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
          starRingEnd ℂ (evalC w2_real (u0Re ⟨k.val + r, by omega⟩, u0Im ⟨k.val + r, by omega⟩)) *
          evalC w2_real (u0Re ⟨k.val + s, by omega⟩, u0Im ⟨k.val + s, by omega⟩)) := by
      apply mul_left_cancel₀ A_q_sq_ne_zero_C'
      rw [← hq11, hscaleQ, hq00]; ring
    unfold v0_code v1_code
    rw [localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right,
        localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right, h00, h11, hsum_ratio]
    have hc : (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) * (3 : ℂ) := by
      exact_mod_cast inv_sqrt_ratio_3' N0_real N0_real_pos
    generalize (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) = c0 at hc ⊢
    generalize (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) = c1 at hc ⊢
    generalize (((Nat.factorial 28 : ℝ)⁻¹ : ℝ) : ℂ) = invF
    generalize (∑ k : Fin (28 - t + 1),
        ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
        starRingEnd ℂ (evalC w2_real (u0Re ⟨k.val + r, by omega⟩, u0Im ⟨k.val + r, by omega⟩)) *
        evalC w2_real (u0Re ⟨k.val + s, by omega⟩, u0Im ⟨k.val + s, by omega⟩)) = S0
    calc c0 * (c0 * (invF * S0)) = (c0 * c0) * (invF * S0) := by ring
      _ = (c1 * c1 * 3) * (invF * S0) := by rw [hc]
      _ = c1 * (c1 * (invF * (3 * S0))) := by ring
  · have hz : evalC w2_real (localMUSum t r s (by omega) hr hs u0Re u0Im u1Re u1Im) = 0 := by
      apply Complex.ext <;> simp [evalC, ho01_1R, ho01_2R]
    have hsum0 :
        (∑ k : Fin (28 - t + 1),
          ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
          starRingEnd ℂ (evalC w2_real (u0Re ⟨k.val + r, by omega⟩, u0Im ⟨k.val + r, by omega⟩)) *
          evalC w2_real (u1Re ⟨k.val + s, by omega⟩, u1Im ⟨k.val + s, by omega⟩)) = 0 := by
      apply mul_left_cancel₀ A_q_sq_ne_zero_C'
      rw [← hq01, hz, mul_zero]
    unfold v0_code v1_code
    rw [localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right, h01, hsum0]
    ring
  · have hz : evalC w2_real (localMUSum t r s (by omega) hr hs u1Re u1Im u0Re u0Im) = 0 := by
      apply Complex.ext <;> simp [evalC, ho10_1R, ho10_2R]
    have hsum0 :
        (∑ k : Fin (28 - t + 1),
          ((Nat.choose (28 - t) k.val * metricWeight 28 (k.val + r) * metricWeight 28 (k.val + s) : ℕ) : ℂ) *
          starRingEnd ℂ (evalC w2_real (u1Re ⟨k.val + r, by omega⟩, u1Im ⟨k.val + r, by omega⟩)) *
          evalC w2_real (u0Re ⟨k.val + s, by omega⟩, u0Im ⟨k.val + s, by omega⟩)) = 0 := by
      apply mul_left_cancel₀ A_q_sq_ne_zero_C'
      rw [← hq10, hz, mul_zero]
    unfold v0_code v1_code
    rw [localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right, h10, hsum0]
    ring

/-- EXACT DISTANCE-6 FAILURE THEOREM: `Z^{⊗6}` strictly distinguishes `v0_code` and `v1_code`! -/
theorem weight6_z6_fails_28_6 : weight6ZExp v0_code ≠ weight6ZExp v1_code := by
  -- Step 1: Prove `evalR w2_real z6DiffPoly < 0` directly from `checkZ6Neg_true` and `t_real_gt_617897`!
  have hneg : evalR w2_real z6DiffPoly < 0 := by
    have hc := checkZ6Neg_true
    unfold checkZ6Neg at hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hc1, hc3⟩, hc2_neg⟩, hbound⟩ := hc
    unfold evalR
    generalize z6DiffPoly = p at hc1 hc3 hc2_neg hbound ⊢
    have h1 : (p.2.1 : ℝ) = 0 := by exact_mod_cast hc1
    have h3 : (p.2.2.2 : ℝ) = 0 := by exact_mod_cast hc3
    have h2 : (p.2.2.1 : ℝ) < 0 := by exact_mod_cast hc2_neg
    have hb : (p.1 : ℝ) + (p.2.2.1 : ℝ) * 617897 < 0 := by exact_mod_cast hbound
    rw [h1, h3, w2_real_sq]
    have ht := t_real_gt_617897
    nlinarith
  -- Step 2: Connect `(weight6ZExp v0_code - weight6ZExp v1_code).re` to a strictly positive multiple of `evalR w2_real z6DiffPoly`!
  have hconn :
      (weight6ZExp v0_code - weight6ZExp v1_code).re =
      (3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2)⁻¹ * evalR w2_real z6DiffPoly := by
    have hA2_pos : (0 : ℝ) < (A_q : ℝ) ^ 2 := pow_pos A_q_pos 2
    have hA2_ne : (A_q : ℝ) ^ 2 ≠ 0 := ne_of_gt hA2_pos
    have hN_pos : (0 : ℝ) < N0_real := N0_real_pos
    have hfac_pos : (0 : ℝ) < (Nat.factorial 28 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 28)
    have hden_pos : (0 : ℝ) < 3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2 := by positivity
    have hterm : ∀ r : Fin 7,
        ((((-1 : ℂ) ^ r.val) * (Nat.choose 6 r.val : ℂ) *
          localMatrixUnitComp 28 6 r.val r.val (by omega) (by omega) (by omega) v0_code v0_code) -
         (((-1 : ℂ) ^ r.val) * (Nat.choose 6 r.val : ℂ) *
          localMatrixUnitComp 28 6 r.val r.val (by omega) (by omega) (by omega) v1_code v1_code)).re =
        (3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2)⁻¹ *
        evalR w2_real (z4Scale ((if r.val % 2 == 0 then (1 : ℤ) else -1) * (Nat.choose 6 r.val : ℤ))
          (z4Sub (z4Scale 3 (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1)
            (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1)) := by
      intro r
      have h00 := localMatrixUnitComp_diagD 28 6 r.val r.val (by omega) (by omega) (by omega)
        (fun i => evalC w2_real (u0Re i, u0Im i)) (fun i => evalC w2_real (u0Re i, u0Im i))
      have h11 := localMatrixUnitComp_diagD 28 6 r.val r.val (by omega) (by omega) (by omega)
        (fun i => evalC w2_real (u1Re i, u1Im i)) (fun i => evalC w2_real (u1Re i, u1Im i))
      have hq00 := evalC_localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im
      have hq11 := evalC_localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im
      have hre00 : (localMatrixUnitComp 28 6 r.val r.val (by omega) (by omega) (by omega) v0_code v0_code).re =
          (3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2)⁻¹ *
          ((3 : ℝ) * evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1) := by
        have hS0 : (∑ k : Fin (28 - 6 + 1),
            ((Nat.choose (28 - 6) k.val * metricWeight 28 (k.val + r.val) * metricWeight 28 (k.val + r.val) : ℕ) : ℂ) *
            starRingEnd ℂ (evalC w2_real (u0Re ⟨k.val + r.val, by omega⟩, u0Im ⟨k.val + r.val, by omega⟩)) *
            evalC w2_real (u0Re ⟨k.val + r.val, by omega⟩, u0Im ⟨k.val + r.val, by omega⟩)).re =
            evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1 / (A_q : ℝ) ^ 2 := by
          have hqre := congrArg Complex.re hq00
          change evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1 = _ at hqre
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hqre
          rw [hqre, mul_div_cancel_left₀ _ hA2_ne]
        unfold v0_code
        rw [localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right, h00]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hS0]
        have hsqN : (Real.sqrt N0_real)⁻¹ * (Real.sqrt N0_real)⁻¹ = N0_real⁻¹ := by
          have hs := Real.mul_self_sqrt (le_of_lt hN_pos)
          have hns : Real.sqrt N0_real ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN_pos)
          field_simp [hns, ne_of_gt hN_pos]; linarith
        have h1 : (Real.sqrt N0_real)⁻¹ * ((Real.sqrt N0_real)⁻¹ * ((Nat.factorial 28 : ℝ)⁻¹ *
            (evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1 / (A_q : ℝ) ^ 2))) =
            ((Real.sqrt N0_real)⁻¹ * (Real.sqrt N0_real)⁻¹) * ((Nat.factorial 28 : ℝ)⁻¹ *
            (evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u0Re u0Im u0Re u0Im).1 / (A_q : ℝ) ^ 2)) := by ring
        rw [h1, hsqN]
        field_simp [ne_of_gt hN_pos, ne_of_gt hfac_pos, hA2_ne]
      have hre11 : (localMatrixUnitComp 28 6 r.val r.val (by omega) (by omega) (by omega) v1_code v1_code).re =
          (3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2)⁻¹ *
          evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1 := by
        have hS1 : (∑ k : Fin (28 - 6 + 1),
            ((Nat.choose (28 - 6) k.val * metricWeight 28 (k.val + r.val) * metricWeight 28 (k.val + r.val) : ℕ) : ℂ) *
            starRingEnd ℂ (evalC w2_real (u1Re ⟨k.val + r.val, by omega⟩, u1Im ⟨k.val + r.val, by omega⟩)) *
            evalC w2_real (u1Re ⟨k.val + r.val, by omega⟩, u1Im ⟨k.val + r.val, by omega⟩)).re =
            evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1 / (A_q : ℝ) ^ 2 := by
          have hqre := congrArg Complex.re hq11
          change evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1 = _ at hqre
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hqre
          rw [hqre, mul_div_cancel_left₀ _ hA2_ne]
        unfold v1_code
        rw [localMatrixUnitComp_smul_left, localMatrixUnitComp_smul_right, h11]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hS1]
        have hsq3N : (Real.sqrt (3 * N0_real))⁻¹ * (Real.sqrt (3 * N0_real))⁻¹ = (3 * N0_real)⁻¹ := by
          have hs := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ 3 * N0_real)
          have hns : Real.sqrt (3 * N0_real) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
          field_simp [hns, ne_of_gt hN_pos]; linarith
        have h1 : (Real.sqrt (3 * N0_real))⁻¹ * ((Real.sqrt (3 * N0_real))⁻¹ * ((Nat.factorial 28 : ℝ)⁻¹ *
            (evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1 / (A_q : ℝ) ^ 2))) =
            ((Real.sqrt (3 * N0_real))⁻¹ * (Real.sqrt (3 * N0_real))⁻¹) * ((Nat.factorial 28 : ℝ)⁻¹ *
            (evalR w2_real (localMUSum 6 r.val r.val (by omega) (by omega) (by omega) u1Re u1Im u1Re u1Im).1 / (A_q : ℝ) ^ 2)) := by ring
        rw [h1, hsq3N]
        field_simp [ne_of_gt hN_pos, ne_of_gt hfac_pos, hA2_ne]
      have hsgn : ((-1 : ℂ) ^ r.val) = (((if r.val % 2 == 0 then (1 : ℤ) else -1 : ℤ) : ℝ) : ℂ) := by
        fin_cases r <;> norm_num
      rw [hsgn, evalR_scale, evalR_sub, evalR_scale]
      have hcastC :
          ((((if r.val % 2 == 0 then (1 : ℤ) else -1 : ℤ) : ℝ) : ℂ) * (Nat.choose 6 r.val : ℂ)) =
          (((((if r.val % 2 == 0 then (1 : ℤ) else -1 : ℤ) * (Nat.choose 6 r.val : ℤ)) : ℤ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcastC]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        hre00, hre11, Int.cast_ofNat]
      ring
    unfold weight6ZExp z6DiffPoly
    rw [← Finset.sum_sub_distrib, csum_re, evalR_z4SumList, List.map_map, list_finRange_map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simpa [Function.comp_apply] using hterm r
  intro heq
  have hre0 : (weight6ZExp v0_code - weight6ZExp v1_code).re = 0 := by rw [heq, sub_self]; simp
  rw [hconn] at hre0
  have hden_pos : (0 : ℝ) < 3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2 := by
    have hA2_pos : (0 : ℝ) < (A_q : ℝ) ^ 2 := pow_pos A_q_pos 2
    have hN_pos : (0 : ℝ) < N0_real := N0_real_pos
    have hfac_pos : (0 : ℝ) < (Nat.factorial 28 : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 28)
    positivity
  have hinv_pos : (0 : ℝ) < (3 * N0_real * (Nat.factorial 28 : ℝ) * (A_q : ℝ) ^ 2)⁻¹ :=
    inv_pos.mpr hden_pos
  nlinarith

/-- MASTER EXACT-DISTANCE-6 PHYSICAL EXISTENCE THEOREM:
    `(v0_code, v1_code)` in `Sym^{28}(ℂ²)` is an orthonormal rank-2 PI qubit code satisfying BOTH
    all spherical-tensor KL conditions (`0 ≤ L < 6`) AND all direct physical local matrix-unit
    KL conditions (`0 ≤ t ≤ 5`), and strictly failing `Z^{⊗6}` at weight 6 (exact distance `d = 6`)! -/
theorem exact_distance_6_code_28 :
    IsPICode 28 6 v0_code v1_code ∧
    (∀ (t r s : ℕ) (ht : t ≤ 5) (hr : r ≤ t) (hs : s ≤ t),
      localMatrixUnitComp 28 t r s (by omega) hr hs v0_code v0_code =
        localMatrixUnitComp 28 t r s (by omega) hr hs v1_code v1_code ∧
      localMatrixUnitComp 28 t r s (by omega) hr hs v0_code v1_code = 0 ∧
      localMatrixUnitComp 28 t r s (by omega) hr hs v1_code v0_code = 0) ∧
    weight6ZExp v0_code ≠ weight6ZExp v1_code :=
  ⟨isPICode_28_6, fun t r s ht hr hs => local_matrix_units_kl_28_6 t r s ht hr hs, weight6_z6_fails_28_6⟩

end PIQEC.LocalErrors28
