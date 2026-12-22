import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Permutation-Invariant Qubit Codes (`PIQEC`)

Exact formal definition of a permutation-invariant (PI) qubit code of length `n` and distance `d`
in the symmetric subspace `H_{n/2} = Sym^n(ℂ²) ≅ ℂ^{n+1}` (Dicke basis `{0, 1, ..., n}`).

A rank-2 PI qubit code is specified by two orthonormal codewords `v0, v1 : Fin (n + 1) → ℂ`
satisfying the Knill–Laflamme conditions for all spherical tensor operators `T^{(L)}_M`
with `0 ≤ L < d` and `-L ≤ M ≤ L`:
  `⟪v0, T^{(L)}_M v0⟫ = ⟪v1, T^{(L)}_M v1⟫` and `⟪v0, T^{(L)}_M v1⟫ = 0` and `⟪v1, T^{(L)}_M v0⟫ = 0`.

Here `T^{(L)}_M` is constructed directly as the iterated commutator `ad(J_-)^{L-M}((J_+)^L)`
of the standard SU(2) spin-`n/2` raising and lowering operators `J_+`, `J_-` on `ℂ^{n+1}`,
whose span for `0 ≤ L < d` equals the exact space of all weight-`≤ (d - 1)` qubit Pauli errors
restricted to `Sym^n(ℂ²)`.
-/

namespace PIQEC

open scoped BigOperators

/-- Standard Hermitian inner product `⟪u, v⟫ = ∑_k conj(u k) * v k` on `ℂ^{n+1}`. -/
noncomputable def innerC {n : ℕ} (u v : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k : Fin (n + 1), starRingEnd ℂ (u k) * v k

/-- Matrix-vector action on `ℂ^{n+1}`. -/
noncomputable def mulVecC {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => ∑ j : Fin (n + 1), A i j * v j

/-- Spin-`n/2` raising operator `J_+` in the orthonormal Dicke basis `{0, ..., n}`:
    `(J_+)_{k+1, k} = √((k+1) * (n - k))`. -/
noncomputable def JpOrth (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j =>
    if i.val = j.val + 1 then
      ((Real.sqrt (((j.val + 1) * (n - j.val) : ℕ) : ℝ) : ℝ) : ℂ)
    else 0

/-- Spin-`n/2` lowering operator `J_-` in the orthonormal Dicke basis `{0, ..., n}`:
    `(J_-)_{k, k+1} = √((k+1) * (n - k))`. -/
noncomputable def JmOrth (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j =>
    if j.val = i.val + 1 then
      ((Real.sqrt (((i.val + 1) * (n - i.val) : ℕ) : ℝ) : ℝ) : ℂ)
    else 0

/-- Commutator `[A, B] = A * B - B * A`. -/
noncomputable def commM {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  A * B - B * A

/-- Iterated commutator `ad(B)^r(A)`. -/
noncomputable def iterComm {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ
  | 0, A => A
  | r + 1, A => iterComm B r (commM B A)

/-- Unnormalized spherical tensor operator `T^{(L)}_{L - s} = ad(J_-)^s((J_+)^L)`
    for spin `L` and lowering step `s ∈ {0, ..., 2L}`. -/
noncomputable def sphTensorOrth (n L s : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  iterComm (JmOrth n) s ((JpOrth n) ^ L)

/-- Definition of a rank-2 permutation-invariant qubit code `((n, 2, d))` in `Sym^n(ℂ²)`. -/
def IsPICode (n d : ℕ) (v0 v1 : Fin (n + 1) → ℂ) : Prop :=
  innerC v0 v0 = 1 ∧
  innerC v1 v1 = 1 ∧
  innerC v0 v1 = 0 ∧
  ∀ L : ℕ, L < d → ∀ s : ℕ, s ≤ 2 * L →
    let T := sphTensorOrth n L s
    innerC v0 (mulVecC T v0) = innerC v1 (mulVecC T v1) ∧
    innerC v0 (mulVecC T v1) = 0 ∧
    innerC v1 (mulVecC T v0) = 0

/-- Exact integer raising operator in the unnormalized Schwinger-boson basis `u^k v^{n-k}`:
    `(J_+^{int})_{k+1, k} = n - k`. -/
def JpInt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if i.val = j.val + 1 then ((n - j.val : ℕ) : ℚ) else 0

/-- Exact integer lowering operator in the unnormalized Schwinger-boson basis `u^k v^{n-k}`:
    `(J_-^{int})_{k, k+1} = k + 1`. -/
def JmInt (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun i j => if j.val = i.val + 1 then ((i.val + 1 : ℕ) : ℚ) else 0

/-- Unnormalized exact rational spherical tensor `T^{int,(L)}_{L-s} = ad(J_-^{int})^s((J_+^{int})^L)`. -/
def iterCommQ {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ
  | 0, A => A
  | r + 1, A => iterCommQ B r (B * A - A * B)

def sphTensorInt (n L s : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  iterCommQ (JmInt n) s ((JpInt n) ^ L)

/-- Schwinger-boson metric weight `g_k = k! * (n - k)! > 0`. -/
def metricWeight (n k : ℕ) : ℕ :=
  Nat.factorial k * Nat.factorial (n - k)

lemma metricWeight_pos (n k : ℕ) : 0 < metricWeight n k :=
  Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))

/-- Diagonal scaling matrix `D_{kk} = √(k! (n-k)!)` intertwining `T^{orth}` and `T^{int}`. -/
noncomputable def diagD (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun k : Fin (n + 1) => ((Real.sqrt (metricWeight n k.val : ℝ) : ℝ) : ℂ))

noncomputable def diagDInv (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.diagonal (fun k : Fin (n + 1) => (((Real.sqrt (metricWeight n k.val : ℝ))⁻¹ : ℝ) : ℂ))

lemma diagDInv_mul_diagD (n : ℕ) : diagDInv n * diagD n = 1 := by
  ext i j
  simp only [diagDInv, diagD, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    have hpos : (0 : ℝ) < Real.sqrt (metricWeight n i.val : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (metricWeight_pos n i.val))
    norm_cast
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  · simp [h]

lemma diagD_mul_diagDInv (n : ℕ) : diagD n * diagDInv n = 1 := by
  ext i j
  simp only [diagD, diagDInv, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp only [Matrix.diagonal_apply_eq, ↓reduceIte]
    have hpos : (0 : ℝ) < Real.sqrt (metricWeight n i.val : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (metricWeight_pos n i.val))
    norm_cast
    exact mul_inv_cancel₀ (ne_of_gt hpos)
  · simp [h]

/-- Cast a rational matrix to `ℂ`. -/
noncomputable def matQtoC {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => (M i j : ℂ)

lemma matQtoC_mul {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    matQtoC (A * B) = matQtoC A * matQtoC B := by
  ext i j
  simp only [matQtoC, Matrix.mul_apply]
  change Rat.castHom ℂ (∑ x, A i x * B x j) = ∑ x, (A i x : ℂ) * (B x j : ℂ)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact map_mul (Rat.castHom ℂ) (A i x) (B x j)

lemma matQtoC_sub {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) :
    matQtoC (A - B) = matQtoC A - matQtoC B := by
  ext i j
  simp [matQtoC]

lemma matQtoC_one {n : ℕ} : matQtoC (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [matQtoC, Matrix.one_apply, h]

/-- Key intertwining lemma: `JpOrth * D = D * JpInt` (zero square roots on the RHS!). -/
lemma JpOrth_mul_diagD (n : ℕ) :
    JpOrth n * diagD n = diagD n * matQtoC (JpInt n) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, JpOrth, JpInt, diagD, matQtoC]
  split_ifs with h
  · have hj_lt : j.val < n := by omega
    have h1 : metricWeight n i.val = (j.val + 1) * Nat.factorial j.val * Nat.factorial (n - (j.val + 1)) := by
      rw [metricWeight, h, Nat.factorial_succ]
    have h2 : metricWeight n j.val = Nat.factorial j.val * ((n - j.val) * Nat.factorial (n - (j.val + 1))) := by
      rw [metricWeight]
      have hsub : n - j.val = (n - (j.val + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    have hreal :
        Real.sqrt (((j.val + 1) * (n - j.val) : ℕ) : ℝ) * Real.sqrt (metricWeight n j.val : ℝ) =
        Real.sqrt (metricWeight n i.val : ℝ) * ((n - j.val : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hrhs : Real.sqrt (metricWeight n i.val : ℝ) * ((n - j.val : ℕ) : ℝ) =
          Real.sqrt ((metricWeight n i.val : ℝ) * (((n - j.val : ℕ) : ℝ) ^ 2)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [hrhs]
      congr 1
      rw [h1, h2]
      push_cast
      ring
    norm_cast
  · simp

/-- Key intertwining lemma: `JmOrth * D = D * JmInt`. -/
lemma JmOrth_mul_diagD (n : ℕ) :
    JmOrth n * diagD n = diagD n * matQtoC (JmInt n) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, JmOrth, JmInt, diagD, matQtoC]
  split_ifs with h
  · have hi_lt : i.val < n := by omega
    have h1 : metricWeight n j.val = (i.val + 1) * Nat.factorial i.val * Nat.factorial (n - (i.val + 1)) := by
      rw [metricWeight, h, Nat.factorial_succ]
    have h2 : metricWeight n i.val = Nat.factorial i.val * ((n - i.val) * Nat.factorial (n - (i.val + 1))) := by
      rw [metricWeight]
      have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ, ← hsub]
    have hreal :
        Real.sqrt (((i.val + 1) * (n - i.val) : ℕ) : ℝ) * Real.sqrt (metricWeight n j.val : ℝ) =
        Real.sqrt (metricWeight n i.val : ℝ) * ((i.val + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hrhs : Real.sqrt (metricWeight n i.val : ℝ) * ((i.val + 1 : ℕ) : ℝ) =
          Real.sqrt ((metricWeight n i.val : ℝ) * (((i.val + 1 : ℕ) : ℝ) ^ 2)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
      rw [hrhs]
      congr 1
      rw [h1, h2]
      push_cast
      ring
    norm_cast
  · simp

lemma JpOrth_pow_mul_diagD (n L : ℕ) :
    (JpOrth n) ^ L * diagD n = diagD n * matQtoC ((JpInt n) ^ L) := by
  induction L with
  | zero => simp [matQtoC_one]
  | succ L ih =>
    rw [pow_succ, pow_succ, matQtoC_mul, Matrix.mul_assoc, JpOrth_mul_diagD,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

lemma iterComm_mul_diagD (n s : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (Aq : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hA : A * diagD n = diagD n * matQtoC Aq) :
    iterComm (JmOrth n) s A * diagD n = diagD n * matQtoC (iterCommQ (JmInt n) s Aq) := by
  induction s generalizing A Aq with
  | zero => exact hA
  | succ s ih =>
    apply ih
    simp only [commM, Matrix.sub_mul, Matrix.mul_sub, matQtoC_sub, matQtoC_mul]
    have h1 : JmOrth n * A * diagD n = diagD n * (matQtoC (JmInt n) * matQtoC Aq) := by
      calc JmOrth n * A * diagD n
          = JmOrth n * (A * diagD n) := by rw [Matrix.mul_assoc]
        _ = JmOrth n * (diagD n * matQtoC Aq) := by rw [hA]
        _ = (JmOrth n * diagD n) * matQtoC Aq := by rw [Matrix.mul_assoc]
        _ = (diagD n * matQtoC (JmInt n)) * matQtoC Aq := by rw [JmOrth_mul_diagD]
        _ = diagD n * (matQtoC (JmInt n) * matQtoC Aq) := by rw [Matrix.mul_assoc]
    have h2 : A * JmOrth n * diagD n = diagD n * (matQtoC Aq * matQtoC (JmInt n)) := by
      calc A * JmOrth n * diagD n
          = A * (JmOrth n * diagD n) := by rw [Matrix.mul_assoc]
        _ = A * (diagD n * matQtoC (JmInt n)) := by rw [JmOrth_mul_diagD]
        _ = (A * diagD n) * matQtoC (JmInt n) := by rw [Matrix.mul_assoc]
        _ = (diagD n * matQtoC Aq) * matQtoC (JmInt n) := by rw [hA]
        _ = diagD n * (matQtoC Aq * matQtoC (JmInt n)) := by rw [Matrix.mul_assoc]
    rw [h1, h2]

/-- Master intertwining theorem: every orthonormal spherical tensor `T^{orth}` intertwines with
    the exact rational matrix `T^{int}` via `diagD`! -/
theorem sphTensorOrth_mul_diagD (n L s : ℕ) :
    sphTensorOrth n L s * diagD n = diagD n * matQtoC (sphTensorInt n L s) :=
  iterComm_mul_diagD n s ((JpOrth n) ^ L) ((JpInt n) ^ L) (JpOrth_pow_mul_diagD n L)

/-- Inner product reduction: for `v_a = diagD * u_a`, `⟪diagD u, T^{orth} (diagD w)⟫ = ∑_i g_i conj(u_i) (T^{int} w)_i`! -/
theorem innerC_diagD_sphTensor (n L s : ℕ) (u w : Fin (n + 1) → ℂ) :
    innerC (mulVecC (diagD n) u) (mulVecC (sphTensorOrth n L s) (mulVecC (diagD n) w)) =
    ∑ i : Fin (n + 1), (metricWeight n i.val : ℂ) * starRingEnd ℂ (u i) *
      (∑ j : Fin (n + 1), (sphTensorInt n L s i j : ℂ) * w j) := by
  have hmul : ∀ (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ),
      mulVecC A (mulVecC B v) = mulVecC (A * B) v := by
    intro A B v
    funext i
    simp only [mulVecC, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hmul, sphTensorOrth_mul_diagD]
  simp only [innerC, mulVecC, diagD, Matrix.diagonal_mul, Matrix.diagonal_apply, matQtoC]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (∑ j : Fin (n + 1), (if i = j then ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) else 0) * u j) =
      ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * u i := by
    simp
  rw [h1, map_mul, Complex.conj_ofReal]
  have h2 : (∑ j : Fin (n + 1), ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * (sphTensorInt n L s i j : ℂ) * w j) =
      ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * (∑ j : Fin (n + 1), (sphTensorInt n L s i j : ℂ) * w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2]
  have hsq : ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) =
      (metricWeight n i.val : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  calc
    ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * starRingEnd ℂ (u i) *
        (((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * ∑ j, (sphTensorInt n L s i j : ℂ) * w j)
      = (((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ) * ((Real.sqrt (metricWeight n i.val : ℝ) : ℝ) : ℂ)) *
        starRingEnd ℂ (u i) * ∑ j, (sphTensorInt n L s i j : ℂ) * w j := by ring
    _ = (metricWeight n i.val : ℂ) * starRingEnd ℂ (u i) * ∑ j, (sphTensorInt n L s i j : ℂ) * w j := by rw [hsq]

end PIQEC
