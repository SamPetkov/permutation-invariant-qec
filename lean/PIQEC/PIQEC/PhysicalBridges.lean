import PIQEC.Basic
import PIQEC.LocalErrors28
import PIQEC.SDP3Core
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Physical Code-Projector & Knill–Laflamme Operator Bridges (`PhysicalBridges`)

Connects the state-level definition `IsPICode n d v0 v1` to the rank-2 code projector
`Π = |v0⟩⟨v0| + |v1⟩⟨v1|` on `Sym^n(ℂ²) ≅ ℂ^{n+1}` used throughout the 2-copy LP and
3-copy / 4-copy SU(2) SDP hierarchies:
  1. `codeProj_hermitian`: `Π† = Π`.
  2. `codeProj_idempotent`: `Π * Π = Π`.
  3. `codeProj_trace`: `Tr(Π) = 2`.
  4. `codeProj_frob_sq`: `‖Π‖_F² = Tr(Π† Π) = 2` (yielding `‖Π^{⊗3}‖_F² = 2³ = 8` and `Tr(Π^{⊗4}) = 2⁴ = 16`).
  5. `codeProj_kl_quadratic`: for ANY `IsPICode n d v0 v1` and ANY spherical tensors `T, T'` with
     `L, L' < d`, the exact quadratic Knill–Laflamme / Shor–Laflamme identity holds:
       `2 * Tr(Π * T * Π * T') = Tr(Π * T) * Tr(Π * T')`.
  6. `codeProj_28_6_exact`: instantiates all projector identities for the octahedral `((28, 2, 6))` code.
-/

namespace PIQEC.PhysicalBridges

open scoped BigOperators
open PIQEC PIQEC.Existence28 PIQEC.LocalErrors28

/-- Rank-2 code projector `Π = |v0⟩⟨v0| + |v1⟩⟨v1|` on `ℂ^{n+1}`. -/
noncomputable def codeProj {n : ℕ} (v0 v1 : Fin (n + 1) → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun i j => v0 i * starRingEnd ℂ (v0 j) + v1 i * starRingEnd ℂ (v1 j)

/-- Matrix trace `Tr(M) = ∑_i M i i`. -/
noncomputable def matTrace {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  ∑ i : Fin (n + 1), M i i

/-- Squared Frobenius norm `∑_{i,j} conj(M i j) * M i j`. -/
noncomputable def frobSq {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : ℂ :=
  ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), starRingEnd ℂ (M i j) * M i j

/-- Conjugate symmetry of `innerC`. -/
lemma innerC_conj_symm {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    innerC v u = starRingEnd ℂ (innerC u v) := by
  unfold innerC
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Hermiticity of `codeProj`: `conj(Π j i) = Π i j`. -/
theorem codeProj_hermitian {n : ℕ} (v0 v1 : Fin (n + 1) → ℂ) (i j : Fin (n + 1)) :
    starRingEnd ℂ (codeProj v0 v1 j i) = codeProj v0 v1 i j := by
  unfold codeProj
  rw [map_add, map_mul, map_mul, Complex.conj_conj, Complex.conj_conj]
  ring

/-- Idempotence of `codeProj` for any orthonormal pair `(v0, v1)`: `Π * Π = Π`. -/
theorem codeProj_idempotent {n : ℕ} {v0 v1 : Fin (n + 1) → ℂ}
    (h00 : innerC v0 v0 = 1) (h11 : innerC v1 v1 = 1) (h01 : innerC v0 v1 = 0) :
    codeProj v0 v1 * codeProj v0 v1 = codeProj v0 v1 := by
  have h10 : innerC v1 v0 = 0 := by rw [innerC_conj_symm, h01, map_zero]
  ext i j
  simp only [Matrix.mul_apply, codeProj]
  have hterm : ∀ k : Fin (n + 1),
      (v0 i * starRingEnd ℂ (v0 k) + v1 i * starRingEnd ℂ (v1 k)) *
      (v0 k * starRingEnd ℂ (v0 j) + v1 k * starRingEnd ℂ (v1 j)) =
      (v0 i * starRingEnd ℂ (v0 j)) * (starRingEnd ℂ (v0 k) * v0 k) +
      (v0 i * starRingEnd ℂ (v1 j)) * (starRingEnd ℂ (v0 k) * v1 k) +
      (v1 i * starRingEnd ℂ (v0 j)) * (starRingEnd ℂ (v1 k) * v0 k) +
      (v1 i * starRingEnd ℂ (v1 j)) * (starRingEnd ℂ (v1 k) * v1 k) := fun k => by ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  change (v0 i * starRingEnd ℂ (v0 j)) * innerC v0 v0 +
         (v0 i * starRingEnd ℂ (v1 j)) * innerC v0 v1 +
         (v1 i * starRingEnd ℂ (v0 j)) * innerC v1 v0 +
         (v1 i * starRingEnd ℂ (v1 j)) * innerC v1 v1 = _
  rw [h00, h01, h10, h11]
  ring

/-- Exact trace of a rank-2 code projector: `Tr(Π) = 2`. -/
theorem codeProj_trace {n : ℕ} {v0 v1 : Fin (n + 1) → ℂ}
    (h00 : innerC v0 v0 = 1) (h11 : innerC v1 v1 = 1) :
    matTrace (codeProj v0 v1) = 2 := by
  unfold matTrace codeProj
  rw [Finset.sum_add_distrib]
  have h0 : (∑ i : Fin (n + 1), v0 i * starRingEnd ℂ (v0 i)) = innerC v0 v0 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h1 : (∑ i : Fin (n + 1), v1 i * starRingEnd ℂ (v1 i)) = innerC v1 v1 :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h0, h1, h00, h11]
  norm_num

/-- Exact squared Frobenius norm of a rank-2 code projector: `‖Π‖_F² = 2`.
    Together with multiplicativity of tensor-product trace/Frobenius norm, this gives
    `‖Π^{⊗3}‖_F² = 2³ = 8` (`R = √8`) and `Tr(Π^{⊗4}) = 2⁴ = 16` (`T4 = 16`). -/
theorem codeProj_frob_sq {n : ℕ} {v0 v1 : Fin (n + 1) → ℂ}
    (h00 : innerC v0 v0 = 1) (h11 : innerC v1 v1 = 1) (h01 : innerC v0 v1 = 0) :
    frobSq (codeProj v0 v1) = 2 := by
  have hidem := codeProj_idempotent h00 h11 h01
  unfold frobSq
  have hrew : (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      starRingEnd ℂ (codeProj v0 v1 i j) * codeProj v0 v1 i j) =
      matTrace (codeProj v0 v1 * codeProj v0 v1) := by
    unfold matTrace
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [codeProj_hermitian]
  rw [hrew, hidem]
  exact codeProj_trace h00 h11

/-- Trace of `Π * A` expressed directly in terms of codeword expectations `⟨v0|A|v0⟩ + ⟨v1|A|v1⟩`. -/
theorem trace_codeProj_mul {n : ℕ} (v0 v1 : Fin (n + 1) → ℂ)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matTrace (codeProj v0 v1 * A) = innerC v0 (mulVecC A v0) + innerC v1 (mulVecC A v1) := by
  unfold matTrace codeProj innerC mulVecC
  simp only [Matrix.mul_apply]
  have hterm : ∀ i j : Fin (n + 1),
      (v0 i * starRingEnd ℂ (v0 j) + v1 i * starRingEnd ℂ (v1 j)) * A j i =
      starRingEnd ℂ (v0 j) * (A j i * v0 i) + starRingEnd ℂ (v1 j) * (A j i * v1 i) :=
    fun i j => by ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => starRingEnd ℂ (v0 j) * (A j i * v0 i)),
      Finset.sum_comm (f := fun i j => starRingEnd ℂ (v1 j) * (A j i * v1 i))]
  congr 1 <;>
    refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- Trace of `Π * A * Π * B` expanded in the codeword basis `{v0, v1}`. -/
theorem trace_codeProj_mul_codeProj_mul {n : ℕ} (v0 v1 : Fin (n + 1) → ℂ)
    (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    matTrace (codeProj v0 v1 * A * codeProj v0 v1 * B) =
    innerC v0 (mulVecC A v0) * innerC v0 (mulVecC B v0) +
    innerC v0 (mulVecC A v1) * innerC v1 (mulVecC B v0) +
    innerC v1 (mulVecC A v0) * innerC v0 (mulVecC B v1) +
    innerC v1 (mulVecC A v1) * innerC v1 (mulVecC B v1) := by
  -- Define the 4 scalar matrix elements `a_pq = ⟨v_p | A | v_q⟩`, `b_pq = ⟨v_p | B | v_q⟩`.
  have hPA : ∀ i k : Fin (n + 1),
      (codeProj v0 v1 * A) i k =
      v0 i * (∑ j : Fin (n + 1), starRingEnd ℂ (v0 j) * A j k) +
      v1 i * (∑ j : Fin (n + 1), starRingEnd ℂ (v1 j) * A j k) := by
    intro i k
    simp only [Matrix.mul_apply, codeProj]
    have h1 : ∀ j : Fin (n + 1),
        (v0 i * starRingEnd ℂ (v0 j) + v1 i * starRingEnd ℂ (v1 j)) * A j k =
        v0 i * (starRingEnd ℂ (v0 j) * A j k) + v1 i * (starRingEnd ℂ (v1 j) * A j k) :=
      fun j => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hPB : ∀ m i : Fin (n + 1),
      (codeProj v0 v1 * B) m i =
      v0 m * (∑ l : Fin (n + 1), starRingEnd ℂ (v0 l) * B l i) +
      v1 m * (∑ l : Fin (n + 1), starRingEnd ℂ (v1 l) * B l i) := by
    intro m i
    simp only [Matrix.mul_apply, codeProj]
    have h1 : ∀ l : Fin (n + 1),
        (v0 m * starRingEnd ℂ (v0 l) + v1 m * starRingEnd ℂ (v1 l)) * B l i =
        v0 m * (starRingEnd ℂ (v0 l) * B l i) + v1 m * (starRingEnd ℂ (v1 l) * B l i) :=
      fun l => by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hAB : ∀ (u w : Fin (n + 1) → ℂ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      (∑ k : Fin (n + 1), (∑ j : Fin (n + 1), starRingEnd ℂ (u j) * M j k) * w k) =
      innerC u (mulVecC M w) := by
    intro u w M
    unfold innerC mulVecC
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hassoc : codeProj v0 v1 * A * codeProj v0 v1 * B =
      (codeProj v0 v1 * A) * (codeProj v0 v1 * B) :=
    Matrix.mul_assoc (codeProj v0 v1 * A) (codeProj v0 v1) B
  rw [hassoc]
  unfold matTrace
  change ∑ i : Fin (n + 1), ∑ k : Fin (n + 1), (codeProj v0 v1 * A) i k * (codeProj v0 v1 * B) k i = _
  have hexp : ∀ i k : Fin (n + 1),
      (codeProj v0 v1 * A) i k * (codeProj v0 v1 * B) k i =
      ((∑ j, starRingEnd ℂ (v0 j) * A j k) * v0 k) * ((∑ l, starRingEnd ℂ (v0 l) * B l i) * v0 i) +
      ((∑ j, starRingEnd ℂ (v0 j) * A j k) * v1 k) * ((∑ l, starRingEnd ℂ (v1 l) * B l i) * v0 i) +
      ((∑ j, starRingEnd ℂ (v1 j) * A j k) * v0 k) * ((∑ l, starRingEnd ℂ (v0 l) * B l i) * v1 i) +
      ((∑ j, starRingEnd ℂ (v1 j) * A j k) * v1 k) * ((∑ l, starRingEnd ℂ (v1 l) * B l i) * v1 i) := by
    intro i k
    rw [hPA i k, hPB k i]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hprod : ∀ (f g : Fin (n + 1) → ℂ),
      (∑ i : Fin (n + 1), ∑ k : Fin (n + 1), f k * g i) =
      (∑ k : Fin (n + 1), f k) * (∑ i : Fin (n + 1), g i) := by
    intro f g
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hprod, hAB]

/-- EXACT QUADRATIC KNILL–LAFLAMME / SHOR–LAFLAMME IDENTITY FOR PI CODES:
    For ANY rank-2 PI code `(v0, v1)` satisfying `IsPICode n d v0 v1` and ANY two spherical tensors
    `T = sphTensorOrth n L s`, `T' = sphTensorOrth n L' s'` with `L, L' < d`:
      `2 * Tr(Π * T * Π * T') = Tr(Π * T) * Tr(Π * T')`.
    This is the exact operator-level identity underlying the `KL2` equality constraint (`K * B_L = A_L`)
    in `LPFeasible` and the 3-copy / 4-copy SU(2) SDP hierarchies! -/
theorem codeProj_kl_quadratic {n d : ℕ} {v0 v1 : Fin (n + 1) → ℂ}
    (hcode : IsPICode n d v0 v1)
    (L s L' s' : ℕ) (hL : L < d) (hs : s ≤ 2 * L) (hL' : L' < d) (hs' : s' ≤ 2 * L') :
    let P := codeProj v0 v1
    let T := sphTensorOrth n L s
    let T' := sphTensorOrth n L' s'
    (2 : ℂ) * matTrace (P * T * P * T') = matTrace (P * T) * matTrace (P * T') := by
  rcases hcode with ⟨_, _, _, hkl⟩
  rcases hkl L hL s hs with ⟨hd1, ho01_1, ho10_1⟩
  rcases hkl L' hL' s' hs' with ⟨hd2, ho01_2, ho10_2⟩
  dsimp only
  rw [trace_codeProj_mul_codeProj_mul, trace_codeProj_mul, trace_codeProj_mul,
      hd1, hd2, ho01_1, ho10_1, ho01_2, ho10_2]
  ring

/-- Concrete instantiation of the projector & quadratic KL bridge for the octahedral `((28, 2, 6))` code. -/
theorem codeProj_28_6_exact :
    let P := codeProj v0_code v1_code
    P * P = P ∧
    matTrace P = 2 ∧
    frobSq P = 2 ∧
    (∀ L s L' s' : ℕ, L < 6 → s ≤ 2 * L → L' < 6 → s' ≤ 2 * L' →
      (2 : ℂ) * matTrace (P * sphTensorOrth 28 L s * P * sphTensorOrth 28 L' s') =
        matTrace (P * sphTensorOrth 28 L s) * matTrace (P * sphTensorOrth 28 L' s')) := by
  have hcode := isPICode_28_6
  rcases hcode with ⟨h00, h11, h01, _⟩
  exact ⟨codeProj_idempotent h00 h11 h01,
         codeProj_trace h00 h11,
         codeProj_frob_sq h00 h11 h01,
         fun L s L' s' hL hs hL' hs' => codeProj_kl_quadratic isPICode_28_6 L s L' s' hL hs hL' hs'⟩

end PIQEC.PhysicalBridges
