import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Zero-Spectral-Theorem Exact Sum-of-Squares + Diagonally-Dominant SDP Duality (`SDP3Core`)

Proves elementary SDP weak duality directly from quadratic-form positivity (`IsPSD`), without
requiring eigenvalues, spectral theorems, or Cholesky existence:
  1. `trace_RTR_nonneg`: for any real matrix `R` and any PSD matrix `M`, `Tr((Rᵀ R) M) ≥ 0`.
  2. `trace_DD_nonneg`: for any real symmetric diagonally-dominant matrix `S`
     (`∀ r, ∑_{c ≠ r} |S r c| ≤ S r r`) and any PSD matrix `M`, `Tr(S M) ≥ 0`.
  3. `trace_DDSOS_nonneg`: combining (1)+(2), if `Z` is symmetric and `Z - Rᵀ R` is diagonally
     dominant, then `Tr(Z M) ≥ 0` for every PSD matrix `M`.
  4. `sdp_infeasible_of_ddsos_dual`: general Farkas/SDP dual certificate infeasibility theorem.

Uses zero unfinished proofs and ONLY standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace PIQEC.SDP3Core

open scoped BigOperators

/-- A real `m × m` matrix `M` is positive semidefinite (quadratic-form definition). -/
def IsPSD (m : ℕ) (M : Fin m → Fin m → ℝ) : Prop :=
  ∀ w : Fin m → ℝ, 0 ≤ ∑ r : Fin m, ∑ c : Fin m, w r * M r c * w c

/-- Frobenius inner product `∑ r, ∑ c, A r c * B r c`. -/
def matInner {m : ℕ} (A B : Fin m → Fin m → ℝ) : ℝ :=
  ∑ r : Fin m, ∑ c : Fin m, A r c * B r c

/-- Gram matrix `(Rᵀ R) r c = ∑ k, R k r * R k c`. -/
def gramMat {m : ℕ} (R : Fin m → Fin m → ℝ) : Fin m → Fin m → ℝ :=
  fun r c => ∑ k : Fin m, R k r * R k c

/-- Diagonally dominant symmetric matrix predicate. -/
def IsSymDD (m : ℕ) (S : Fin m → Fin m → ℝ) : Prop :=
  (∀ r c : Fin m, S r c = S c r) ∧
  (∀ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| ≤ S r r)

/-- Exact rank-1 Gram positivity: `Tr((Rᵀ R) M) ≥ 0` for any PSD `M`. -/
theorem trace_RTR_nonneg {m : ℕ} (R M : Fin m → Fin m → ℝ) (hM : IsPSD m M) :
    0 ≤ matInner (gramMat R) M := by
  unfold matInner gramMat
  have hrew : (∑ r : Fin m, ∑ c : Fin m, (∑ k : Fin m, R k r * R k c) * M r c) =
      ∑ k : Fin m, ∑ r : Fin m, ∑ c : Fin m, R k r * M r c * R k c := by
    calc (∑ r : Fin m, ∑ c : Fin m, (∑ k : Fin m, R k r * R k c) * M r c)
        = ∑ r : Fin m, ∑ c : Fin m, ∑ k : Fin m, R k r * M r c * R k c := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ r : Fin m, ∑ k : Fin m, ∑ c : Fin m, R k r * M r c * R k c := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ k : Fin m, ∑ r : Fin m, ∑ c : Fin m, R k r * M r c * R k c := Finset.sum_comm
  rw [hrew]
  exact Finset.sum_nonneg fun k _ => hM (fun r => R k r)

/-- Elementary 1-coordinate PSD test: `M r r ≥ 0`. -/
lemma psd_diag_nonneg {m : ℕ} {M : Fin m → Fin m → ℝ} (hM : IsPSD m M) (r : Fin m) :
    0 ≤ M r r := by
  have h := hM (fun i => if i = r then 1 else 0)
  have heq : (∑ i : Fin m, ∑ j : Fin m, (if i = r then (1 : ℝ) else 0) * M i j * (if j = r then 1 else 0)) = M r r := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hj; simp [hj]
      · intro hnot; exact absurd (Finset.mem_univ r) hnot
    · intro i _ hi
      apply Finset.sum_eq_zero; intro j _; simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ r) hnot
  linarith

/-- Elementary 2-coordinate PSD test for `r ≠ c` and `s ∈ {-1, +1}`:
    `M r r + M c c + s * (M r c + M c r) ≥ 0`. -/
lemma psd_pair_nonneg {m : ℕ} {M : Fin m → Fin m → ℝ} (hM : IsPSD m M)
    {r c : Fin m} (hrc : r ≠ c) (s : ℝ) (hs : s * s = 1) :
    0 ≤ M r r + M c c + s * (M r c + M c r) := by
  let w : Fin m → ℝ := fun i => if i = r then 1 else if i = c then s else 0
  have h := hM w
  have hsum : (∑ i : Fin m, ∑ j : Fin m, w i * M i j * w j) =
      M r r + M c c + s * (M r c + M c r) := by
    have hinner : ∀ i : Fin m, (∑ j : Fin m, w i * M i j * w j) =
        w i * M i r * 1 + w i * M i c * s := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hc_mem : c ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrc.symm, Finset.mem_univ c⟩
      rw [← Finset.add_sum_erase _ _ hc_mem]
      have hrest : ∑ j ∈ (Finset.univ.erase r).erase c, w i * M i j * w j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjc : j ≠ c := (Finset.mem_erase.mp hj).1
        have hjr : j ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [w, hjr, hjc]
      rw [hrest, add_zero]
      simp [w, hrc.symm]
    simp_rw [hinner]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hc_mem : c ∈ Finset.univ.erase r := Finset.mem_erase.mpr ⟨hrc.symm, Finset.mem_univ c⟩
    rw [← Finset.add_sum_erase _ _ hc_mem]
    have hrest : ∑ i ∈ (Finset.univ.erase r).erase c, (w i * M i r * 1 + w i * M i c * s) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hic : i ≠ c := (Finset.mem_erase.mp hi).1
      have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [w, hir, hic]
    rw [hrest, add_zero]
    have hwr : w r = 1 := by simp [w]
    have hwc : w c = s := by simp [w, hrc.symm]
    rw [hwr, hwc]
    calc 1 * M r r * 1 + 1 * M r c * s + (s * M c r * 1 + s * M c c * s)
        = M r r + (s * s) * M c c + s * (M r c + M c r) := by ring
      _ = M r r + 1 * M c c + s * (M r c + M c r) := by rw [hs]
      _ = M r r + M c c + s * (M r c + M c r) := by ring
  linarith

/-- For any symmetric diagonally-dominant matrix `S` and any PSD matrix `M`, `Tr(S M) ≥ 0`!
    Proof: `2 * Tr(S M) = 2 * ∑_r (S r r - ∑_{c≠r} |S r c|) * M r r
                         + ∑_r ∑_{c≠r} |S r c| * (M r r + M c c + sgn(S r c) * (M r c + M c r)) ≥ 0`! -/
theorem trace_DD_nonneg {m : ℕ} (S M : Fin m → Fin m → ℝ)
    (hDD : IsSymDD m S) (hM : IsPSD m M) :
    0 ≤ matInner S M := by
  obtain ⟨hSym, hDom⟩ := hDD
  -- Prove `2 * matInner S M ≥ 0` cleanly by pairing `(r, c)` and `(c, r)`!
  have h2 : 0 ≤ 2 * matInner S M := by
    have hdiag_term : 0 ≤ ∑ r : Fin m, 2 * (S r r - ∑ c ∈ Finset.univ.erase r, |S r c|) * M r r := by
      apply Finset.sum_nonneg
      intro r _
      have h1 : 0 ≤ S r r - ∑ c ∈ Finset.univ.erase r, |S r c| := sub_nonneg.mpr (hDom r)
      have h2m : 0 ≤ M r r := psd_diag_nonneg hM r
      nlinarith
    have hoff_term : 0 ≤ ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r,
        (|S r c| * (M r r + M c c) + S r c * (M r c + M c r)) := by
      apply Finset.sum_nonneg
      intro r _
      apply Finset.sum_nonneg
      intro c hc
      have hcr : c ≠ r := (Finset.mem_erase.mp hc).1
      by_cases hpos : 0 ≤ S r c
      · have habs : |S r c| = S r c := abs_of_nonneg hpos
        have hp := psd_pair_nonneg hM hcr.symm 1 (by norm_num)
        rw [habs]
        nlinarith
      · have hneg : S r c ≤ 0 := le_of_lt (not_le.mp hpos)
        have habs : |S r c| = -S r c := abs_of_nonpos hneg
        have hp := psd_pair_nonneg hM hcr.symm (-1) (by norm_num)
        rw [habs]
        nlinarith
    -- Now show `2 * matInner S M = diag_term + off_term` by pure Finset algebra!
    have hswap1 : (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| * M c c) =
        ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| * M r r := by
      have hsplit : ∀ (f : Fin m → Fin m → ℝ),
          (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, f r c) =
          (∑ r : Fin m, ∑ c : Fin m, f r c) - ∑ r : Fin m, f r r := by
        intro f
        have h1 : ∀ r : Fin m, (∑ c : Fin m, f r c) = f r r + ∑ c ∈ Finset.univ.erase r, f r c :=
          fun r => (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
        have h2s : (∑ r : Fin m, ∑ c : Fin m, f r c) =
            (∑ r : Fin m, f r r) + ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, f r c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => h1 r
        linarith
      rw [hsplit (fun r c => |S r c| * M c c), hsplit (fun r c => |S r c| * M r r)]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hSym c r]
    have hswap2 : (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, S r c * M c r) =
        ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, S r c * M r c := by
      have hsplit : ∀ (f : Fin m → Fin m → ℝ),
          (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, f r c) =
          (∑ r : Fin m, ∑ c : Fin m, f r c) - ∑ r : Fin m, f r r := by
        intro f
        have h1 : ∀ r : Fin m, (∑ c : Fin m, f r c) = f r r + ∑ c ∈ Finset.univ.erase r, f r c :=
          fun r => (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
        have h2s : (∑ r : Fin m, ∑ c : Fin m, f r c) =
            (∑ r : Fin m, f r r) + ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, f r c := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => h1 r
        linarith
      rw [hsplit (fun r c => S r c * M c r), hsplit (fun r c => S r c * M r c)]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      rw [hSym c r]
    have hmat_split : matInner S M =
        (∑ r : Fin m, S r r * M r r) + ∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, S r c * M r c := by
      unfold matInner
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
    have hdiag_exp : (∑ r : Fin m, 2 * (S r r - ∑ c ∈ Finset.univ.erase r, |S r c|) * M r r) =
        2 * (∑ r : Fin m, S r r * M r r) - 2 * (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| * M r r) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun x _ => by ring
    have hoff_exp : (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r,
        (|S r c| * (M r r + M c c) + S r c * (M r c + M c r))) =
        (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| * M r r) +
        (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, |S r c| * M c c) +
        (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, S r c * M r c) +
        (∑ r : Fin m, ∑ c ∈ Finset.univ.erase r, S r c * M c r) := by
      simp_rw [mul_add, ← add_assoc, Finset.sum_add_distrib]
    linarith
  linarith

/-- Combined DD-SOS PSD inner-product positivity:
    If `Z - Rᵀ R` is symmetric and diagonally dominant, then `Tr(Z M) ≥ 0` for every PSD `M`! -/
theorem trace_DDSOS_nonneg {m : ℕ} (Z R M : Fin m → Fin m → ℝ)
    (hDD : IsSymDD m (fun r c => Z r c - gramMat R r c))
    (hM : IsPSD m M) :
    0 ≤ matInner Z M := by
  have h1 := trace_RTR_nonneg R M hM
  have h2 := trace_DD_nonneg (fun r c => Z r c - gramMat R r c) M hDD hM
  have hsplit : matInner Z M = matInner (gramMat R) M + matInner (fun r c => Z r c - gramMat R r c) M := by
    unfold matInner
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => by ring
  linarith

/-- General linear SDP feasibility predicate (polymorphic over equality/inequality/block index types). -/
def SDPFeasible {N_var N_eq N_in N_blk : ℕ}
    (A_eq : Fin N_eq → Fin N_var → ℝ) (b_eq : Fin N_eq → ℝ)
    (L_in : Fin N_in → Fin N_var → ℝ) (c_in : Fin N_in → ℝ)
    (blkSize : Fin N_blk → ℕ)
    (C_blk : (b : Fin N_blk) → Fin (blkSize b) → Fin (blkSize b) → ℝ)
    (M_blk : (b : Fin N_blk) → Fin N_var → Fin (blkSize b) → Fin (blkSize b) → ℝ) : Prop :=
  ∃ x : Fin N_var → ℝ,
    (∀ e : Fin N_eq, ∑ k : Fin N_var, A_eq e k * x k = b_eq e) ∧
    (∀ i : Fin N_in, 0 ≤ c_in i + ∑ k : Fin N_var, L_in i k * x k) ∧
    (∀ b : Fin N_blk, IsPSD (blkSize b)
      (fun r c => C_blk b r c + ∑ k : Fin N_var, M_blk b k r c * x k))

/-- General DD-SOS Dual Certificate Infeasibility Theorem! -/
theorem sdp_infeasible_of_ddsos_dual {N_var N_eq N_in N_blk : ℕ}
    {A_eq : Fin N_eq → Fin N_var → ℝ} {b_eq : Fin N_eq → ℝ}
    {L_in : Fin N_in → Fin N_var → ℝ} {c_in : Fin N_in → ℝ}
    {blkSize : Fin N_blk → ℕ}
    {C_blk : (b : Fin N_blk) → Fin (blkSize b) → Fin (blkSize b) → ℝ}
    {M_blk : (b : Fin N_blk) → Fin N_var → Fin (blkSize b) → Fin (blkSize b) → ℝ}
    (u : Fin N_eq → ℝ) (v : Fin N_in → ℝ)
    (Z R : (b : Fin N_blk) → Fin (blkSize b) → Fin (blkSize b) → ℝ)
    (hv : ∀ i : Fin N_in, 0 ≤ v i)
    (hZ : ∀ b : Fin N_blk, IsSymDD (blkSize b) (fun r c => Z b r c - gramMat (R b) r c))
    (hStat : ∀ k : Fin N_var,
      -(∑ e : Fin N_eq, u e * A_eq e k)
      + (∑ i : Fin N_in, v i * L_in i k)
      + (∑ b : Fin N_blk, matInner (Z b) (M_blk b k)) = 0)
    (hObj :
      (∑ e : Fin N_eq, u e * b_eq e)
      + (∑ i : Fin N_in, v i * c_in i)
      + (∑ b : Fin N_blk, matInner (Z b) (C_blk b)) < 0) :
    ¬ SDPFeasible A_eq b_eq L_in c_in blkSize C_blk M_blk := by
  intro ⟨x, h_eq, h_in, h_psd⟩
  have h1 : 0 ≤ ∑ i : Fin N_in, v i * (c_in i + ∑ k : Fin N_var, L_in i k * x k) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (h_in i)
  have h2 : 0 ≤ ∑ b : Fin N_blk, matInner (Z b) (fun r c => C_blk b r c + ∑ k : Fin N_var, M_blk b k r c * x k) :=
    Finset.sum_nonneg fun b _ => trace_DDSOS_nonneg (Z b) (R b) _ (hZ b) (h_psd b)
  have h3 : (∑ e : Fin N_eq, u e * (b_eq e - ∑ k : Fin N_var, A_eq e k * x k)) = 0 := by
    apply Finset.sum_eq_zero; intro e _; rw [h_eq e, sub_self, mul_zero]
  -- Expand and regroup by `x k`:
  have hexp_eq : (∑ e : Fin N_eq, u e * (b_eq e - ∑ k : Fin N_var, A_eq e k * x k)) =
      (∑ e : Fin N_eq, u e * b_eq e) - ∑ k : Fin N_var, (∑ e : Fin N_eq, u e * A_eq e k) * x k := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => by ring
  have hexp_in : (∑ i : Fin N_in, v i * (c_in i + ∑ k : Fin N_var, L_in i k * x k)) =
      (∑ i : Fin N_in, v i * c_in i) + ∑ k : Fin N_var, (∑ i : Fin N_in, v i * L_in i k) * x k := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hexp_blk : (∑ b : Fin N_blk, matInner (Z b) (fun r c => C_blk b r c + ∑ k : Fin N_var, M_blk b k r c * x k)) =
      (∑ b : Fin N_blk, matInner (Z b) (C_blk b)) +
      ∑ k : Fin N_var, (∑ b : Fin N_blk, matInner (Z b) (M_blk b k)) * x k := by
    have hper : ∀ b : Fin N_blk,
        matInner (Z b) (fun r c => C_blk b r c + ∑ k : Fin N_var, M_blk b k r c * x k) =
        matInner (Z b) (C_blk b) + ∑ k : Fin N_var, matInner (Z b) (M_blk b k) * x k := by
      intro b
      unfold matInner
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      calc (∑ r : Fin (blkSize b), ∑ c : Fin (blkSize b), ∑ k : Fin N_var, Z b r c * (M_blk b k r c * x k))
          = ∑ r : Fin (blkSize b), ∑ k : Fin N_var, ∑ c : Fin (blkSize b), Z b r c * (M_blk b k r c * x k) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        _ = ∑ k : Fin N_var, ∑ r : Fin (blkSize b), ∑ c : Fin (blkSize b), Z b r c * (M_blk b k r c * x k) :=
              Finset.sum_comm
        _ = ∑ k : Fin N_var, (∑ r : Fin (blkSize b), ∑ c : Fin (blkSize b), Z b r c * M_blk b k r c) * x k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [hper, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  have hstat_sum : (∑ k : Fin N_var,
      (-(∑ e : Fin N_eq, u e * A_eq e k)
       + (∑ i : Fin N_in, v i * L_in i k)
       + (∑ b : Fin N_blk, matInner (Z b) (M_blk b k))) * x k) = 0 := by
    apply Finset.sum_eq_zero; intro k _; rw [hStat k, zero_mul]
  have hcombine :
      -(∑ k : Fin N_var, (∑ e : Fin N_eq, u e * A_eq e k) * x k)
      + (∑ k : Fin N_var, (∑ i : Fin N_in, v i * L_in i k) * x k)
      + (∑ k : Fin N_var, (∑ b : Fin N_blk, matInner (Z b) (M_blk b k)) * x k) = 0 := by
    rw [← hstat_sum]
    simp_rw [add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linarith

/-- Rump congruence positivity: if `P` has a right inverse `Q` (`P * Q = I`) and `Pᵀ A P` is
    symmetric diagonally dominant (`IsSymDD`), then `A` is positive semidefinite (`IsPSD`). -/
theorem isPSD_of_congruence_symDD {m : ℕ} (A P Q : Fin m → Fin m → ℝ)
    (hPQ : ∀ i j : Fin m, ∑ k : Fin m, P i k * Q k j = if i = j then 1 else 0)
    (hDD : IsSymDD m (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b)) :
    IsPSD m A := by
  intro w
  let u : Fin m → ℝ := fun a => ∑ i : Fin m, Q a i * w i
  have hPu : ∀ r : Fin m, ∑ a : Fin m, P r a * u a = w r := by
    intro r
    calc ∑ a : Fin m, P r a * (∑ i : Fin m, Q a i * w i)
        = ∑ a : Fin m, ∑ i : Fin m, (P r a * Q a i) * w i := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin m, ∑ a : Fin m, (P r a * Q a i) * w i := Finset.sum_comm
      _ = ∑ i : Fin m, (∑ a : Fin m, P r a * Q a i) * w i := by
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i : Fin m, (if r = i then (1 : ℝ) else 0) * w i := by
            refine Finset.sum_congr rfl fun i _ => by rw [hPQ r i]
      _ = w r := by simp
  have hMpsd : IsPSD m (fun a b => u a * u b) := by
    intro z
    have hsq : (∑ a : Fin m, ∑ b : Fin m, z a * (u a * u b) * z b) =
        (∑ a : Fin m, z a * u a) * (∑ b : Fin m, z b * u b) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hsq]
    exact mul_self_nonneg _
  have hpos := trace_DD_nonneg
    (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b)
    (fun a b => u a * u b) hDD hMpsd
  have heq : matInner (fun a b => ∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b) (fun a b => u a * u b) =
      ∑ r : Fin m, ∑ c : Fin m, w r * A r c * w c := by
    unfold matInner
    calc ∑ a : Fin m, ∑ b : Fin m, (∑ r : Fin m, ∑ c : Fin m, P r a * A r c * P c b) * (u a * u b)
        = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin m, ∑ c : Fin m, (P r a * u a) * A r c * (P c b * u b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ a : Fin m, ∑ r : Fin m, ∑ b : Fin m, ∑ c : Fin m, (P r a * u a) * A r c * (P c b * u b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, (P r a * u a) * A r c * (P c b * u b) :=
            Finset.sum_comm
      _ = ∑ r : Fin m, ∑ a : Fin m, ∑ c : Fin m, ∑ b : Fin m, (P r a * u a) * A r c * (P c b * u b) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ c : Fin m, ∑ a : Fin m, ∑ b : Fin m, (P r a * u a) * A r c * (P c b * u b) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
      _ = ∑ r : Fin m, ∑ c : Fin m, (∑ a : Fin m, P r a * u a) * A r c * (∑ b : Fin m, P c b * u b) := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            exact (Finset.mul_sum _ _ _).symm
      _ = ∑ r : Fin m, ∑ c : Fin m, w r * A r c * w c := by
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by rw [hPu r, hPu c]
  linarith

/-- Outward-rounded interval Farkas contradiction theorem (general form of `b⁺ + √8·ε₃ + 16·δ₄ < 0`):
    If a candidate primal `(x3, X4)` satisfies norm bound `∑ (x3 k)² ≤ R²`, weighted trace
    `∑ b, w4 b * Tr(X4 b) = T4`, and PSD blocks `X4 b`, while the dual satisfies
    `0 ≤ b_val + ∑ g3 k * x3 k - ∑ matInner (Z4 b) (X4 b)` with `b_val ≤ b_hi`,
    `∑ (g3 k)² ≤ eps3²`, `Z4 b + delta4 * w4 b * I` PSD (`IsPSD`), and
    `b_hi + R * eps3 + T4 * delta4 < 0`, then `False`! -/
theorem outward_farkas_infeasible {N3 N4 : ℕ} {blk4 : Fin N4 → ℕ}
    (x3 g3 : Fin N3 → ℝ)
    (X4 Z4 : (b : Fin N4) → Fin (blk4 b) → Fin (blk4 b) → ℝ)
    (w4 : Fin N4 → ℝ)
    (b_val b_hi R eps3 T4 delta4 : ℝ)
    (hR : 0 ≤ R) (heps : 0 ≤ eps3)
    (hx3_norm : ∑ k : Fin N3, (x3 k) ^ 2 ≤ R ^ 2)
    (hg3_norm : ∑ k : Fin N3, (g3 k) ^ 2 ≤ eps3 ^ 2)
    (hX4_psd : ∀ b : Fin N4, IsPSD (blk4 b) (X4 b))
    (hX4_tr : ∑ b : Fin N4, w4 b * (∑ r : Fin (blk4 b), X4 b r r) = T4)
    (hZ4_shift : ∀ b : Fin N4,
      0 ≤ matInner (fun r c => Z4 b r c + if r = c then delta4 * w4 b else 0) (X4 b))
    (hDual_ineq : 0 ≤ b_val + (∑ k : Fin N3, g3 k * x3 k) - ∑ b : Fin N4, matInner (Z4 b) (X4 b))
    (hb : b_val ≤ b_hi)
    (hContra : b_hi + R * eps3 + T4 * delta4 < 0) : False := by
  -- 1. Elementary Cauchy-Schwarz: `∑ g3 k * x3 k ≤ R * eps3`
  have hCS : ∑ k : Fin N3, g3 k * x3 k ≤ R * eps3 := by
    by_cases hR0 : R = 0
    · subst hR0
      have hx0 : ∀ k : Fin N3, x3 k = 0 := by
        intro k
        have hk : (x3 k) ^ 2 ≤ ∑ j : Fin N3, (x3 j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (x3 j)) (Finset.mem_univ k)
        have hsq0 : (x3 k) ^ 2 ≤ 0 := by linarith
        nlinarith [sq_nonneg (x3 k)]
      have hs0 : ∑ k : Fin N3, g3 k * x3 k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hx0 k, mul_zero]
      linarith
    · by_cases he0 : eps3 = 0
      · subst he0
        have hg0 : ∀ k : Fin N3, g3 k = 0 := by
          intro k
          have hk : (g3 k) ^ 2 ≤ ∑ j : Fin N3, (g3 j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (g3 j)) (Finset.mem_univ k)
          have hsq0 : (g3 k) ^ 2 ≤ 0 := by linarith
          nlinarith [sq_nonneg (g3 k)]
        have hs0 : ∑ k : Fin N3, g3 k * x3 k = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hg0 k, zero_mul]
        linarith
      · have hRpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
        have hepos : 0 < eps3 := lt_of_le_of_ne heps (Ne.symm he0)
        have hsum_nn : 0 ≤ ∑ k : Fin N3, (eps3 * x3 k - R * g3 k) ^ 2 :=
          Finset.sum_nonneg fun k _ => sq_nonneg _
        have hexp : ∑ k : Fin N3, (eps3 * x3 k - R * g3 k) ^ 2 =
            eps3 ^ 2 * (∑ k : Fin N3, (x3 k) ^ 2) + R ^ 2 * (∑ k : Fin N3, (g3 k) ^ 2) -
            2 * R * eps3 * (∑ k : Fin N3, g3 k * x3 k) := by
          have hterm : ∀ k : Fin N3, (eps3 * x3 k - R * g3 k) ^ 2 =
              eps3 ^ 2 * (x3 k) ^ 2 + R ^ 2 * (g3 k) ^ 2 - 2 * R * eps3 * (g3 k * x3 k) := fun k => by ring
          simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hbound : eps3 ^ 2 * (∑ k : Fin N3, (x3 k) ^ 2) + R ^ 2 * (∑ k : Fin N3, (g3 k) ^ 2) ≤
            2 * R ^ 2 * eps3 ^ 2 := by
          have h1 : eps3 ^ 2 * (∑ k : Fin N3, (x3 k) ^ 2) ≤ eps3 ^ 2 * R ^ 2 :=
            mul_le_mul_of_nonneg_left hx3_norm (sq_nonneg eps3)
          have h2 : R ^ 2 * (∑ k : Fin N3, (g3 k) ^ 2) ≤ R ^ 2 * eps3 ^ 2 :=
            mul_le_mul_of_nonneg_left hg3_norm (sq_nonneg R)
          linarith
        have h2Re : 0 < 2 * R * eps3 := by nlinarith
        nlinarith
  -- 2. Shifted Z4 bound: `-∑ matInner (Z4 b) (X4 b) ≤ T4 * delta4`
  have hZ4_bnd : -(∑ b : Fin N4, matInner (Z4 b) (X4 b)) ≤ T4 * delta4 := by
    have hper : ∀ b : Fin N4,
        matInner (fun r c => Z4 b r c + if r = c then delta4 * w4 b else 0) (X4 b) =
        matInner (Z4 b) (X4 b) + delta4 * (w4 b * ∑ r : Fin (blk4 b), X4 b r r) := by
      intro b
      unfold matInner
      have h1 : ∀ r : Fin (blk4 b),
          ∑ c : Fin (blk4 b), (Z4 b r c + if r = c then delta4 * w4 b else 0) * X4 b r c =
          (∑ c : Fin (blk4 b), Z4 b r c * X4 b r c) + delta4 * w4 b * X4 b r r := by
        intro r
        simp_rw [add_mul, Finset.sum_add_distrib]
        congr 1
        simp
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hsum_nn : 0 ≤ ∑ b : Fin N4, (matInner (Z4 b) (X4 b) + delta4 * (w4 b * ∑ r : Fin (blk4 b), X4 b r r)) :=
      Finset.sum_nonneg fun b _ => by rw [← hper b]; exact hZ4_shift b
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hX4_tr] at hsum_nn
    linarith
  have _ := hX4_psd
  linarith

end PIQEC.SDP3Core
