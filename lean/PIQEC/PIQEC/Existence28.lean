import PIQEC.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Exact Algebraic Existence Witness for `((n = 28, K = 2, d = 6))` PI Qubit Code

Constructs the octahedral (`O = S₄`, 2D irrep `E`) permutation-invariant qubit code of length
`n = 28` and distance `d = 6` directly in `ℂ²⁹`, using the exact biquadratic radical:
  `230534669 * w₂⁴ - 130414538492532 * w₂² - 7434675579051342801 = 0`,  `w₂ > 0`.

After clearing the global integer denominator (`L = 606784258779529446`), all unnormalized codeword
coordinates live in `ℤ[w₂]` (degree ≤ 3), and every spherical tensor `sphTensorInt 28 L s`
is represented by its exact 1-diagonal `29`-element integer vector on `i - j = L - s`.
All 108 Knill–Laflamme conditions (`0 ≤ L ≤ 5`, `0 ≤ s ≤ 2L`) reduce via `innerC_diagD_sphTensor`
to pure-integer polynomial identities kernel-verified in seconds with ZERO custom axioms.
-/

namespace PIQEC.Existence28

open scoped BigOperators

def A_q : ℤ := 230534669
def B_q : ℤ := -130414538492532
def C_q : ℤ := -7434675579051342801
def half_B : ℤ := 65207269246266
def disc_q : ℤ := 5965938436294012322389010625

def A2_q : ℤ := 53146233610939561
def c4_0 : ℤ := 1713950473738984646634067869
def c4_2 : ℤ := 30065072464163623591908
def c6_0 : ℤ := 969589784483678981973356910462132
def c6_2 : ℤ := 18721902323959095349653838893

/-- Pure integer polynomial `c0 + c1*w + c2*w^2 + c3*w^3` in `ℤ[w]`. -/
abbrev Z4 := ℤ × ℤ × ℤ × ℤ

def z4Zero : Z4 := (0, 0, 0, 0)

def z4IsZero (x : Z4) : Bool :=
  x.1 == 0 && x.2.1 == 0 && x.2.2.1 == 0 && x.2.2.2 == 0

def z4Add (x y : Z4) : Z4 :=
  if z4IsZero x then y
  else if z4IsZero y then x
  else (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def z4Sub (x y : Z4) : Z4 :=
  if z4IsZero y then x
  else (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def z4Scale (s : ℤ) (x : Z4) : Z4 :=
  if s == 0 || z4IsZero x then z4Zero
  else (s * x.1, s * x.2.1, s * x.2.2.1, s * x.2.2.2)

def z4Eq (x y : Z4) : Bool :=
  x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2 == y.2.2.2

/-- Exact pure-integer product representing `A_q^2 * evalR w2 x * evalR w2 y` modulo
    `A_q * w2^4 + B_q * w2^2 + C_q = 0`. Zero division, zero GCD! -/
def z4MulScaled (x y : Z4) : Z4 :=
  if z4IsZero x || z4IsZero y then z4Zero
  else
    let (a0, a1, a2, a3) := x
    let (b0, b1, b2, b3) := y
    let p0 := a0 * b0
    let p1 := a0 * b1 + a1 * b0
    let p2 := a0 * b2 + a1 * b1 + a2 * b0
    let p3 := a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0
    let p4 := a1 * b3 + a2 * b2 + a3 * b1
    let p5 := a2 * b3 + a3 * b2
    let p6 := a3 * b3
    (A2_q * p0 + c4_0 * p4 + c6_0 * p6,
     A2_q * p1 + c4_0 * p5,
     A2_q * p2 + c4_2 * p4 + c6_2 * p6,
     A2_q * p3 + c4_2 * p5)

noncomputable def evalR (w : ℝ) (x : Z4) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ) * w + (x.2.2.1 : ℝ) * w ^ 2 + (x.2.2.2 : ℝ) * w ^ 3

noncomputable def evalC (w : ℝ) (z : Z4 × Z4) : ℂ :=
  ⟨evalR w z.1, evalR w z.2⟩

noncomputable def t_real : ℝ := ((half_B : ℝ) + Real.sqrt (disc_q : ℝ)) / (A_q : ℝ)
noncomputable def w2_real : ℝ := Real.sqrt t_real

lemma A_q_pos : (0 : ℝ) < (A_q : ℝ) := by unfold A_q; norm_num
lemma disc_q_pos : (0 : ℝ) < (disc_q : ℝ) := by unfold disc_q; norm_num

lemma t_real_pos : (0 : ℝ) < t_real := by
  unfold t_real half_B A_q
  have hsq : (0 : ℝ) < Real.sqrt (disc_q : ℝ) := Real.sqrt_pos.mpr disc_q_pos
  positivity

lemma w2_real_sq : w2_real ^ 2 = t_real :=
  Real.sq_sqrt (le_of_lt t_real_pos)

lemma w2_real_minpoly : (A_q : ℝ) * w2_real ^ 4 + (B_q : ℝ) * w2_real ^ 2 + (C_q : ℝ) = 0 := by
  have hsq : w2_real ^ 2 = t_real := w2_real_sq
  have h4 : w2_real ^ 4 = t_real ^ 2 := by
    calc w2_real ^ 4 = (w2_real ^ 2) ^ 2 := by ring
      _ = t_real ^ 2 := by rw [hsq]
  rw [h4, hsq]
  have hsd : Real.sqrt (disc_q : ℝ) ^ 2 = (disc_q : ℝ) := Real.sq_sqrt (le_of_lt disc_q_pos)
  have hA : (A_q : ℝ) ≠ 0 := ne_of_gt A_q_pos
  have hnum : (half_B : ℝ) ^ 2 - (A_q : ℝ) * (C_q : ℝ) = (disc_q : ℝ) := by
    unfold half_B A_q C_q disc_q; norm_num
  have hB : (B_q : ℝ) = -2 * (half_B : ℝ) := by unfold B_q half_B; norm_num
  unfold t_real
  field_simp [hA]
  rw [hB]
  nlinarith [hsd, hnum]

lemma A2_q_cast : (A2_q : ℝ) = (A_q : ℝ) ^ 2 := by unfold A2_q A_q; norm_num
lemma c4_0_cast : (c4_0 : ℝ) = -(A_q : ℝ) * (C_q : ℝ) := by unfold c4_0 A_q C_q; norm_num
lemma c4_2_cast : (c4_2 : ℝ) = -(A_q : ℝ) * (B_q : ℝ) := by unfold c4_2 A_q B_q; norm_num
lemma c6_0_cast : (c6_0 : ℝ) = (B_q : ℝ) * (C_q : ℝ) := by unfold c6_0 B_q C_q; norm_num
lemma c6_2_cast : (c6_2 : ℝ) = (B_q : ℝ) ^ 2 - (A_q : ℝ) * (C_q : ℝ) := by unfold c6_2 A_q B_q C_q; norm_num

lemma evalR_zero (w : ℝ) : evalR w z4Zero = 0 := by simp [evalR, z4Zero]

lemma evalR_of_z4IsZero (w : ℝ) (x : Z4) (h : z4IsZero x = true) : evalR w x = 0 := by
  unfold z4IsZero at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp [evalR, h0, h1, h2, h3]

lemma evalR_add (w : ℝ) (x y : Z4) : evalR w (z4Add x y) = evalR w x + evalR w y := by
  unfold z4Add
  by_cases hx : z4IsZero x = true
  · simp [hx, evalR_of_z4IsZero w x hx]
  · by_cases hy : z4IsZero y = true
    · simp [hx, hy, evalR_of_z4IsZero w y hy]
    · simp only [hx, hy, Bool.false_eq_true, ↓reduceIte, evalR, Int.cast_add]; ring

lemma evalR_sub (w : ℝ) (x y : Z4) : evalR w (z4Sub x y) = evalR w x - evalR w y := by
  unfold z4Sub
  by_cases hy : z4IsZero y = true
  · simp [hy, evalR_of_z4IsZero w y hy]
  · simp only [hy, Bool.false_eq_true, ↓reduceIte, evalR, Int.cast_sub]; ring

lemma evalR_scale (w : ℝ) (s : ℤ) (x : Z4) : evalR w (z4Scale s x) = (s : ℝ) * evalR w x := by
  unfold z4Scale
  by_cases hs : (s == 0 || z4IsZero x) = true
  · simp only [hs, ↓reduceIte, evalR_zero]
    simp only [Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | hx
    · simp
    · simp [evalR_of_z4IsZero w x hx]
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalR, Int.cast_mul]; ring

lemma evalR_eq_of_z4Eq (w : ℝ) (x y : Z4) (h : z4Eq x y = true) : evalR w x = evalR w y := by
  unfold z4Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp [evalR, h0, h1, h2, h3]

lemma evalR_mulScaled (x y : Z4) :
    evalR w2_real (z4MulScaled x y) = (A_q : ℝ) ^ 2 * (evalR w2_real x * evalR w2_real y) := by
  unfold z4MulScaled
  by_cases hz : (z4IsZero x || z4IsZero y) = true
  · simp only [hz, ↓reduceIte, evalR_zero]
    simp only [Bool.or_eq_true] at hz
    rcases hz with hx | hy
    · simp [evalR_of_z4IsZero w2_real x hx]
    · simp [evalR_of_z4IsZero w2_real y hy]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    rcases x with ⟨a0, a1, a2, a3⟩
    rcases y with ⟨b0, b1, b2, b3⟩
    have hm := w2_real_minpoly
    simp only [evalR, Int.cast_add, Int.cast_mul, A2_q_cast, c4_0_cast, c4_2_cast, c6_0_cast, c6_2_cast]
    linear_combination
      -((a1 : ℝ) * (b3 : ℝ) + (a2 : ℝ) * (b2 : ℝ) + (a3 : ℝ) * (b1 : ℝ)) * (A_q : ℝ) * hm
      -((a2 : ℝ) * (b3 : ℝ) + (a3 : ℝ) * (b2 : ℝ)) * (A_q : ℝ) * w2_real * hm
      -(a3 : ℝ) * (b3 : ℝ) * ((A_q : ℝ) * w2_real ^ 2 - (B_q : ℝ)) * hm

def u0ReList : List Z4 := [(0, 0, 0, 0), (0, 0, 0, 0), (0, 606784258779529446, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 3430710395889966252, 0, -19907129737488), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 123274294052919001146, 0, -257888990684864), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 751669355564363121768, 0, -987344946057312), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 123274294052919001146, 0, -257888990684864), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 3430710395889966252, 0, -19907129737488), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 606784258779529446, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
def u0ImList : List Z4 := [(0, 0, 0, 0), (0, 0, 0, 0), (49149524961141885126, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (5442854801252379130620, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (22678561671884913044250, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (177640425930984241955400, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (22678561671884913044250, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (5442854801252379130620, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (49149524961141885126, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0)]
def u1ReList : List Z4 := [(0, 122838492795354018, 0, -188346824573), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 5810373695817372654, 0, -5998281552711), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 145504406874861354474, 0, -53200255030461), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 351708847426295976582, 0, -712081710043263), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 351708847426295976582, 0, -712081710043263), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 145504406874861354474, 0, -53200255030461), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 5810373695817372654, 0, -5998281552711), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 122838492795354018, 0, -188346824573)]
def u1ImList : List Z4 := [(28562201895407850351, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2662265935395185444325, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (12246423302817853043895, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (102053527523482108699125, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (102053527523482108699125, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (12246423302817853043895, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (2662265935395185444325, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), (28562201895407850351, 0, 0, 0)]

def u0Re (k : Fin 29) : Z4 := u0ReList.getD k.val z4Zero
def u0Im (k : Fin 29) : Z4 := u0ImList.getD k.val z4Zero
def u1Re (k : Fin 29) : Z4 := u1ReList.getD k.val z4Zero
def u1Im (k : Fin 29) : Z4 := u1ImList.getD k.val z4Zero

/-!
## Exact 1-Diagonal `29`-Element Representation of `sphTensorInt 28 L s`
A 1-diagonal matrix `(d, v) : ℤ × List ℤ` represents `M[i, j] = if (i : ℤ) - (j : ℤ) = d then v.getD i 0 else 0`.
Every step (`mulRightJp`, `commJm`) operates on a `29`-element `List ℤ` in O(29) kernel steps!
-/

def diagGet (v : List ℤ) (i : ℕ) : ℤ := v.getD i 0

def diagEntry (D : ℤ × List ℤ) (i j : ℕ) : ℤ :=
  if (i : ℤ) - (j : ℤ) == D.1 then diagGet D.2 i else 0

def diagId29 : ℤ × List ℤ :=
  (0, List.replicate 29 1)

def diagMulRightJp28 (D : ℤ × List ℤ) : ℤ × List ℤ :=
  let d' := D.1 + 1
  (d', (List.range 29).map fun (i : ℕ) =>
    let jz : ℤ := (i : ℤ) - d'
    if 0 ≤ jz ∧ jz < 28 then diagGet D.2 i * (28 - jz) else 0)

def diagCommJm28 (D : ℤ × List ℤ) : ℤ × List ℤ :=
  let d' := D.1 - 1
  (d', (List.range 29).map fun (i : ℕ) =>
    let jz : ℤ := (i : ℤ) - d'
    if 0 ≤ jz ∧ jz < 29 then
      let t1 : ℤ := if i < 28 then ((i + 1 : ℕ) : ℤ) * diagGet D.2 (i + 1) else 0
      let t2 : ℤ := if 0 < jz then diagGet D.2 i * jz else 0
      t1 - t2
    else 0)

def powJpDiag28 : ℕ → ℤ × List ℤ
  | 0 => diagId29
  | L + 1 => diagMulRightJp28 (powJpDiag28 L)

def iterCommJmDiag28 : ℕ → ℤ × List ℤ → ℤ × List ℤ
  | 0, D => D
  | s + 1, D => iterCommJmDiag28 s (diagCommJm28 D)

def sphTensorDiag28 (L s : ℕ) : ℤ × List ℤ :=
  iterCommJmDiag28 s (powJpDiag28 L)

private lemma diagGet_map_range (f : ℕ → ℤ) (i : ℕ) (hi : i < 29) :
    diagGet ((List.range 29).map f) i = f i := by
  unfold diagGet
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

lemma diagId29_cast (i j : Fin 29) :
    (diagEntry diagId29 i.val j.val : ℚ) = (1 : Matrix (Fin 29) (Fin 29) ℚ) i j := by
  unfold diagEntry diagId29 diagGet
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst h
    have hge : (List.replicate 29 (1 : ℤ)).getD i.val 0 = 1 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      simp [i.isLt]
    simp only [sub_self, beq_self_eq_true, ↓reduceIte]
    rw [hge]; simp
  · have hne : (i.val : ℤ) - (j.val : ℤ) ≠ 0 := by
      intro heq; apply h; apply Fin.ext; omega
    simp [h, hne]

lemma diagMulRightJp28_cast (D : ℤ × List ℤ) (Aq : Matrix (Fin 29) (Fin 29) ℚ)
    (hD : ∀ i j : Fin 29, (diagEntry D i.val j.val : ℚ) = Aq i j) :
    ∀ i j : Fin 29, (diagEntry (diagMulRightJp28 D) i.val j.val : ℚ) = (Aq * JpInt 28) i j := by
  intro i j
  rw [Matrix.mul_apply]
  have hrhs : (∑ k : Fin 29, Aq i k * JpInt 28 k j) =
      if hj : j.val < 28 then Aq i ⟨j.val + 1, by omega⟩ * ((28 - j.val : ℕ) : ℚ) else 0 := by
    by_cases hj : j.val < 28
    · simp only [hj, ↓reduceDIte]
      let k0 : Fin 29 := ⟨j.val + 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp [JpInt, k0]
      · intro k _ hk
        have hne : k.val ≠ j.val + 1 := fun hv => hk (Fin.ext hv)
        simp [JpInt, hne]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    · simp only [hj, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro k _
      have hne : k.val ≠ j.val + 1 := by omega
      simp [JpInt, hne]
  rw [hrhs]
  unfold diagEntry diagMulRightJp28
  dsimp only
  by_cases hdiff : (i.val : ℤ) - (j.val : ℤ) = D.1 + 1
  · simp only [hdiff, beq_self_eq_true, ↓reduceIte]
    rw [diagGet_map_range _ i.val i.isLt]
    have hjz : (i.val : ℤ) - (D.1 + 1) = (j.val : ℤ) := by omega
    rw [hjz]
    by_cases hj : j.val < 28
    · have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < 28 := by omega
      simp only [hcond, and_self, ↓reduceIte, hj, ↓reduceDIte]
      rw [← hD i ⟨j.val + 1, by omega⟩]
      unfold diagEntry
      have hd2 : (i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ) = D.1 := by omega
      simp only [hd2, beq_self_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast]
      have hsub : ((28 - j.val : ℕ) : ℚ) = 28 - (j.val : ℚ) := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hsub]
    · simp [hj]
  · have hbeq : ((i.val : ℤ) - (j.val : ℤ) == D.1 + 1) = false := beq_false_of_ne hdiff
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
    by_cases hj : j.val < 28
    · simp only [hj, ↓reduceDIte]
      rw [← hD i ⟨j.val + 1, by omega⟩]
      unfold diagEntry
      have hne2 : ((i.val : ℤ) - ((j.val + 1 : ℕ) : ℤ) == D.1) = false := beq_false_of_ne (by omega)
      rw [hne2]; simp
    · simp [hj]

lemma diagCommJm28_cast (D : ℤ × List ℤ) (Aq : Matrix (Fin 29) (Fin 29) ℚ)
    (hD : ∀ i j : Fin 29, (diagEntry D i.val j.val : ℚ) = Aq i j) :
    ∀ i j : Fin 29, (diagEntry (diagCommJm28 D) i.val j.val : ℚ) = (JmInt 28 * Aq - Aq * JmInt 28) i j := by
  intro i j
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  have hL : (∑ k : Fin 29, JmInt 28 i k * Aq k j) =
      if hi : i.val < 28 then ((i.val + 1 : ℕ) : ℚ) * Aq ⟨i.val + 1, by omega⟩ j else 0 := by
    by_cases hi : i.val < 28
    · simp only [hi, ↓reduceDIte]
      let k0 : Fin 29 := ⟨i.val + 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · simp [JmInt, k0]
      · intro k _ hk
        have hne : k.val ≠ i.val + 1 := fun hv => hk (Fin.ext hv)
        simp [JmInt, hne]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    · simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro k _
      have hne : k.val ≠ i.val + 1 := by omega
      simp [JmInt, hne]
  have hR : (∑ k : Fin 29, Aq i k * JmInt 28 k j) =
      if hj : 0 < j.val then Aq i ⟨j.val - 1, by omega⟩ * (j.val : ℚ) else 0 := by
    by_cases hj : 0 < j.val
    · simp only [hj, ↓reduceDIte]
      let k0 : Fin 29 := ⟨j.val - 1, by omega⟩
      rw [Finset.sum_eq_single k0]
      · have hjeq : j.val = k0.val + 1 := by simp [k0]; omega
        simp only [JmInt, hjeq, ↓reduceIte]
        have hcast : ((k0.val + 1 : ℕ) : ℚ) = (j.val : ℚ) := by exact_mod_cast hjeq.symm
        have hfin : (⟨k0.val + 1 - 1, by omega⟩ : Fin 29) = k0 := by apply Fin.ext; simp
        rw [hcast, hfin]
      · intro k _ hk
        have hne : j.val ≠ k.val + 1 := fun hv => hk (Fin.ext (by simp [k0]; omega))
        simp [JmInt, hne]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    · simp only [hj, ↓reduceDIte]
      apply Finset.sum_eq_zero; intro k _
      have hne : j.val ≠ k.val + 1 := by omega
      simp [JmInt, hne]
  rw [hL, hR]
  unfold diagEntry diagCommJm28
  dsimp only
  by_cases hdiff : (i.val : ℤ) - (j.val : ℤ) = D.1 - 1
  · simp only [hdiff, beq_self_eq_true, ↓reduceIte]
    rw [diagGet_map_range _ i.val i.isLt]
    have hjz : (i.val : ℤ) - (D.1 - 1) = (j.val : ℤ) := by omega
    rw [hjz]
    have hcond : (0 : ℤ) ≤ (j.val : ℤ) ∧ (j.val : ℤ) < 29 := by omega
    simp only [hcond, and_self, ↓reduceIte, Int.cast_sub]
    congr 1
    · by_cases hi : i.val < 28
      · simp only [hi, ↓reduceIte, ↓reduceDIte, Int.cast_mul, Int.cast_natCast]
        rw [← hD ⟨i.val + 1, by omega⟩ j]
        unfold diagEntry
        have hd1 : (((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ) == D.1) = true := beq_iff_eq.mpr (by omega)
        rw [hd1]; simp
      · simp [hi]
    · by_cases hj : 0 < j.val
      · have hjz0 : (0 : ℤ) < (j.val : ℤ) := by omega
        simp only [hj, hjz0, ↓reduceIte, ↓reduceDIte, Int.cast_mul, Int.cast_natCast]
        rw [← hD i ⟨j.val - 1, by omega⟩]
        unfold diagEntry
        have hd2 : ((i.val : ℤ) - ((j.val - 1 : ℕ) : ℤ) == D.1) = true := beq_iff_eq.mpr (by omega)
        rw [hd2]; simp
      · simp [hj]
  · have hbeq : ((i.val : ℤ) - (j.val : ℤ) == D.1 - 1) = false := beq_false_of_ne hdiff
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Int.cast_zero]
    have hL0 : (if hi : i.val < 28 then ((i.val + 1 : ℕ) : ℚ) * Aq ⟨i.val + 1, by omega⟩ j else 0) = 0 := by
      split_ifs with hi
      · rw [← hD ⟨i.val + 1, by omega⟩ j]
        unfold diagEntry
        have hne1 : (((i.val + 1 : ℕ) : ℤ) - (j.val : ℤ) == D.1) = false := beq_false_of_ne (by omega)
        rw [hne1]; simp
      · rfl
    have hR0 : (if hj : 0 < j.val then Aq i ⟨j.val - 1, by omega⟩ * (j.val : ℚ) else 0) = 0 := by
      split_ifs with hj
      · rw [← hD i ⟨j.val - 1, by omega⟩]
        unfold diagEntry
        have hne2 : ((i.val : ℤ) - ((j.val - 1 : ℕ) : ℤ) == D.1) = false := beq_false_of_ne (by omega)
        rw [hne2]; simp
      · rfl
    rw [hL0, hR0, sub_self]

lemma powJpDiag28_cast (L : ℕ) :
    ∀ i j : Fin 29, (diagEntry (powJpDiag28 L) i.val j.val : ℚ) = ((JpInt 28) ^ L) i j := by
  induction L with
  | zero => exact diagId29_cast
  | succ L ih =>
    rw [pow_succ]
    exact diagMulRightJp28_cast (powJpDiag28 L) ((JpInt 28) ^ L) ih

lemma sphTensorDiag28_cast (L s : ℕ) :
    ∀ i j : Fin 29, (diagEntry (sphTensorDiag28 L s) i.val j.val : ℚ) = sphTensorInt 28 L s i j := by
  unfold sphTensorDiag28 sphTensorInt
  have hgen : ∀ (r : ℕ) (D : ℤ × List ℤ) (Aq : Matrix (Fin 29) (Fin 29) ℚ),
      (∀ i j : Fin 29, (diagEntry D i.val j.val : ℚ) = Aq i j) →
      ∀ i j : Fin 29, (diagEntry (iterCommJmDiag28 r D) i.val j.val : ℚ) = iterCommQ (JmInt 28) r Aq i j := by
    intro r
    induction r with
    | zero => intro D Aq h; exact h
    | succ r ih => intro D Aq h; exact ih _ _ (diagCommJm28_cast D Aq h)
  exact hgen s _ _ (powJpDiag28_cast L)

private lemma list_finRange_sum_eq_univ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  have h1 : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [← h1, List.sum_toFinset f (List.nodup_finRange n)]

def z4Sum {α : Type*} (l : List α) (f : α → Z4) : Z4 :=
  l.foldl (fun acc a => z4Add acc (f a)) z4Zero

lemma evalR_z4Sum_aux {α : Type*} (l : List α) (f : α → Z4) (init : Z4) :
    evalR w2_real (l.foldl (fun acc a => z4Add acc (f a)) init) =
    evalR w2_real init + (l.map (fun a => evalR w2_real (f a))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, evalR_add]; ring

lemma evalR_z4Sum_fin (f : Fin 29 → Z4) :
    evalR w2_real (z4Sum (List.finRange 29) f) = ∑ i : Fin 29, evalR w2_real (f i) := by
  unfold z4Sum
  rw [evalR_z4Sum_aux, evalR_zero, zero_add, list_finRange_sum_eq_univ]

/-- O(29) single-loop 1-diagonal sesquilinear form in `ℤ[w₂]`:
    computes `A_q^2 * ∑_i g_i * conj(u_i) * D_{i, i-d} * w_{i-d}` in `< 30` ops! -/
def quadFormDiag (uRe uIm wRe wIm : Fin 29 → Z4) (D : ℤ × List ℤ) : Z4 × Z4 :=
  let rng := List.finRange 29
  (z4Sum rng fun i =>
    if z4IsZero (uRe i) && z4IsZero (uIm i) then z4Zero
    else
      let jz : ℤ := (i.val : ℤ) - D.1
      if h : 0 ≤ jz ∧ jz < 29 then
        let a : ℤ := diagGet D.2 i.val
        if a == 0 then z4Zero
        else
          let j : Fin 29 := ⟨jz.toNat, by omega⟩
          let sc : ℤ := (metricWeight 28 i.val : ℤ) * a
          z4Scale sc (z4Add (z4MulScaled (uRe i) (wRe j)) (z4MulScaled (uIm i) (wIm j)))
      else z4Zero,
   z4Sum rng fun i =>
    if z4IsZero (uRe i) && z4IsZero (uIm i) then z4Zero
    else
      let jz : ℤ := (i.val : ℤ) - D.1
      if h : 0 ≤ jz ∧ jz < 29 then
        let a : ℤ := diagGet D.2 i.val
        if a == 0 then z4Zero
        else
          let j : Fin 29 := ⟨jz.toNat, by omega⟩
          let sc : ℤ := (metricWeight 28 i.val : ℤ) * a
          z4Scale sc (z4Sub (z4MulScaled (uRe i) (wIm j)) (z4MulScaled (uIm i) (wRe j)))
      else z4Zero)

private lemma complex_sum_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum Complex.reAddGroupHom f s

private lemma complex_sum_im {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum Complex.imAddGroupHom f s

private lemma inner_sum_diag (wRe wIm : Fin 29 → Z4) (D : ℤ × List ℤ)
    (Aq : Matrix (Fin 29) (Fin 29) ℚ)
    (hD : ∀ i j : Fin 29, (diagEntry D i.val j.val : ℚ) = Aq i j) (i : Fin 29) :
    (∑ j : Fin 29, (Aq i j : ℂ) * evalC w2_real (wRe j, wIm j)) =
    if h : 0 ≤ (i.val : ℤ) - D.1 ∧ (i.val : ℤ) - D.1 < 29 then
      ((diagGet D.2 i.val : ℝ) : ℂ) * evalC w2_real (wRe ⟨((i.val : ℤ) - D.1).toNat, by omega⟩, wIm ⟨((i.val : ℤ) - D.1).toNat, by omega⟩)
    else 0 := by
  by_cases h : 0 ≤ (i.val : ℤ) - D.1 ∧ (i.val : ℤ) - D.1 < 29
  · rw [dif_pos h]
    let j0 : Fin 29 := ⟨((i.val : ℤ) - D.1).toNat, by omega⟩
    rw [Finset.sum_eq_single j0]
    · rw [← hD i j0]
      unfold diagEntry
      have hd : ((i.val : ℤ) - (j0.val : ℤ) == D.1) = true := beq_iff_eq.mpr (by simp [j0]; omega)
      rw [hd]; simp [j0]
    · intro j _ hj
      rw [← hD i j]
      unfold diagEntry
      have hne : ((i.val : ℤ) - (j.val : ℤ) == D.1) = false := beq_false_of_ne (by
        intro heq; apply hj; apply Fin.ext; simp [j0]; omega)
      rw [hne]; simp
    · intro hnot; exact absurd (Finset.mem_univ j0) hnot
  · rw [dif_neg h]
    apply Finset.sum_eq_zero; intro j _
    rw [← hD i j]
    unfold diagEntry
    have hne : ((i.val : ℤ) - (j.val : ℤ) == D.1) = false := beq_false_of_ne (by omega)
    rw [hne]; simp

theorem evalC_quadFormDiag (uRe uIm wRe wIm : Fin 29 → Z4)
    (D : ℤ × List ℤ) (Aq : Matrix (Fin 29) (Fin 29) ℚ)
    (hD : ∀ i j : Fin 29, (diagEntry D i.val j.val : ℚ) = Aq i j) :
    evalC w2_real (quadFormDiag uRe uIm wRe wIm D) =
    (((A_q : ℝ) ^ 2 : ℝ) : ℂ) *
      ∑ i : Fin 29, (metricWeight 28 i.val : ℂ) *
        starRingEnd ℂ (evalC w2_real (uRe i, uIm i)) *
        (∑ j : Fin 29, (Aq i j : ℂ) * evalC w2_real (wRe j, wIm j)) := by
  apply Complex.ext
  · change evalR w2_real (quadFormDiag uRe uIm wRe wIm D).1 = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        complex_sum_re, Finset.mul_sum]
    unfold quadFormDiag
    dsimp only
    rw [evalR_z4Sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum_diag wRe wIm D Aq hD i]
    by_cases hzi : (z4IsZero (uRe i) && z4IsZero (uIm i)) = true
    · simp only [hzi, ↓reduceIte, evalR_zero]
      simp only [Bool.and_eq_true] at hzi
      have hre0 := evalR_of_z4IsZero w2_real (uRe i) hzi.1
      have him0 := evalR_of_z4IsZero w2_real (uIm i) hzi.2
      have hu0 : evalC w2_real (uRe i, uIm i) = 0 := by apply Complex.ext <;> simp [evalC, hre0, him0]
      simp [hu0]
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 0 ≤ (i.val : ℤ) - D.1 ∧ (i.val : ℤ) - D.1 < 29
      · rw [dif_pos h, dif_pos h]
        by_cases ha : (diagGet D.2 i.val == 0) = true
        · have ha0 : diagGet D.2 i.val = 0 := by simpa using ha
          rw [if_pos ha, ha0]; simp [evalR_zero]
        · rw [if_neg ha]
          rw [evalR_scale, evalR_add, evalR_mulScaled, evalR_mulScaled]
          simp only [Int.cast_mul, Int.cast_natCast, evalC, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
      · rw [dif_neg h, dif_neg h]; simp [evalR_zero]
  · change evalR w2_real (quadFormDiag uRe uIm wRe wIm D).2 = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        complex_sum_im, Finset.mul_sum]
    unfold quadFormDiag
    dsimp only
    rw [evalR_z4Sum_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum_diag wRe wIm D Aq hD i]
    by_cases hzi : (z4IsZero (uRe i) && z4IsZero (uIm i)) = true
    · simp only [hzi, ↓reduceIte, evalR_zero]
      simp only [Bool.and_eq_true] at hzi
      have hre0 := evalR_of_z4IsZero w2_real (uRe i) hzi.1
      have him0 := evalR_of_z4IsZero w2_real (uIm i) hzi.2
      have hu0 : evalC w2_real (uRe i, uIm i) = 0 := by apply Complex.ext <;> simp [evalC, hre0, him0]
      simp [hu0]
    · simp only [hzi, Bool.false_eq_true, ↓reduceIte]
      by_cases h : 0 ≤ (i.val : ℤ) - D.1 ∧ (i.val : ℤ) - D.1 < 29
      · rw [dif_pos h, dif_pos h]
        by_cases ha : (diagGet D.2 i.val == 0) = true
        · have ha0 : diagGet D.2 i.val = 0 := by simpa using ha
          rw [if_pos ha, ha0]; simp [evalR_zero]
        · rw [if_neg ha]
          rw [evalR_scale, evalR_sub, evalR_mulScaled, evalR_mulScaled]
          simp only [Int.cast_mul, Int.cast_natCast, evalC, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im, Complex.natCast_re, Complex.natCast_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
      · rw [dif_neg h, dif_neg h]; simp [evalR_zero]

def norm0Z4 : Z4 := (quadFormDiag u0Re u0Im u0Re u0Im diagId29).1

def checkNormAndOrtho : Bool :=
  let n0 := quadFormDiag u0Re u0Im u0Re u0Im diagId29
  let n1 := quadFormDiag u1Re u1Im u1Re u1Im diagId29
  let ov := quadFormDiag u0Re u0Im u1Re u1Im diagId29
  z4Eq n0.2 z4Zero && z4Eq n1.2 z4Zero && z4Eq (z4Scale 3 n0.1) n1.1 &&
  z4Eq ov.1 z4Zero && z4Eq ov.2 z4Zero &&
  (0 < n0.1.1) && (n0.1.2.1 == 0) && (0 < n0.1.2.2.1) && (n0.1.2.2.2 == 0)

def checkKLSingle (L s : ℕ) : Bool :=
  let D := sphTensorDiag28 L s
  let d00 := quadFormDiag u0Re u0Im u0Re u0Im D
  let d11 := quadFormDiag u1Re u1Im u1Re u1Im D
  let d01 := quadFormDiag u0Re u0Im u1Re u1Im D
  let d10 := quadFormDiag u1Re u1Im u0Re u0Im D
  z4Eq (z4Scale 3 d00.1) d11.1 && z4Eq (z4Scale 3 d00.2) d11.2 &&
  z4Eq d01.1 z4Zero && z4Eq d01.2 z4Zero &&
  z4Eq d10.1 z4Zero && z4Eq d10.2 z4Zero

def checkAllKL : Bool :=
  (List.range 6).all fun L =>
    (List.range (2 * L + 1)).all fun s =>
      checkKLSingle L s

set_option maxRecDepth 8192 in
lemma checkNormAndOrtho_true : checkNormAndOrtho = true := by decide +kernel

set_option maxRecDepth 8192 in
lemma checkAllKL_true : checkAllKL = true := by decide +kernel

/-- Scaled norm `S0_real = A_q^2 * ||diagD 28 * u0||^2 > 0`. -/
noncomputable def S0_real : ℝ := evalR w2_real norm0Z4

lemma S0_real_pos : (0 : ℝ) < S0_real := by
  have h := checkNormAndOrtho_true
  unfold checkNormAndOrtho at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩ := h
  unfold S0_real norm0Z4 evalR
  generalize (quadFormDiag u0Re u0Im u0Re u0Im diagId29).1 = q at hc0 hc1 hc2 hc3 ⊢
  have h0 : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hc0
  have h1 : (q.2.1 : ℝ) = 0 := by exact_mod_cast hc1
  have h2 : (0 : ℝ) < (q.2.2.1 : ℝ) := by exact_mod_cast hc2
  have h3 : (q.2.2.2 : ℝ) = 0 := by exact_mod_cast hc3
  rw [h1, h3]
  have ht : (0 : ℝ) < w2_real ^ 2 := by rw [w2_real_sq]; exact t_real_pos
  nlinarith

noncomputable def N0_real : ℝ := S0_real / (A_q : ℝ) ^ 2

lemma N0_real_pos : (0 : ℝ) < N0_real := by
  unfold N0_real
  exact div_pos S0_real_pos (pow_pos A_q_pos 2)

noncomputable def v0_code : Fin 29 → ℂ :=
  fun k => (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) * mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)) k

noncomputable def v1_code : Fin 29 → ℂ :=
  fun k => (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) * mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)) k

private lemma innerC_smul_left {n : ℕ} (c : ℝ) (u w : Fin (n + 1) → ℂ) :
    innerC (fun k => (c : ℂ) * u k) w = (c : ℂ) * innerC u w := by
  simp only [innerC, map_mul, Complex.conj_ofReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma innerC_smul_right {n : ℕ} (c : ℝ) (u w : Fin (n + 1) → ℂ) :
    innerC u (fun k => (c : ℂ) * w k) = (c : ℂ) * innerC u w := by
  simp only [innerC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma mulVecC_smul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (c : ℝ) (v : Fin (n + 1) → ℂ) :
    mulVecC A (fun k => (c : ℂ) * v k) = fun i => (c : ℂ) * mulVecC A v i := by
  funext i
  simp only [mulVecC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma inv_sqrt_sq_mul (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ : ℝ) * ((Real.sqrt x)⁻¹ : ℝ) * x = 1 := by
  have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  have hne : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  field_simp [hne]
  linarith [hsq]

private lemma inv_sqrt_ratio_3 (x : ℝ) (hx : 0 < x) :
    ((Real.sqrt x)⁻¹ : ℝ) * ((Real.sqrt x)⁻¹ : ℝ) =
    ((Real.sqrt (3 * x))⁻¹ : ℝ) * ((Real.sqrt (3 * x))⁻¹ : ℝ) * 3 := by
  have hsq1 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx)
  have hsq3 : Real.sqrt (3 * x) * Real.sqrt (3 * x) = 3 * x := Real.mul_self_sqrt (by linarith)
  have hne1 : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx)
  have hne3 : Real.sqrt (3 * x) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by linarith))
  field_simp [hne1, hne3]
  nlinarith [hsq1, hsq3]

private lemma A_q_sq_ne_zero_C : ((((A_q : ℝ) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
  have hA2 : (0 : ℝ) < (A_q : ℝ) ^ 2 := pow_pos A_q_pos 2
  exact_mod_cast ne_of_gt hA2

private lemma mul_left_cancel_A2 {x y : ℂ}
    (h : ((((A_q : ℝ) ^ 2 : ℝ) : ℂ)) * x = ((((A_q : ℝ) ^ 2 : ℝ) : ℂ)) * y) : x = y :=
  mul_left_cancel₀ A_q_sq_ne_zero_C h

private lemma evalC_eq_zero_of_parts {z : Z4 × Z4}
    (h1 : evalR w2_real z.1 = 0) (h2 : evalR w2_real z.2 = 0) :
    evalC w2_real z = 0 := by
  apply Complex.ext <;> simp [evalC, h1, h2]

private lemma evalC_eq_three_mul_of_parts {z0 z1 : Z4 × Z4}
    (h1 : (3 : ℝ) * evalR w2_real z0.1 = evalR w2_real z1.1)
    (h2 : (3 : ℝ) * evalR w2_real z0.2 = evalR w2_real z1.2) :
    evalC w2_real z1 = (3 : ℂ) * evalC w2_real z0 := by
  apply Complex.ext <;> simp [evalC, ← h1, ← h2]

/-- Concrete theorem: `(v0_code, v1_code)` is a permutation-invariant qubit code of length `28` and distance `≥ 6`. -/
theorem isPICode_28_6 : IsPICode 28 6 v0_code v1_code := by
  have hmv1 : ∀ w : Fin 29 → ℂ, mulVecC (1 : Matrix (Fin 29) (Fin 29) ℂ) w = w := by
    intro w; funext i; simp [mulVecC, Matrix.one_apply]
  have hA2ne : (A_q : ℝ) ^ 2 ≠ 0 := ne_of_gt (pow_pos A_q_pos 2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := checkNormAndOrtho_true
    unfold checkNormAndOrtho at h
    simp only [Bool.and_eq_true] at h
    have h0im := evalR_eq_of_z4Eq w2_real _ _ h.1.1.1.1.1.1.1.1
    rw [evalR_zero] at h0im
    have hinner := innerC_diagD_sphTensor 28 0 0
      (fun i => evalC w2_real (u0Re i, u0Im i))
      (fun i => evalC w2_real (u0Re i, u0Im i))
    change innerC _ (mulVecC (1 : Matrix (Fin 29) (Fin 29) ℂ) _) = _ at hinner
    rw [hmv1] at hinner
    have hq := evalC_quadFormDiag u0Re u0Im u0Re u0Im diagId29 1 diagId29_cast
    change _ = ∑ i : Fin 29, (metricWeight 28 i.val : ℂ) * _ * (∑ j, ((1 : Matrix (Fin 29) (Fin 29) ℚ) i j : ℂ) * _) at hinner
    have hS0 : evalC w2_real (quadFormDiag u0Re u0Im u0Re u0Im diagId29) = (S0_real : ℂ) := by
      unfold S0_real norm0Z4
      generalize (quadFormDiag u0Re u0Im u0Re u0Im diagId29) = q0 at h0im ⊢
      apply Complex.ext <;> simp [evalC, h0im]
    have hinnerEq : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))
        (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i))) = (N0_real : ℂ) := by
      apply mul_left_cancel_A2
      rw [hinner, ← hq, hS0]
      unfold N0_real
      have hre : S0_real = (A_q : ℝ) ^ 2 * (S0_real / (A_q : ℝ) ^ 2) := by
        generalize S0_real = S; exact (mul_div_cancel₀ S hA2ne).symm
      exact_mod_cast hre
    unfold v0_code
    rw [innerC_smul_left, innerC_smul_right, hinnerEq]
    have hpos : (0 : ℝ) < N0_real := N0_real_pos
    have hre1 : ((Real.sqrt N0_real)⁻¹ : ℝ) * (((Real.sqrt N0_real)⁻¹ : ℝ) * N0_real) = 1 := by
      generalize N0_real = N at hpos ⊢
      calc ((Real.sqrt N)⁻¹ : ℝ) * (((Real.sqrt N)⁻¹ : ℝ) * N)
          = ((Real.sqrt N)⁻¹ : ℝ) * ((Real.sqrt N)⁻¹ : ℝ) * N := by ring
        _ = 1 := inv_sqrt_sq_mul N hpos
    exact_mod_cast hre1
  · have h := checkNormAndOrtho_true
    unfold checkNormAndOrtho at h
    simp only [Bool.and_eq_true] at h
    have h1im := evalR_eq_of_z4Eq w2_real _ _ h.1.1.1.1.1.1.1.2
    rw [evalR_zero] at h1im
    have h1re := evalR_eq_of_z4Eq w2_real _ _ h.1.1.1.1.1.1.2
    rw [evalR_scale] at h1re
    have hinner := innerC_diagD_sphTensor 28 0 0
      (fun i => evalC w2_real (u1Re i, u1Im i))
      (fun i => evalC w2_real (u1Re i, u1Im i))
    change innerC _ (mulVecC (1 : Matrix (Fin 29) (Fin 29) ℂ) _) = _ at hinner
    rw [hmv1] at hinner
    have hq := evalC_quadFormDiag u1Re u1Im u1Re u1Im diagId29 1 diagId29_cast
    change _ = ∑ i : Fin 29, (metricWeight 28 i.val : ℂ) * _ * (∑ j, ((1 : Matrix (Fin 29) (Fin 29) ℚ) i j : ℂ) * _) at hinner
    have hS1 : evalC w2_real (quadFormDiag u1Re u1Im u1Re u1Im diagId29) = ((3 * S0_real : ℝ) : ℂ) := by
      unfold S0_real norm0Z4
      generalize (quadFormDiag u1Re u1Im u1Re u1Im diagId29) = q1 at h1im h1re ⊢
      generalize (quadFormDiag u0Re u0Im u0Re u0Im diagId29) = q0 at h1re ⊢
      apply Complex.ext
      · simp only [evalC, Complex.ofReal_re, ← h1re]; norm_num
      · simp [evalC, h1im]
    have hinnerEq : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)))
        (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i))) = ((3 * N0_real : ℝ) : ℂ) := by
      apply mul_left_cancel_A2
      rw [hinner, ← hq, hS1]
      unfold N0_real
      have hre : 3 * S0_real = (A_q : ℝ) ^ 2 * (3 * (S0_real / (A_q : ℝ) ^ 2)) := by
        generalize S0_real = S
        calc 3 * S = 3 * ((A_q : ℝ) ^ 2 * (S / (A_q : ℝ) ^ 2)) := by rw [mul_div_cancel₀ S hA2ne]
          _ = (A_q : ℝ) ^ 2 * (3 * (S / (A_q : ℝ) ^ 2)) := by ring
      exact_mod_cast hre
    unfold v1_code
    rw [innerC_smul_left, innerC_smul_right, hinnerEq]
    have hpos : (0 : ℝ) < N0_real := N0_real_pos
    have hre1 : ((Real.sqrt (3 * N0_real))⁻¹ : ℝ) * (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) * (3 * N0_real)) = 1 := by
      generalize N0_real = N at hpos ⊢
      calc ((Real.sqrt (3 * N))⁻¹ : ℝ) * (((Real.sqrt (3 * N))⁻¹ : ℝ) * (3 * N))
          = ((Real.sqrt (3 * N))⁻¹ : ℝ) * ((Real.sqrt (3 * N))⁻¹ : ℝ) * (3 * N) := by ring
        _ = 1 := inv_sqrt_sq_mul (3 * N) (by linarith)
    exact_mod_cast hre1
  · have h := checkNormAndOrtho_true
    unfold checkNormAndOrtho at h
    simp only [Bool.and_eq_true] at h
    have hov1 := evalR_eq_of_z4Eq w2_real _ _ h.1.1.1.1.1.2
    have hov2 := evalR_eq_of_z4Eq w2_real _ _ h.1.1.1.1.2
    rw [evalR_zero] at hov1 hov2
    have hinner := innerC_diagD_sphTensor 28 0 0
      (fun i => evalC w2_real (u0Re i, u0Im i))
      (fun i => evalC w2_real (u1Re i, u1Im i))
    change innerC _ (mulVecC (1 : Matrix (Fin 29) (Fin 29) ℂ) _) = _ at hinner
    rw [hmv1] at hinner
    have hq := evalC_quadFormDiag u0Re u0Im u1Re u1Im diagId29 1 diagId29_cast
    change _ = ∑ i : Fin 29, (metricWeight 28 i.val : ℂ) * _ * (∑ j, ((1 : Matrix (Fin 29) (Fin 29) ℚ) i j : ℂ) * _) at hinner
    have hz : evalC w2_real (quadFormDiag u0Re u0Im u1Re u1Im diagId29) = 0 :=
      evalC_eq_zero_of_parts hov1 hov2
    have hinner0 : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))
        (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i))) = 0 := by
      apply mul_left_cancel_A2
      rw [hinner, ← hq, hz, mul_zero]
    unfold v0_code v1_code
    rw [innerC_smul_left, innerC_smul_right, hinner0, mul_zero, mul_zero]
  · intro L hL s hs
    have hall := checkAllKL_true
    unfold checkAllKL at hall
    simp only [List.all_eq_true, List.mem_range] at hall
    have hLs := hall L hL s (by omega)
    unfold checkKLSingle at hLs
    simp only [Bool.and_eq_true] at hLs
    obtain ⟨⟨⟨⟨⟨hd1, hd2⟩, ho01_1⟩, ho01_2⟩, ho10_1⟩, ho10_2⟩ := hLs
    have hd1R := evalR_eq_of_z4Eq w2_real _ _ hd1
    have hd2R := evalR_eq_of_z4Eq w2_real _ _ hd2
    rw [evalR_scale] at hd1R hd2R
    have hd1R' : (3 : ℝ) * evalR w2_real (quadFormDiag u0Re u0Im u0Re u0Im (sphTensorDiag28 L s)).1 =
        evalR w2_real (quadFormDiag u1Re u1Im u1Re u1Im (sphTensorDiag28 L s)).1 := by
      simpa using hd1R
    have hd2R' : (3 : ℝ) * evalR w2_real (quadFormDiag u0Re u0Im u0Re u0Im (sphTensorDiag28 L s)).2 =
        evalR w2_real (quadFormDiag u1Re u1Im u1Re u1Im (sphTensorDiag28 L s)).2 := by
      simpa using hd2R
    have ho01_1R := evalR_eq_of_z4Eq w2_real _ _ ho01_1
    have ho01_2R := evalR_eq_of_z4Eq w2_real _ _ ho01_2
    have ho10_1R := evalR_eq_of_z4Eq w2_real _ _ ho10_1
    have ho10_2R := evalR_eq_of_z4Eq w2_real _ _ ho10_2
    rw [evalR_zero] at ho01_1R ho01_2R ho10_1R ho10_2R
    have hcast := sphTensorDiag28_cast L s
    have h00 := innerC_diagD_sphTensor 28 L s
      (fun i => evalC w2_real (u0Re i, u0Im i)) (fun i => evalC w2_real (u0Re i, u0Im i))
    have h11 := innerC_diagD_sphTensor 28 L s
      (fun i => evalC w2_real (u1Re i, u1Im i)) (fun i => evalC w2_real (u1Re i, u1Im i))
    have h01 := innerC_diagD_sphTensor 28 L s
      (fun i => evalC w2_real (u0Re i, u0Im i)) (fun i => evalC w2_real (u1Re i, u1Im i))
    have h10 := innerC_diagD_sphTensor 28 L s
      (fun i => evalC w2_real (u1Re i, u1Im i)) (fun i => evalC w2_real (u0Re i, u0Im i))
    have hq00 := evalC_quadFormDiag u0Re u0Im u0Re u0Im (sphTensorDiag28 L s) _ hcast
    have hq11 := evalC_quadFormDiag u1Re u1Im u1Re u1Im (sphTensorDiag28 L s) _ hcast
    have hq01 := evalC_quadFormDiag u0Re u0Im u1Re u1Im (sphTensorDiag28 L s) _ hcast
    have hq10 := evalC_quadFormDiag u1Re u1Im u0Re u0Im (sphTensorDiag28 L s) _ hcast
    refine ⟨?_, ?_, ?_⟩
    · have hscaleQ : evalC w2_real (quadFormDiag u1Re u1Im u1Re u1Im (sphTensorDiag28 L s)) =
          (3 : ℂ) * evalC w2_real (quadFormDiag u0Re u0Im u0Re u0Im (sphTensorDiag28 L s)) :=
        evalC_eq_three_mul_of_parts hd1R' hd2R'
      have hratio : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)))
          (mulVecC (sphTensorOrth 28 L s) (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)))) =
          (3 : ℂ) * innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))
          (mulVecC (sphTensorOrth 28 L s) (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))) := by
        apply mul_left_cancel_A2
        rw [h11, ← hq11, hscaleQ, hq00, ← h00]
        ring
      unfold v0_code v1_code
      rw [mulVecC_smul, mulVecC_smul, innerC_smul_left, innerC_smul_right,
          innerC_smul_left, innerC_smul_right, hratio]
      have hc : (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) * (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) * (3 : ℂ) := by
        exact_mod_cast inv_sqrt_ratio_3 N0_real N0_real_pos
      generalize innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))
        (mulVecC (sphTensorOrth 28 L s) (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))) = z0
      generalize (((Real.sqrt N0_real)⁻¹ : ℝ) : ℂ) = a0 at hc ⊢
      generalize (((Real.sqrt (3 * N0_real))⁻¹ : ℝ) : ℂ) = a1 at hc ⊢
      calc a0 * (a0 * z0) = (a0 * a0) * z0 := by ring
        _ = (a1 * a1 * 3) * z0 := by rw [hc]
        _ = a1 * (a1 * (3 * z0)) := by ring
    · have hz : evalC w2_real (quadFormDiag u0Re u0Im u1Re u1Im (sphTensorDiag28 L s)) = 0 :=
        evalC_eq_zero_of_parts ho01_1R ho01_2R
      have hinner0 : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))
          (mulVecC (sphTensorOrth 28 L s) (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)))) = 0 := by
        apply mul_left_cancel_A2
        rw [h01, ← hq01, hz, mul_zero]
      unfold v0_code v1_code
      rw [mulVecC_smul, innerC_smul_left, innerC_smul_right, hinner0, mul_zero, mul_zero]
    · have hz : evalC w2_real (quadFormDiag u1Re u1Im u0Re u0Im (sphTensorDiag28 L s)) = 0 :=
        evalC_eq_zero_of_parts ho10_1R ho10_2R
      have hinner0 : innerC (mulVecC (diagD 28) (fun i => evalC w2_real (u1Re i, u1Im i)))
          (mulVecC (sphTensorOrth 28 L s) (mulVecC (diagD 28) (fun i => evalC w2_real (u0Re i, u0Im i)))) = 0 := by
        apply mul_left_cancel_A2
        rw [h10, ← hq10, hz, mul_zero]
      unfold v0_code v1_code
      rw [mulVecC_smul, innerC_smul_left, innerC_smul_right, hinner0, mul_zero, mul_zero]

/-- MAIN EXISTENCE THEOREM: There exists a permutation-invariant qubit code of length `n = 28` and distance `d = 6`! -/
theorem exists_pi_code_28_6 : ∃ v0 v1 : Fin 29 → ℂ, IsPICode 28 6 v0 v1 :=
  ⟨v0_code, v1_code, isPICode_28_6⟩

end PIQEC.Existence28
