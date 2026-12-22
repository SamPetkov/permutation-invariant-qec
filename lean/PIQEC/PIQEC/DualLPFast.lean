import PIQEC.DualLPCore
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Fast Zero-GCD Exact Racah & Row-Batched 2-Copy SU(2) LP Checker (`DualLPFast`)

Proves the exact integer divisibility identities underlying Wigner `6j` Racah sums and triangle
coefficients:
  1. `exactDInv`: `s1! * s2! * s3! ∣ s4!`, so `exactD a2 b2 c2 = 1 / exactDInv a2 b2 c2`.
  2. `exactRacahInt`: every term `(t + 1)! / ((t-s1)!...(u3-t)!)` of the Racah sum is an exact
     natural number (`(t + 1)` times a 7-part multinomial coefficient), eliminating all `gcdFuel`
     calls inside `exactRacahSum`.
  3. `checkLPFarkasCertFast`: precomputes factorials `0! .. (2n+2)!` and the `(n+1) × (n+1)` table
     `lam2 n L J` once per certificate, accumulates stationarity row-by-row via `List.zipWith`, and
     proves `checkLPFarkasCertFast_sound : checkLPFarkasCertFast cert = true → ¬ LPFeasible cert.n cert.d cert.K`.
-/

namespace PIQEC.DualLPFast

open scoped BigOperators
open PIQEC.QRep PIQEC.DualLP

def factListAux : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc.reverse
  | k + 1, i, cur, acc => factListAux k (i + 1) (cur * (i + 1)) (cur :: acc)

def factList (m : ℕ) : List ℕ := factListAux (m + 1) 0 1 []

def getNat : List ℕ → ℕ → ℕ
  | [], _ => 1
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getNat xs k

def getQR : List QR → ℕ → QR
  | [], _ => qZero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getQR xs k

def getQRRow : List (List QR) → ℕ → List QR
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, k + 1 => getQRRow rs k

private lemma factListAux_eq (k i : ℕ) (acc : List ℕ) :
    factListAux k i i.factorial acc =
      acc.reverse ++ (List.range k).map (fun d => (i + d).factorial) := by
  induction k generalizing i acc with
  | zero => simp [factListAux]
  | succ k ih =>
    unfold factListAux
    have hmul : i.factorial * (i + 1) = (i + 1).factorial := by
      rw [Nat.factorial_succ, mul_comm]
    rw [hmul, ih (i + 1) (i.factorial :: acc)]
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 1
    refine List.map_congr_left fun d _ => ?_
    congr 1
    omega

lemma factList_eq (m : ℕ) :
    factList m = (List.range (m + 1)).map Nat.factorial := by
  unfold factList
  have h := factListAux_eq (m + 1) 0 []
  simp only [Nat.factorial_zero, List.reverse_nil, List.nil_append, Nat.zero_add] at h
  exact h

private lemma getNat_eq_getElem (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    getNat l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [getNat, List.getElem_cons_succ]
      exact ih k (by simpa using hk)

lemma getNat_factList (m k : ℕ) (hk : k ≤ m) :
    getNat (factList m) k = Nat.factorial k := by
  rw [factList_eq]
  have hlt : k < ((List.range (m + 1)).map Nat.factorial).length := by
    simp; omega
  rw [getNat_eq_getElem _ k hlt]
  simp

private lemma getQR_eq_getElem (l : List QR) (k : ℕ) (hk : k < l.length) :
    getQR l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [getQR, List.getElem_cons_succ]
      exact ih k (by simpa using hk)

private lemma getQRRow_eq_getElem (l : List (List QR)) (k : ℕ) (hk : k < l.length) :
    getQRRow l k = l[k] := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [getQRRow, List.getElem_cons_succ]
      exact ih k (by simpa using hk)

private lemma fact2_dvd (a b : ℕ) : a.factorial * b.factorial ∣ (a + b).factorial :=
  Nat.factorial_mul_factorial_dvd_factorial_add a b

private lemma fact3_dvd (a b c : ℕ) :
    a.factorial * b.factorial * c.factorial ∣ (a + b + c).factorial :=
  dvd_trans (Nat.mul_dvd_mul_right (fact2_dvd a b) _) (fact2_dvd (a + b) c)

private lemma fact7_dvd (a b c d e f g : ℕ) :
    a.factorial * b.factorial * c.factorial * d.factorial * e.factorial * f.factorial * g.factorial ∣
      (a + b + c + d + e + f + g).factorial := by
  have h1 := fact3_dvd a b c
  have h2 := dvd_trans (Nat.mul_dvd_mul_right h1 _) (fact2_dvd (a + b + c) d)
  have h3 := dvd_trans (Nat.mul_dvd_mul_right h2 _) (fact2_dvd (a + b + c + d) e)
  have h4 := dvd_trans (Nat.mul_dvd_mul_right h3 _) (fact2_dvd (a + b + c + d + e) f)
  exact dvd_trans (Nat.mul_dvd_mul_right h4 _) (fact2_dvd (a + b + c + d + e + f) g)

def exactDInv (fs : List ℕ) (a2 b2 c2 : ℕ) : ℕ :=
  let s1 := (a2 + b2 - c2) / 2
  let s2 := (a2 + c2 - b2) / 2
  let s3 := (b2 + c2 - a2) / 2
  let s4 := (a2 + b2 + c2) / 2 + 1
  getNat fs s4 / (getNat fs s1 * getNat fs s2 * getNat fs s3)

private lemma triOk_props (a2 b2 c2 : ℕ) (h : triOk a2 b2 c2 = true) :
    (a2 + b2 + c2) % 2 = 0 ∧
    (a2 + b2 - c2) / 2 + (a2 + c2 - b2) / 2 + (b2 + c2 - a2) / 2 = (a2 + b2 + c2) / 2 ∧
    c2 ≤ a2 + b2 ∧ b2 ≤ a2 + c2 ∧ a2 ≤ b2 + c2 := by
  unfold triOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨hpar, hdiff⟩, hsum⟩ := h
  have hle1 : c2 ≤ a2 + b2 := hsum
  have hle2 : b2 ≤ a2 + c2 := by
    by_cases hab : a2 ≥ b2
    · rw [if_pos hab, decide_eq_true_eq] at hdiff; omega
    · rw [if_neg hab, decide_eq_true_eq] at hdiff; omega
  have hle3 : a2 ≤ b2 + c2 := by
    by_cases hab : a2 ≥ b2
    · rw [if_pos hab, decide_eq_true_eq] at hdiff; omega
    · rw [if_neg hab, decide_eq_true_eq] at hdiff; omega
  have hp1 : (a2 + b2 - c2) % 2 = 0 := by omega
  have hp2 : (a2 + c2 - b2) % 2 = 0 := by omega
  have hp3 : (b2 + c2 - a2) % 2 = 0 := by omega
  refine ⟨hpar, ?_, hle1, hle2, hle3⟩
  omega

lemma exactDInv_spec (M a2 b2 c2 : ℕ) (ht : triOk a2 b2 c2 = true)
    (hM : (a2 + b2 + c2) / 2 + 1 ≤ M) :
    0 < exactDInv (factList M) a2 b2 c2 ∧
    (exactD a2 b2 c2).toReal = 1 / (exactDInv (factList M) a2 b2 c2 : ℝ) := by
  obtain ⟨hpar, hsum3, hle1, hle2, hle3⟩ := triOk_props a2 b2 c2 ht
  set s1 := (a2 + b2 - c2) / 2
  set s2 := (a2 + c2 - b2) / 2
  set s3 := (b2 + c2 - a2) / 2
  set s4 := (a2 + b2 + c2) / 2 + 1
  have hs1 : s1 ≤ M := by omega
  have hs2 : s2 ≤ M := by omega
  have hs3 : s3 ≤ M := by omega
  have hs4 : s4 ≤ M := hM
  have hinv_eq : exactDInv (factList M) a2 b2 c2 =
      s4.factorial / (s1.factorial * s2.factorial * s3.factorial) := by
    unfold exactDInv
    dsimp only
    rw [getNat_factList M s4 hs4, getNat_factList M s1 hs1,
        getNat_factList M s2 hs2, getNat_factList M s3 hs3]
  have hdvd1 : s1.factorial * s2.factorial * s3.factorial ∣ (s1 + s2 + s3).factorial :=
    fact3_dvd s1 s2 s3
  have hdvd2 : (s1 + s2 + s3).factorial ∣ s4.factorial := by
    have hs4' : s4 = (s1 + s2 + s3) + 1 := by omega
    rw [hs4', Nat.factorial_succ]
    exact dvd_mul_left _ _
  have hdvd : s1.factorial * s2.factorial * s3.factorial ∣ s4.factorial := dvd_trans hdvd1 hdvd2
  have hmul : exactDInv (factList M) a2 b2 c2 * (s1.factorial * s2.factorial * s3.factorial) =
      s4.factorial := by
    rw [hinv_eq]
    exact Nat.div_mul_cancel hdvd
  have hinv_pos : 0 < exactDInv (factList M) a2 b2 c2 := by
    by_contra h0
    have hz : exactDInv (factList M) a2 b2 c2 = 0 := by omega
    rw [hz, zero_mul] at hmul
    exact (Nat.ne_of_gt (Nat.factorial_pos s4)) hmul.symm
  refine ⟨hinv_pos, ?_⟩
  unfold exactD
  rw [if_pos ht]
  dsimp only
  rw [mkQR_toReal _ _ (Nat.factorial_pos s4)]
  have hmulR : (exactDInv (factList M) a2 b2 c2 : ℝ) *
      ((s1.factorial * s2.factorial * s3.factorial : ℕ) : ℝ) = (s4.factorial : ℝ) := by
    exact_mod_cast hmul
  have hpos1 : (0 : ℝ) < (exactDInv (factList M) a2 b2 c2 : ℝ) := Nat.cast_pos.mpr hinv_pos
  have hpos2 : (0 : ℝ) < (s4.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s4)
  rw [div_eq_div_iff (ne_of_gt hpos2) (ne_of_gt hpos1)]
  norm_cast
  linarith [hmulR]

def racahIntLoop (fs : List ℕ) (s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
    let t := tmin + k
    let num := getNat fs (t + 1)
    let den :=
      getNat fs (t - s1) * getNat fs (t - s2) * getNat fs (t - s3) * getNat fs (t - s4) *
      getNat fs (u1 - t) * getNat fs (u2 - t) * getNat fs (u3 - t)
    let term : ℤ := (num / den : ℕ)
    let acc2 := if t % 2 == 0 then acc + term else acc - term
    racahIntLoop fs s1 s2 s3 s4 u1 u2 u3 tmin k acc2

def exactRacahInt (fs : List ℕ) (a2 b2 c2 d2 e2 f2 : ℕ) : ℤ :=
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
    if tmin ≤ tmax then racahIntLoop fs s1 s2 s3 s4 u1 u2 u3 tmin (tmax - tmin + 1) 0 else 0
  else 0

private lemma racah_term_eq (M s1 s2 s3 s4 u1 u2 u3 t : ℕ)
    (hs1 : s1 ≤ t) (hs2 : s2 ≤ t) (hs3 : s3 ≤ t) (hs4 : s4 ≤ t)
    (hu1 : t ≤ u1) (hu2 : t ≤ u2) (hu3 : t ≤ u3)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3)
    (hM : t + 1 ≤ M) :
    (((getNat (factList M) (t + 1) /
      (getNat (factList M) (t - s1) * getNat (factList M) (t - s2) *
       getNat (factList M) (t - s3) * getNat (factList M) (t - s4) *
       getNat (factList M) (u1 - t) * getNat (factList M) (u2 - t) *
       getNat (factList M) (u3 - t)) : ℕ) : ℤ) : ℝ) =
      (mkQR ((Nat.factorial (t + 1) : ℕ) : ℤ)
        (Nat.factorial (t - s1) * Nat.factorial (t - s2) *
         Nat.factorial (t - s3) * Nat.factorial (t - s4) *
         Nat.factorial (u1 - t) * Nat.factorial (u2 - t) *
         Nat.factorial (u3 - t))).toReal := by
  have hsum_t : (t - s1) + (t - s2) + (t - s3) + (t - s4) + (u1 - t) + (u2 - t) + (u3 - t) = t := by
    omega
  rw [getNat_factList M (t + 1) hM,
      getNat_factList M (t - s1) (by omega), getNat_factList M (t - s2) (by omega),
      getNat_factList M (t - s3) (by omega), getNat_factList M (t - s4) (by omega),
      getNat_factList M (u1 - t) (by omega), getNat_factList M (u2 - t) (by omega),
      getNat_factList M (u3 - t) (by omega)]
  set d := Nat.factorial (t - s1) * Nat.factorial (t - s2) *
    Nat.factorial (t - s3) * Nat.factorial (t - s4) *
    Nat.factorial (u1 - t) * Nat.factorial (u2 - t) *
    Nat.factorial (u3 - t)
  have hd_pos : 0 < d := by
    refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_) ?_) ?_) ?_ <;>
      exact Nat.factorial_pos _
  have hdvd_t : d ∣ Nat.factorial t := by
    have h := fact7_dvd (t - s1) (t - s2) (t - s3) (t - s4) (u1 - t) (u2 - t) (u3 - t)
    rwa [hsum_t] at h
  have hdvd : d ∣ Nat.factorial (t + 1) := by
    rw [Nat.factorial_succ]
    exact dvd_trans hdvd_t (dvd_mul_left _ _)
  rw [mkQR_toReal _ _ hd_pos]
  have hmul : (Nat.factorial (t + 1) / d) * d = Nat.factorial (t + 1) := Nat.div_mul_cancel hdvd
  have hmulR : ((Nat.factorial (t + 1) / d : ℕ) : ℝ) * (d : ℝ) = (Nat.factorial (t + 1) : ℝ) := by
    exact_mod_cast hmul
  have hdR : (d : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hd_pos)
  push_cast
  exact (eq_div_iff hdR).mpr hmulR

private lemma racahIntLoop_add (fs : List ℕ) (s1 s2 s3 s4 u1 u2 u3 tmin : ℕ) :
    ∀ (m : ℕ) (a b : ℤ),
      racahIntLoop fs s1 s2 s3 s4 u1 u2 u3 tmin m (a + b) =
        a + racahIntLoop fs s1 s2 s3 s4 u1 u2 u3 tmin m b
  | 0, a, b => by simp [racahIntLoop]
  | m + 1, a, b => by
    unfold racahIntLoop
    dsimp only
    set term : ℤ := ((getNat fs (tmin + m + 1) /
      (getNat fs (tmin + m - s1) * getNat fs (tmin + m - s2) *
       getNat fs (tmin + m - s3) * getNat fs (tmin + m - s4) *
       getNat fs (u1 - (tmin + m)) * getNat fs (u2 - (tmin + m)) *
       getNat fs (u3 - (tmin + m))) : ℕ) : ℤ)
    by_cases hp : ((tmin + m) % 2 == 0) = true
    · simp only [hp, ↓reduceIte]
      have heq : a + b + term = a + (b + term) := by ring
      rw [heq]
      exact racahIntLoop_add fs s1 s2 s3 s4 u1 u2 u3 tmin m a (b + term)
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      have heq : a + b - term = a + (b - term) := by ring
      rw [heq]
      exact racahIntLoop_add fs s1 s2 s3 s4 u1 u2 u3 tmin m a (b - term)

private lemma racahIntLoop_toReal (M s1 s2 s3 s4 u1 u2 u3 tmin : ℕ)
    (hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3)
    (hmin : max (max s1 s2) (max s3 s4) = tmin)
    (k : ℕ) (hk_u1 : tmin + k ≤ u1 + 1) (hk_u2 : tmin + k ≤ u2 + 1) (hk_u3 : tmin + k ≤ u3 + 1)
    (hM : tmin + k ≤ M) :
    (racahIntLoop (factList M) s1 s2 s3 s4 u1 u2 u3 tmin k 0 : ℝ) =
      ((List.range k).foldl (fun acc dt =>
        let t := tmin + dt
        let num : ℤ := (Nat.factorial (t + 1) : ℤ)
        let den : ℕ :=
          Nat.factorial (t - s1) * Nat.factorial (t - s2) *
          Nat.factorial (t - s3) * Nat.factorial (t - s4) *
          Nat.factorial (u1 - t) * Nat.factorial (u2 - t) *
          Nat.factorial (u3 - t)
        let term := mkQR num den
        if t % 2 == 0 then qAdd acc term else qSub acc term) qZero).toReal := by
  induction k with
  | zero => simp [racahIntLoop, qZero_toReal]
  | succ k ih =>
    unfold racahIntLoop
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    set t := tmin + k
    have hterm := racah_term_eq M s1 s2 s3 s4 u1 u2 u3 t
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbal (by omega)
    have hih := ih (by omega) (by omega) (by omega) (by omega)
    set val : ℤ := ((getNat (factList M) (t + 1) /
      (getNat (factList M) (t - s1) * getNat (factList M) (t - s2) *
       getNat (factList M) (t - s3) * getNat (factList M) (t - s4) *
       getNat (factList M) (u1 - t) * getNat (factList M) (u2 - t) *
       getNat (factList M) (u3 - t)) : ℕ) : ℤ)
    by_cases hp : (t % 2 == 0) = true
    · simp only [hp, ↓reduceIte, zero_add, qAdd_toReal]
      have hsplit : val = val + 0 := (add_zero val).symm
      conv_lhs => rw [hsplit, racahIntLoop_add]
      rw [Int.cast_add, hih, hterm]
      ring
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, zero_sub, qSub_toReal]
      have hsplit : -val = (-val) + 0 := (add_zero (-val)).symm
      conv_lhs => rw [hsplit, racahIntLoop_add]
      rw [Int.cast_add, Int.cast_neg, hih, hterm]
      ring

lemma exactRacahInt_toReal (M a2 b2 c2 d2 e2 f2 : ℕ)
    (hM : (a2 + b2 + d2 + e2) / 2 + 1 ≤ M) :
    (exactRacahInt (factList M) a2 b2 c2 d2 e2 f2 : ℝ) =
      (exactRacahSum a2 b2 c2 d2 e2 f2).toReal := by
  unfold exactRacahInt exactRacahSum
  by_cases ht : (triOk a2 b2 c2 && triOk a2 e2 f2 && triOk d2 b2 f2 && triOk d2 e2 c2) = true
  · simp only [ht, ↓reduceIte]
    simp only [Bool.and_eq_true] at ht
    obtain ⟨⟨⟨ht1, ht2⟩, ht3⟩, ht4⟩ := ht
    have hp1 := (triOk_props a2 b2 c2 ht1).1
    have hp2 := (triOk_props a2 e2 f2 ht2).1
    have hp3 := (triOk_props d2 b2 f2 ht3).1
    have hp4 := (triOk_props d2 e2 c2 ht4).1
    set s1 := (a2 + b2 + c2) / 2
    set s2 := (a2 + e2 + f2) / 2
    set s3 := (d2 + b2 + f2) / 2
    set s4 := (d2 + e2 + c2) / 2
    set u1 := (a2 + b2 + d2 + e2) / 2
    set u2 := (b2 + c2 + e2 + f2) / 2
    set u3 := (c2 + a2 + f2 + d2) / 2
    set tmin := max (max s1 s2) (max s3 s4)
    set tmax := min u1 (min u2 u3)
    by_cases hle : tmin ≤ tmax
    · simp only [hle, ↓reduceIte]
      have hbal : s1 + s2 + s3 + s4 = u1 + u2 + u3 := by omega
      exact racahIntLoop_toReal M s1 s2 s3 s4 u1 u2 u3 tmin hbal rfl
        (tmax - tmin + 1) (by omega) (by omega) (by omega) (by omega)
    · simp [hle, qZero_toReal]
  · simp [ht, qZero_toReal]

def lam2Fast (fs : List ℕ) (n L J : ℕ) : QR :=
  let dJ := exactDInv fs n n (2 * J)
  let dL := exactDInv fs n n (2 * L)
  let rs := exactRacahInt fs n n (2 * J) n n (2 * L)
  let sgn : ℤ := if (n + J) % 2 == 0 then 1 else -1
  mkQR (sgn * ((2 * L + 1 : ℕ) : ℤ) * rs) (dJ * dL)

lemma lam2Fast_toReal (n L J : ℕ) (hL : L ≤ n) (hJ : J ≤ n) :
    (lam2Fast (factList (2 * n + 2)) n L J).toReal = (lam2 n L J).toReal := by
  have htJ : triOk n n (2 * J) = true := by
    simp only [triOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, ↓reduceIte]
    omega
  have htL : triOk n n (2 * L) = true := by
    simp only [triOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, le_refl, ↓reduceIte]
    omega
  obtain ⟨hdJ_pos, hdJ_eq⟩ := exactDInv_spec (2 * n + 2) n n (2 * J) htJ (by omega)
  obtain ⟨hdL_pos, hdL_eq⟩ := exactDInv_spec (2 * n + 2) n n (2 * L) htL (by omega)
  have hrs := exactRacahInt_toReal (2 * n + 2) n n (2 * J) n n (2 * L) (by omega)
  unfold lam2Fast lam2
  dsimp only
  rw [mkQR_toReal _ _ (Nat.mul_pos hdJ_pos hdL_pos)]
  rw [qMul_toReal, qMul_toReal, qMul_toReal, ofInt_toReal, hdJ_eq, hdL_eq, ← hrs]
  have h1 : (exactDInv (factList (2 * n + 2)) n n (2 * J) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hdJ_pos)
  have h2 : (exactDInv (factList (2 * n + 2)) n n (2 * L) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hdL_pos)
  push_cast
  field_simp [h1, h2]

/-- Precomputed `(n + 1) × (n + 1)` matrix `lamT[L][J] = lam2Fast n L J`. -/
def lamTable (n : ℕ) : List (List QR) :=
  let fs := factList (2 * n + 2)
  (List.range (n + 1)).map fun L =>
    (List.range (n + 1)).map fun J => lam2Fast fs n L J

lemma lamTable_toReal (n L J : ℕ) (hL : L ≤ n) (hJ : J ≤ n) :
    (getQR (getQRRow (lamTable n) L) J).toReal = (lam2 n L J).toReal := by
  unfold lamTable
  have hlen1 : L < ((List.range (n + 1)).map (fun L => (List.range (n + 1)).map fun J => lam2Fast (factList (2 * n + 2)) n L J)).length := by
    simp; omega
  rw [getQRRow_eq_getElem _ L hlen1]
  simp only [List.getElem_map, List.getElem_range]
  have hlen2 : J < ((List.range (n + 1)).map fun J => lam2Fast (factList (2 * n + 2)) n L J).length := by
    simp; omega
  rw [getQR_eq_getElem _ J hlen2]
  simp only [List.getElem_map, List.getElem_range]
  exact lam2Fast_toReal n L J hL hJ

/-- Row-wise accumulation helpers using `List.zipWith`. -/
def vecAddScaled (acc row : List QR) (s : QR) : List QR :=
  List.zipWith (fun a r => qAdd a (qMul s r)) acc row

def vecSubScaled (acc row : List QR) (s : QR) : List QR :=
  List.zipWith (fun a r => qSub a (qMul s r)) acc row

lemma vecAddScaled_len (acc row : List QR) (s : QR) (h : acc.length = row.length) :
    (vecAddScaled acc row s).length = acc.length := by
  simp [vecAddScaled, h]

lemma vecSubScaled_len (acc row : List QR) (s : QR) (h : acc.length = row.length) :
    (vecSubScaled acc row s).length = acc.length := by
  simp [vecSubScaled, h]

lemma getQR_vecAddScaled (acc row : List QR) (s : QR) (i : ℕ)
    (hi1 : i < acc.length) (hi2 : i < row.length) :
    (getQR (vecAddScaled acc row s) i).toReal =
      (getQR acc i).toReal + s.toReal * (getQR row i).toReal := by
  have hi : i < (vecAddScaled acc row s).length := by simp [vecAddScaled]; omega
  rw [getQR_eq_getElem _ i hi, getQR_eq_getElem acc i hi1, getQR_eq_getElem row i hi2]
  simp [vecAddScaled, qAdd_toReal, qMul_toReal]

lemma getQR_vecSubScaled (acc row : List QR) (s : QR) (i : ℕ)
    (hi1 : i < acc.length) (hi2 : i < row.length) :
    (getQR (vecSubScaled acc row s) i).toReal =
      (getQR acc i).toReal - s.toReal * (getQR row i).toReal := by
  have hi : i < (vecSubScaled acc row s).length := by simp [vecSubScaled]; omega
  rw [getQR_eq_getElem _ i hi, getQR_eq_getElem acc i hi1, getQR_eq_getElem row i hi2]
  simp [vecSubScaled, qSub_toReal, qMul_toReal]

/-- Computes row `J` of `shadowMat n J` in one pass over `lamT` using `List.zipWith`. -/
def shadowRowLoop (n J : ℕ) (lamT : List (List QR)) : ℕ → List QR → List QR
  | 0, acc => acc
  | L + 1, acc =>
    let rowL := getQRRow lamT L
    let lamLJ := getQR rowL J
    let invJL := qMul (mkQR ((2 * J + 1 : ℕ) : ℤ) (2 * L + 1)) lamLJ
    let sgnL := ofInt (if L % 2 == 0 then 1 else -1)
    let coeff := qMul invJL sgnL
    shadowRowLoop n J lamT L (vecAddScaled acc rowL coeff)

def shadowRowFast (n J : ℕ) (lamT : List (List QR)) : List QR :=
  shadowRowLoop n J lamT (n + 1) (List.replicate (n + 1) qZero)

private lemma shadowRowLoop_spec (n J : ℕ) (hJ : J ≤ n) :
    ∀ (k : ℕ) (_ : k ≤ n + 1) (acc : List QR) (_ : acc.length = n + 1),
      (shadowRowLoop n J (lamTable n) k acc).length = n + 1 ∧
      ∀ (Jp : ℕ) (_ : Jp ≤ n),
        (getQR (shadowRowLoop n J (lamTable n) k acc) Jp).toReal =
          (getQR acc Jp).toReal +
          ((List.range k).foldl (fun a L =>
            let sgnL := ofInt (if L % 2 == 0 then 1 else -1)
            qAdd a (qMul (qMul (invLam2 n J L) sgnL) (lam2 n L Jp))) qZero).toReal := by
  intro k
  induction k with
  | zero =>
    intro _ acc hlen
    exact ⟨hlen, fun Jp _ => by simp [shadowRowLoop, qZero_toReal]⟩
  | succ k ih =>
    intro hk acc hlen
    unfold shadowRowLoop
    dsimp only
    have hrowL_len : (getQRRow (lamTable n) k).length = n + 1 := by
      unfold lamTable
      have hlt : k < ((List.range (n + 1)).map (fun L => (List.range (n + 1)).map fun J => lam2Fast (factList (2 * n + 2)) n L J)).length := by
        simp; omega
      rw [getQRRow_eq_getElem _ k hlt]; simp
    have hacc'_len : (vecAddScaled acc (getQRRow (lamTable n) k)
        (qMul (qMul (mkQR ((2 * J + 1 : ℕ) : ℤ) (2 * k + 1)) (getQR (getQRRow (lamTable n) k) J))
          (ofInt (if k % 2 == 0 then 1 else -1)))).length = n + 1 := by
      rw [vecAddScaled_len _ _ _ (by omega), hlen]
    obtain ⟨hlen_out, hval_out⟩ := ih (by omega) _ hacc'_len
    refine ⟨hlen_out, fun Jp hJp => ?_⟩
    rw [hval_out Jp hJp]
    rw [getQR_vecAddScaled _ _ _ Jp (by omega) (by omega)]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [qAdd_toReal, qMul_toReal, qMul_toReal, qMul_toReal, qMul_toReal]
    rw [lamTable_toReal n k J (by omega) hJ, lamTable_toReal n k Jp (by omega) hJp]
    unfold invLam2
    rw [qMul_toReal]
    ring

lemma shadowRowFast_spec (n J : ℕ) (hJ : J ≤ n) :
    (shadowRowFast n J (lamTable n)).length = n + 1 ∧
    ∀ Jp : ℕ, Jp ≤ n → (getQR (shadowRowFast n J (lamTable n)) Jp).toReal = (shadowMat n J Jp).toReal := by
  obtain ⟨hlen, hval⟩ := shadowRowLoop_spec n J hJ (n + 1) (le_refl _) (List.replicate (n + 1) qZero) (by simp)
  refine ⟨hlen, fun Jp hJp => ?_⟩
  unfold shadowRowFast shadowMat
  rw [hval Jp hJp]
  have hrep : getQR (List.replicate (n + 1) qZero) Jp = qZero := by
    rw [getQR_eq_getElem _ Jp (by simp; omega)]
    simp
  rw [hrep, qZero_toReal, zero_add]

def lpEqRowFast (n d K : ℕ) (lamT : List (List QR)) : LPEqKind → Option (List QR × QR)
  | .sumP => some (List.replicate (n + 1) qOne, ofNat (K * K))
  | .sumSwapP => some ((List.range (n + 1)).map (swapSign n), ofNat K)
  | .kl L =>
    if L < d ∧ L ≤ n then
      let rowL := getQRRow lamT L
      let row := (List.range (n + 1)).zipWith
        (fun J x => qMul (qSub (qMul (ofNat K) (swapSign n J)) qOne) x) rowL
      some (row, qZero)
    else none

def lpGeRowFast (n d K : ℕ) (lamT : List (List QR)) : LPGeKind → Option (List QR × QR)
  | .p J =>
    if J ≤ n then some ((List.range (n + 1)).map (fun i => if i == J then qOne else qZero), qZero)
    else none
  | .q J =>
    if J ≤ n then some (shadowRowFast n J lamT, qZero)
    else none
  | .compP J =>
    if J ≤ n then
      some ((List.range (n + 1)).map (fun i => if i == J then qNeg qOne else qZero),
            mkQR ((K * (2 * J + 1) : ℕ) : ℤ) (n + 1))
    else none
  | .compQ J =>
    if J ≤ n then
      some ((shadowRowFast n J lamT).map qNeg, mkQR ((K * (2 * J + 1) : ℕ) : ℤ) (n + 1))
    else none
  | .comp2P J =>
    if J ≤ n then
      some ((List.range (n + 1)).map (fun i => if i == J then qOne else qZero),
            mkQR (((2 * J + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 2 * (K : ℤ))) (n + 1))
    else none
  | .comp2Q J =>
    if J ≤ n then
      some (shadowRowFast n J lamT,
            mkQR (((2 * J + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 2 * (K : ℤ))) (n + 1))
    else none
  | .A L =>
    if L ≤ n then some (getQRRow lamT L, qZero) else none
  | .BmA L =>
    if d ≤ L ∧ L ≤ n then
      let rowL := getQRRow lamT L
      let row := (List.range (n + 1)).zipWith
        (fun J x => qMul (qSub (qMul (ofNat K) (swapSign n J)) qOne) x) rowL
      some (row, qZero)
    else none

private lemma lamTable_row_len (n L : ℕ) (hL : L ≤ n) :
    (getQRRow (lamTable n) L).length = n + 1 := by
  unfold lamTable
  have hlt : L < ((List.range (n + 1)).map (fun L => (List.range (n + 1)).map fun J => lam2Fast (factList (2 * n + 2)) n L J)).length := by
    simp; omega
  rw [getQRRow_eq_getElem _ L hlt]; simp

lemma lpEqRowFast_spec (n d K : ℕ) (k : LPEqKind) :
    match lpEqRowFast n d K (lamTable n) k, lpEqConstraint n d K k with
    | some (rowF, rhsF), some (row, rhs) =>
      rowF.length = n + 1 ∧ rhsF = rhs ∧
      ∀ i : Fin (n + 1), (getQR rowF i.val).toReal = (row i).toReal
    | none, none => True
    | _, _ => False := by
  cases k with
  | sumP =>
    dsimp only [lpEqRowFast, lpEqConstraint]
    refine ⟨by simp, rfl, fun i => ?_⟩
    rw [getQR_eq_getElem _ i.val (by simp)]; simp
  | sumSwapP =>
    dsimp only [lpEqRowFast, lpEqConstraint]
    refine ⟨by simp, rfl, fun i => ?_⟩
    rw [getQR_eq_getElem _ i.val (by simp)]; simp
  | kl L =>
    dsimp only [lpEqRowFast, lpEqConstraint]
    by_cases h : L < d ∧ L ≤ n
    · rw [if_pos h, if_pos h]
      dsimp only
      have hlenL := lamTable_row_len n L h.2
      refine ⟨by simp [hlenL], rfl, fun i => ?_⟩
      have hi : i.val < ((List.range (n + 1)).zipWith
          (fun J x => qMul (qSub (qMul (ofNat K) (swapSign n J)) qOne) x)
          (getQRRow (lamTable n) L)).length := by simp [hlenL]
      rw [getQR_eq_getElem _ i.val hi]
      simp only [List.getElem_zipWith, List.getElem_range, qMul_toReal]
      congr 1
      have hget : (getQRRow (lamTable n) L)[i.val]'(by omega) = getQR (getQRRow (lamTable n) L) i.val :=
        (getQR_eq_getElem _ i.val (by omega)).symm
      rw [hget]
      exact lamTable_toReal n L i.val h.2 (Nat.le_of_lt_succ i.isLt)
    · rw [if_neg h, if_neg h]; trivial

lemma lpGeRowFast_spec (n d K : ℕ) (k : LPGeKind) :
    match lpGeRowFast n d K (lamTable n) k, lpGeConstraint n d K k with
    | some (rowF, cF), some (row, c) =>
      rowF.length = n + 1 ∧ cF = c ∧
      ∀ i : Fin (n + 1), (getQR rowF i.val).toReal = (row i).toReal
    | none, none => True
    | _, _ => False := by
  cases k with
  | p J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      refine ⟨by simp, rfl, fun i => ?_⟩
      rw [getQR_eq_getElem _ i.val (by simp)]; simp
    · rw [if_neg h, if_neg h]; trivial
  | q J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      obtain ⟨hlen, hval⟩ := shadowRowFast_spec n J h
      exact ⟨hlen, rfl, fun i => hval i.val (Nat.le_of_lt_succ i.isLt)⟩
    · rw [if_neg h, if_neg h]; trivial
  | compP J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      refine ⟨by simp, rfl, fun i => ?_⟩
      rw [getQR_eq_getElem _ i.val (by simp)]; simp
    · rw [if_neg h, if_neg h]; trivial
  | compQ J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      obtain ⟨hlen, hval⟩ := shadowRowFast_spec n J h
      refine ⟨by simp [hlen], rfl, fun i => ?_⟩
      rw [getQR_eq_getElem _ i.val (by simp [hlen])]
      simp only [List.getElem_map, qNeg_toReal]
      have hget : (shadowRowFast n J (lamTable n))[i.val]'(by omega) =
          getQR (shadowRowFast n J (lamTable n)) i.val :=
        (getQR_eq_getElem _ i.val (by omega)).symm
      rw [hget, hval i.val (Nat.le_of_lt_succ i.isLt)]
    · rw [if_neg h, if_neg h]; trivial
  | comp2P J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      refine ⟨by simp, rfl, fun i => ?_⟩
      rw [getQR_eq_getElem _ i.val (by simp)]; simp
    · rw [if_neg h, if_neg h]; trivial
  | comp2Q J =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : J ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      obtain ⟨hlen, hval⟩ := shadowRowFast_spec n J h
      exact ⟨hlen, rfl, fun i => hval i.val (Nat.le_of_lt_succ i.isLt)⟩
    · rw [if_neg h, if_neg h]; trivial
  | A L =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : L ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      exact ⟨lamTable_row_len n L h, rfl, fun i => lamTable_toReal n L i.val h (Nat.le_of_lt_succ i.isLt)⟩
    · rw [if_neg h, if_neg h]; trivial
  | BmA L =>
    dsimp only [lpGeRowFast, lpGeConstraint]
    by_cases h : d ≤ L ∧ L ≤ n
    · rw [if_pos h, if_pos h]; dsimp only
      have hlenL := lamTable_row_len n L h.2
      refine ⟨by simp [hlenL], rfl, fun i => ?_⟩
      have hi : i.val < ((List.range (n + 1)).zipWith
          (fun J x => qMul (qSub (qMul (ofNat K) (swapSign n J)) qOne) x)
          (getQRRow (lamTable n) L)).length := by simp [hlenL]
      rw [getQR_eq_getElem _ i.val hi]
      simp only [List.getElem_zipWith, List.getElem_range, qMul_toReal]
      congr 1
      have hget : (getQRRow (lamTable n) L)[i.val]'(by omega) = getQR (getQRRow (lamTable n) L) i.val :=
        (getQR_eq_getElem _ i.val (by omega)).symm
      rw [hget]
      exact lamTable_toReal n L i.val h.2 (Nat.le_of_lt_succ i.isLt)
    · rw [if_neg h, if_neg h]; trivial

def stepEqFast (n d K : ℕ) (lamT : List (List QR))
    (st : Bool × List QR × QR) (item : LPEqKind × QR) : Bool × List QR × QR :=
  if !st.1 then st
  else
    match lpEqRowFast n d K lamT item.1 with
    | some (row, rhs) => (true, vecSubScaled st.2.1 row item.2, qAdd st.2.2 (qMul item.2 rhs))
    | none => (false, st.2.1, st.2.2)

def stepGeFast (n d K : ℕ) (lamT : List (List QR))
    (st : Bool × List QR × QR) (item : LPGeKind × QR) : Bool × List QR × QR :=
  if !st.1 then st
  else if !qLe qZero item.2 then (false, st.2.1, st.2.2)
  else
    match lpGeRowFast n d K lamT item.1 with
    | some (row, c) => (true, vecAddScaled st.2.1 row item.2, qAdd st.2.2 (qMul item.2 c))
    | none => (false, st.2.1, st.2.2)

/-- Fast row-batched pure-kernel Farkas LP verifier (precomputes `lamTable` ONCE!). -/
def checkLPFarkasCertFast (cert : LPFarkasCert) : Bool :=
  let lamT := lamTable cert.n
  let stepU := cert.u.foldl (stepEqFast cert.n cert.d cert.K lamT) (true, List.replicate (cert.n + 1) qZero, qZero)
  let stepV := cert.v.foldl (stepGeFast cert.n cert.d cert.K lamT) stepU
  stepV.1 && stepV.2.1.all (fun x => qEq x qZero) && qLt stepV.2.2 qZero

private lemma foldU_false (n d K : ℕ) (lamT : List (List QR)) :
    ∀ (l : List (LPEqKind × QR)) (s : Bool × List QR × QR),
      s.1 = false → (l.foldl (stepEqFast n d K lamT) s).1 = false
  | [], _, hs => hs
  | hd :: tl, s, hs => by
    rw [List.foldl_cons]
    have hstep : stepEqFast n d K lamT s hd = s := by simp [stepEqFast, hs]
    rw [hstep]
    exact foldU_false n d K lamT tl s hs

private lemma foldV_false (n d K : ℕ) (lamT : List (List QR)) :
    ∀ (l : List (LPGeKind × QR)) (s : Bool × List QR × QR),
      s.1 = false → (l.foldl (stepGeFast n d K lamT) s).1 = false
  | [], _, hs => hs
  | hd :: tl, s, hs => by
    rw [List.foldl_cons]
    have hstep : stepGeFast n d K lamT s hd = s := by simp [stepGeFast, hs]
    rw [hstep]
    exact foldV_false n d K lamT tl s hs

private lemma foldU_sound (n d K : ℕ) (p : Fin (n + 1) → ℝ)
    (hpEq : ∀ k row rhs, lpEqConstraint n d K k = some (row, rhs) →
      (∑ i : Fin (n + 1), (row i).toReal * p i) = rhs.toReal) :
    ∀ (l : List (LPEqKind × QR)) (st : Bool × List QR × QR),
      st.2.1.length = n + 1 →
      (l.foldl (stepEqFast n d K (lamTable n)) st).1 = true →
      (l.foldl (stepEqFast n d K (lamTable n)) st).2.1.length = n + 1 ∧
      (l.foldl (stepEqFast n d K (lamTable n)) st).2.2.toReal +
        (∑ i : Fin (n + 1), (getQR (l.foldl (stepEqFast n d K (lamTable n)) st).2.1 i.val).toReal * p i) =
        st.2.2.toReal + (∑ i : Fin (n + 1), (getQR st.2.1 i.val).toReal * p i) := by
  intro l
  induction l with
  | nil =>
    intro st hlen _
    exact ⟨hlen, rfl⟩
  | cons hd tl ih =>
    intro st hlen hok
    rcases hd with ⟨k, uval⟩
    rw [List.foldl_cons] at hok ⊢
    by_cases hst : st.1 = true
    · have hsp := lpEqRowFast_spec n d K k
      cases hf : lpEqRowFast n d K (lamTable n) k with
      | none =>
        have hstep : stepEqFast n d K (lamTable n) st (k, uval) = (false, st.2.1, st.2.2) := by
          simp [stepEqFast, hst, hf]
        rw [hstep, foldU_false n d K (lamTable n) tl _ rfl] at hok
        cases hok
      | some rcF =>
        rcases rcF with ⟨rowF, rhsF⟩
        have hstep : stepEqFast n d K (lamTable n) st (k, uval) =
            (true, vecSubScaled st.2.1 rowF uval, qAdd st.2.2 (qMul uval rhsF)) := by
          simp [stepEqFast, hst, hf]
        rw [hstep] at hok ⊢
        simp only [hf] at hsp
        cases hc : lpEqConstraint n d K k with
        | none => simp [hc] at hsp
        | some rc =>
          rcases rc with ⟨row, rhs⟩
          simp only [hc] at hsp
          obtain ⟨hrowF_len, rfl, hrowF_eq⟩ := hsp
          have hlen' : (vecSubScaled st.2.1 rowF uval).length = n + 1 := by
            rw [vecSubScaled_len _ _ _ (by omega), hlen]
          obtain ⟨hlen_res, heq_res⟩ := ih _ hlen' hok
          refine ⟨hlen_res, ?_⟩
          rw [heq_res, qAdd_toReal, qMul_toReal]
          have hsum_sub :
              (∑ i : Fin (n + 1), (getQR (vecSubScaled st.2.1 rowF uval) i.val).toReal * p i) =
              (∑ i : Fin (n + 1), (getQR st.2.1 i.val).toReal * p i) -
              uval.toReal * (∑ i : Fin (n + 1), (row i).toReal * p i) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [getQR_vecSubScaled _ _ _ i.val (by omega) (by omega), hrowF_eq i]
            ring
          rw [hsum_sub, hpEq k row rhsF hc]
          ring
    · have hstf : st.1 = false := by cases h : st.1 <;> simp_all
      have hstep : stepEqFast n d K (lamTable n) st (k, uval) = st := by simp [stepEqFast, hstf]
      rw [hstep, foldU_false n d K (lamTable n) tl st hstf] at hok
      cases hok

private lemma foldV_sound (n d K : ℕ) (p : Fin (n + 1) → ℝ)
    (hpGe : ∀ k row c, lpGeConstraint n d K k = some (row, c) →
      0 ≤ (∑ i : Fin (n + 1), (row i).toReal * p i) + c.toReal) :
    ∀ (l : List (LPGeKind × QR)) (st : Bool × List QR × QR),
      st.2.1.length = n + 1 →
      (l.foldl (stepGeFast n d K (lamTable n)) st).1 = true →
      (l.foldl (stepGeFast n d K (lamTable n)) st).2.1.length = n + 1 ∧
      st.2.2.toReal + (∑ i : Fin (n + 1), (getQR st.2.1 i.val).toReal * p i) ≤
        (l.foldl (stepGeFast n d K (lamTable n)) st).2.2.toReal +
          (∑ i : Fin (n + 1), (getQR (l.foldl (stepGeFast n d K (lamTable n)) st).2.1 i.val).toReal * p i) ∧
      st.1 = true := by
  intro l
  induction l with
  | nil =>
    intro st hlen hok
    exact ⟨hlen, le_refl _, hok⟩
  | cons hd tl ih =>
    intro st hlen hok
    rcases hd with ⟨k, vval⟩
    rw [List.foldl_cons] at hok ⊢
    by_cases hst : st.1 = true
    · by_cases hv : qLe qZero vval = true
      · have hsp := lpGeRowFast_spec n d K k
        cases hf : lpGeRowFast n d K (lamTable n) k with
        | none =>
          have hstep : stepGeFast n d K (lamTable n) st (k, vval) = (false, st.2.1, st.2.2) := by
            simp [stepGeFast, hst, hv, hf]
          rw [hstep, foldV_false n d K (lamTable n) tl _ rfl] at hok
          cases hok
        | some rcF =>
          rcases rcF with ⟨rowF, cF⟩
          have hstep : stepGeFast n d K (lamTable n) st (k, vval) =
              (true, vecAddScaled st.2.1 rowF vval, qAdd st.2.2 (qMul vval cF)) := by
            simp [stepGeFast, hst, hv, hf]
          rw [hstep] at hok ⊢
          simp only [hf] at hsp
          cases hc : lpGeConstraint n d K k with
          | none => simp [hc] at hsp
          | some rc =>
            rcases rc with ⟨row, c⟩
            simp only [hc] at hsp
            obtain ⟨hrowF_len, rfl, hrowF_eq⟩ := hsp
            have hlen' : (vecAddScaled st.2.1 rowF vval).length = n + 1 := by
              rw [vecAddScaled_len _ _ _ (by omega), hlen]
            obtain ⟨hlen_res, hle_res, _⟩ := ih _ hlen' hok
            refine ⟨hlen_res, ?_, hst⟩
            have hv_nn : (0 : ℝ) ≤ vval.toReal := by
              have := qLe_sound _ _ hv; rwa [qZero_toReal] at this
            have hterm_nn : 0 ≤ vval.toReal * ((∑ i : Fin (n + 1), (row i).toReal * p i) + cF.toReal) :=
              mul_nonneg hv_nn (hpGe k row cF hc)
            have hsum_add :
                (∑ i : Fin (n + 1), (getQR (vecAddScaled st.2.1 rowF vval) i.val).toReal * p i) =
                (∑ i : Fin (n + 1), (getQR st.2.1 i.val).toReal * p i) +
                vval.toReal * (∑ i : Fin (n + 1), (row i).toReal * p i) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [getQR_vecAddScaled _ _ _ i.val (by omega) (by omega), hrowF_eq i]
              ring
            rw [qAdd_toReal, qMul_toReal, hsum_add] at hle_res
            linarith
      · have hvf : qLe qZero vval = false := by cases h : qLe qZero vval <;> simp_all
        have hstep : stepGeFast n d K (lamTable n) st (k, vval) = (false, st.2.1, st.2.2) := by
          simp [stepGeFast, hst, hvf]
        rw [hstep, foldV_false n d K (lamTable n) tl _ rfl] at hok
        cases hok
    · have hstf : st.1 = false := by cases h : st.1 <;> simp_all
      have hstep : stepGeFast n d K (lamTable n) st (k, vval) = st := by simp [stepGeFast, hstf]
      rw [hstep, foldV_false n d K (lamTable n) tl st hstf] at hok
      cases hok

private lemma foldU_len (n d K : ℕ) :
    ∀ (l : List (LPEqKind × QR)) (st : Bool × List QR × QR),
      st.2.1.length = n + 1 →
      (l.foldl (stepEqFast n d K (lamTable n)) st).2.1.length = n + 1
  | [], _, hl => hl
  | hd :: tl, st, hl => by
    rw [List.foldl_cons]
    apply foldU_len n d K tl
    by_cases h1 : st.1 = true
    · have hsp := lpEqRowFast_spec n d K hd.1
      cases hf : lpEqRowFast n d K (lamTable n) hd.1 with
      | none => simp [stepEqFast, h1, hf, hl]
      | some rcF =>
        rcases rcF with ⟨rowF, rhsF⟩
        simp only [hf] at hsp
        cases hc : lpEqConstraint n d K hd.1 with
        | none => simp [hc] at hsp
        | some rc =>
          simp only [hc] at hsp
          simp only [stepEqFast, h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hf]
          rw [vecSubScaled_len _ _ _ (by omega), hl]
    · have h1f : st.1 = false := by cases h : st.1 <;> simp_all
      simp [stepEqFast, h1f, hl]

/-- Soundness of the fast row-batched verifier against the exact `LPFeasible` predicate. -/
theorem checkLPFarkasCertFast_sound (cert : LPFarkasCert) (h : checkLPFarkasCertFast cert = true) :
    ¬ LPFeasible cert.n cert.d cert.K := by
  intro ⟨p, hpEq, hpGe⟩
  unfold checkLPFarkasCertFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hokV, hstat0⟩, hobjNeg⟩ := h
  set stepU := cert.u.foldl (stepEqFast cert.n cert.d cert.K (lamTable cert.n))
    (true, List.replicate (cert.n + 1) qZero, qZero)
  set stepV := cert.v.foldl (stepGeFast cert.n cert.d cert.K (lamTable cert.n)) stepU
  have hlenU : stepU.2.1.length = cert.n + 1 := foldU_len cert.n cert.d cert.K cert.u _ (by simp)
  obtain ⟨hlenV, hleV, hokU⟩ := foldV_sound cert.n cert.d cert.K p hpGe cert.v stepU hlenU hokV
  obtain ⟨_, heqU⟩ := foldU_sound cert.n cert.d cert.K p hpEq cert.u
    (true, List.replicate (cert.n + 1) qZero, qZero) (by simp) hokU
  have hinit0 : (qZero.toReal + ∑ i : Fin (cert.n + 1), (getQR (List.replicate (cert.n + 1) qZero) i.val).toReal * p i) = 0 := by
    rw [qZero_toReal, zero_add]
    apply Finset.sum_eq_zero
    intro i _
    have hrep : getQR (List.replicate (cert.n + 1) qZero) i.val = qZero := by
      rw [getQR_eq_getElem _ i.val (by simp)]; simp
    rw [hrep, qZero_toReal, zero_mul]
  have hstat_sum0 : (∑ i : Fin (cert.n + 1), (getQR stepV.2.1 i.val).toReal * p i) = 0 := by
    have hlenV' : stepV.2.1.length = cert.n + 1 := hlenV
    apply Finset.sum_eq_zero
    intro i _
    have hi_lt : i.val < stepV.2.1.length := by omega
    have hget : getQR stepV.2.1 i.val = stepV.2.1[i.val]'hi_lt :=
      getQR_eq_getElem stepV.2.1 i.val hi_lt
    have hmem : stepV.2.1[i.val]'hi_lt ∈ stepV.2.1 := List.getElem_mem hi_lt
    have hq := qEq_sound _ _ (hstat0 _ hmem)
    rw [hget, hq, qZero_toReal, zero_mul]
  have hobj_lt : stepV.2.2.toReal < 0 := by
    have := qLt_sound _ _ hobjNeg; rwa [qZero_toReal] at this
  linarith

end PIQEC.DualLPFast
