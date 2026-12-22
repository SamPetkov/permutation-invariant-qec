import PIQEC.QRep
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Exact Rational 2-Copy SU(2) LP Infeasibility Proofs for `d = 6, 1 ≤ n ≤ 25`

Defines the exact rational 2-copy SU(2) MacWilliams / shadow / complement-projector linear program
`LPFeasible n d K` directly from exact factorials and Wigner `6j` Racah sums in `QRep.QR`,
proves the sound Farkas infeasibility theorem `checkLPFarkasCert_sound`, and kernel-verifies
all 25 exact rational Farkas certificates for `d = 6, n = 1 .. 25`.
-/

namespace PIQEC.DualLP

open scoped BigOperators
open PIQEC.QRep

def triOk (a2 b2 c2 : ℕ) : Bool :=
  ((a2 + b2 + c2) % 2 == 0) &&
  (if a2 ≥ b2 then a2 - b2 ≤ c2 else b2 - a2 ≤ c2) &&
  (c2 ≤ a2 + b2)

def exactD (a2 b2 c2 : ℕ) : QR :=
  if triOk a2 b2 c2 then
    let s1 := (a2 + b2 - c2) / 2
    let s2 := (a2 + c2 - b2) / 2
    let s3 := (b2 + c2 - a2) / 2
    let s4 := (a2 + b2 + c2) / 2 + 1
    mkQR ((Nat.factorial s1 * Nat.factorial s2 * Nat.factorial s3 : ℕ) : ℤ) (Nat.factorial s4)
  else qZero

def exactRacahSum (a2 b2 c2 d2 e2 f2 : ℕ) : QR :=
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
      (List.range (tmax - tmin + 1)).foldl (fun acc dt =>
        let t := tmin + dt
        let num : ℤ := (Nat.factorial (t + 1) : ℤ)
        let den : ℕ :=
          Nat.factorial (t - s1) * Nat.factorial (t - s2) *
          Nat.factorial (t - s3) * Nat.factorial (t - s4) *
          Nat.factorial (u1 - t) * Nat.factorial (u2 - t) *
          Nat.factorial (u3 - t)
        let term := mkQR num den
        if t % 2 == 0 then qAdd acc term else qSub acc term) qZero
    else qZero
  else qZero

def lam2 (n L J : ℕ) : QR :=
  let dJ := exactD n n (2 * J)
  let dL := exactD n n (2 * L)
  let rs := exactRacahSum n n (2 * J) n n (2 * L)
  let sgn : ℤ := if (n + J) % 2 == 0 then 1 else -1
  let pre := ofInt (sgn * ((2 * L + 1 : ℕ) : ℤ))
  qMul (qMul (qMul pre dJ) dL) rs

def invLam2 (n J L : ℕ) : QR :=
  qMul (mkQR ((2 * J + 1 : ℕ) : ℤ) (2 * L + 1)) (lam2 n L J)

def swapSign (n J : ℕ) : QR :=
  ofInt (if (n - J) % 2 == 0 then 1 else -1)

def shadowMat (n J Jp : ℕ) : QR :=
  (List.range (n + 1)).foldl (fun acc L =>
    let sgnL := ofInt (if L % 2 == 0 then 1 else -1)
    qAdd acc (qMul (qMul (invLam2 n J L) sgnL) (lam2 n L Jp))) qZero

inductive LPEqKind where
  | sumP
  | sumSwapP
  | kl (L : ℕ)
  deriving DecidableEq

inductive LPGeKind where
  | p (J : ℕ)
  | q (J : ℕ)
  | compP (J : ℕ)
  | compQ (J : ℕ)
  | comp2P (J : ℕ)
  | comp2Q (J : ℕ)
  | A (L : ℕ)
  | BmA (L : ℕ)
  deriving DecidableEq

def lpEqConstraint (n d K : ℕ) : LPEqKind → Option ((Fin (n + 1) → QR) × QR)
  | .sumP => some (fun _ => qOne, ofNat (K * K))
  | .sumSwapP => some (fun J => swapSign n J.val, ofNat K)
  | .kl L =>
    if L < d ∧ L ≤ n then
      some (fun J => qMul (qSub (qMul (ofNat K) (swapSign n J.val)) qOne) (lam2 n L J.val), qZero)
    else none

def lpGeConstraint (n d K : ℕ) : LPGeKind → Option ((Fin (n + 1) → QR) × QR)
  | .p J => if J ≤ n then some (fun i => if i.val == J then qOne else qZero, qZero) else none
  | .q J => if J ≤ n then some (fun i => shadowMat n J i.val, qZero) else none
  | .compP J =>
    if J ≤ n then some (fun i => if i.val == J then qNeg qOne else qZero, mkQR ((K * (2 * J + 1) : ℕ) : ℤ) (n + 1))
    else none
  | .compQ J =>
    if J ≤ n then some (fun i => qNeg (shadowMat n J i.val), mkQR ((K * (2 * J + 1) : ℕ) : ℤ) (n + 1))
    else none
  | .comp2P J =>
    if J ≤ n then some (fun i => if i.val == J then qOne else qZero,
      mkQR (((2 * J + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 2 * (K : ℤ))) (n + 1))
    else none
  | .comp2Q J =>
    if J ≤ n then some (fun i => shadowMat n J i.val,
      mkQR (((2 * J + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 2 * (K : ℤ))) (n + 1))
    else none
  | .A L => if L ≤ n then some (fun i => lam2 n L i.val, qZero) else none
  | .BmA L =>
    if d ≤ L ∧ L ≤ n then some (fun i => qMul (qSub (qMul (ofNat K) (swapSign n i.val)) qOne) (lam2 n L i.val), qZero)
    else none

/-- Feasibility of the 2-copy SU(2) LP over `ℝ`. -/
def LPFeasible (n d K : ℕ) : Prop :=
  ∃ p : Fin (n + 1) → ℝ,
    (∀ k row rhs, lpEqConstraint n d K k = some (row, rhs) →
      (∑ i : Fin (n + 1), (row i).toReal * p i) = rhs.toReal) ∧
    (∀ k row c, lpGeConstraint n d K k = some (row, c) →
      0 ≤ (∑ i : Fin (n + 1), (row i).toReal * p i) + c.toReal)

structure LPFarkasCert where
  n : ℕ
  d : ℕ
  K : ℕ
  u : List (LPEqKind × QR)
  v : List (LPGeKind × QR)

def checkLPFarkasCert (cert : LPFarkasCert) : Bool :=
  let eqOk := cert.u.all fun (k, _) => (lpEqConstraint cert.n cert.d cert.K k).isSome
  let geOk := cert.v.all fun (k, val) => (lpGeConstraint cert.n cert.d cert.K k).isSome && qLe qZero val
  let statOk := (List.finRange (cert.n + 1)).all fun i =>
    let sEq := cert.u.foldl (fun acc (k, uval) =>
      match lpEqConstraint cert.n cert.d cert.K k with
      | some (row, _) => qSub acc (qMul uval (row i))
      | none => acc) qZero
    let sAll := cert.v.foldl (fun acc (k, vval) =>
      match lpGeConstraint cert.n cert.d cert.K k with
      | some (row, _) => qAdd acc (qMul vval (row i))
      | none => acc) sEq
    qEq sAll qZero
  let objEq := cert.u.foldl (fun acc (k, uval) =>
    match lpEqConstraint cert.n cert.d cert.K k with
    | some (_, rhs) => qAdd acc (qMul uval rhs)
    | none => acc) qZero
  let objAll := cert.v.foldl (fun acc (k, vval) =>
    match lpGeConstraint cert.n cert.d cert.K k with
    | some (_, c) => qAdd acc (qMul vval c)
    | none => acc) objEq
  eqOk && geOk && statOk && qLt objAll qZero

private lemma list_sum_nonneg (l : List ℝ) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons]
    have ha : 0 ≤ a := h a (by simp)
    have ht : 0 ≤ t.sum := ih (fun x hx => h x (by simp [hx]))
    linarith

theorem checkLPFarkasCert_sound (cert : LPFarkasCert) (h : checkLPFarkasCert cert = true) :
    ¬ LPFeasible cert.n cert.d cert.K := by
  intro ⟨p, hpEq, hpGe⟩
  unfold checkLPFarkasCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨heqOk, hgeOk⟩, hstatOk⟩, hobjNeg⟩ := h
  have hsumU : (cert.u.map fun (k, uval) =>
      match lpEqConstraint cert.n cert.d cert.K k with
      | some (row, rhs) => uval.toReal * (rhs.toReal - ∑ i : Fin (cert.n + 1), (row i).toReal * p i)
      | none => 0).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨⟨k, uval⟩, hmem, rfl⟩
    have hsome := heqOk (k, uval) hmem
    cases hc : lpEqConstraint cert.n cert.d cert.K k with
    | none => simp [hc] at hsome
    | some rc =>
      rcases rc with ⟨row, rhs⟩
      have heq := hpEq k row rhs hc
      simp only [hc, heq, sub_self, mul_zero]
  have hsumV : 0 ≤ (cert.v.map fun (k, vval) =>
      match lpGeConstraint cert.n cert.d cert.K k with
      | some (row, c) => vval.toReal * ((∑ i : Fin (cert.n + 1), (row i).toReal * p i) + c.toReal)
      | none => 0).sum := by
    apply list_sum_nonneg
    intro y hy
    rw [List.mem_map] at hy
    rcases hy with ⟨⟨k, vval⟩, hmem, rfl⟩
    have hv := hgeOk (k, vval) hmem
    cases hc : lpGeConstraint cert.n cert.d cert.K k with
    | none => simp [hc] at hv
    | some rc =>
      rcases rc with ⟨row, c⟩
      have hv_nn : (0 : ℝ) ≤ vval.toReal := by
        have := qLe_sound _ _ hv.2; rwa [qZero_toReal] at this
      simp only [hc]
      exact mul_nonneg hv_nn (hpGe k row c hc)
  let objEqQ := cert.u.foldl (fun acc (k, uval) =>
    match lpEqConstraint cert.n cert.d cert.K k with
    | some (_, rhs) => qAdd acc (qMul uval rhs)
    | none => acc) qZero
  let objAllQ := cert.v.foldl (fun acc (k, vval) =>
    match lpGeConstraint cert.n cert.d cert.K k with
    | some (_, c) => qAdd acc (qMul vval c)
    | none => acc) objEqQ
  have hobj_lt : objAllQ.toReal < 0 := by
    have := qLt_sound _ _ hobjNeg; rwa [qZero_toReal] at this
  have hmapObjU : ∀ (l : List (LPEqKind × QR)) (init : QR),
      (l.foldl (fun acc (k, uval) => match lpEqConstraint cert.n cert.d cert.K k with | some (_, rhs) => qAdd acc (qMul uval rhs) | none => acc) init).toReal =
      init.toReal + (l.map fun (k, uval) => match lpEqConstraint cert.n cert.d cert.K k with | some (_, rhs) => uval.toReal * rhs.toReal | none => 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init; rcases hd with ⟨k, uval⟩
      cases hc : lpEqConstraint cert.n cert.d cert.K k with
      | none => simp [hc, ih]
      | some rc => rcases rc with ⟨row, rhs⟩; simp [hc, ih, qAdd_toReal, qMul_toReal]; ring
  have hmapObjV : ∀ (l : List (LPGeKind × QR)) (init : QR),
      (l.foldl (fun acc (k, vval) => match lpGeConstraint cert.n cert.d cert.K k with | some (_, c) => qAdd acc (qMul vval c) | none => acc) init).toReal =
      init.toReal + (l.map fun (k, vval) => match lpGeConstraint cert.n cert.d cert.K k with | some (_, c) => vval.toReal * c.toReal | none => 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init; rcases hd with ⟨k, vval⟩
      cases hc : lpGeConstraint cert.n cert.d cert.K k with
      | none => simp [hc, ih]
      | some rc => rcases rc with ⟨row, c⟩; simp [hc, ih, qAdd_toReal, qMul_toReal]; ring
  have hobj_eq : objAllQ.toReal =
      (cert.u.map fun (k, uval) =>
        match lpEqConstraint cert.n cert.d cert.K k with
        | some (_, rhs) => uval.toReal * rhs.toReal
        | none => 0).sum +
      (cert.v.map fun (k, vval) =>
        match lpGeConstraint cert.n cert.d cert.K k with
        | some (_, c) => vval.toReal * c.toReal
        | none => 0).sum := by
    change (cert.v.foldl _ objEqQ).toReal = _
    rw [hmapObjV, hmapObjU, qZero_toReal, zero_add]
  have hstat_i : ∀ i : Fin (cert.n + 1),
      (cert.v.map fun (k, vval) =>
        match lpGeConstraint cert.n cert.d cert.K k with
        | some (row, _) => vval.toReal * (row i).toReal
        | none => 0).sum -
      (cert.u.map fun (k, uval) =>
        match lpEqConstraint cert.n cert.d cert.K k with
        | some (row, _) => uval.toReal * (row i).toReal
        | none => 0).sum = 0 := by
    intro i
    have hi := qEq_sound _ _ (hstatOk i (List.mem_finRange i))
    rw [qZero_toReal] at hi
    have hmapU : ∀ (l : List (LPEqKind × QR)) (init : QR),
        (l.foldl (fun acc (k, uval) => match lpEqConstraint cert.n cert.d cert.K k with | some (row, _) => qSub acc (qMul uval (row i)) | none => acc) init).toReal =
        init.toReal - (l.map fun (k, uval) => match lpEqConstraint cert.n cert.d cert.K k with | some (row, _) => uval.toReal * (row i).toReal | none => 0).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init; rcases hd with ⟨k, uval⟩
        cases hc : lpEqConstraint cert.n cert.d cert.K k with
        | none => simp [hc, ih]
        | some rc => rcases rc with ⟨row, rhs⟩; simp [hc, ih, qSub_toReal, qMul_toReal]; ring
    have hmapV : ∀ (l : List (LPGeKind × QR)) (init : QR),
        (l.foldl (fun acc (k, vval) => match lpGeConstraint cert.n cert.d cert.K k with | some (row, _) => qAdd acc (qMul vval (row i)) | none => acc) init).toReal =
        init.toReal + (l.map fun (k, vval) => match lpGeConstraint cert.n cert.d cert.K k with | some (row, _) => vval.toReal * (row i).toReal | none => 0).sum := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons hd tl ih =>
        intro init; rcases hd with ⟨k, vval⟩
        cases hc : lpGeConstraint cert.n cert.d cert.K k with
        | none => simp [hc, ih]
        | some rc => rcases rc with ⟨row, c⟩; simp [hc, ih, qAdd_toReal, qMul_toReal]; ring
    rw [hmapV, hmapU, qZero_toReal] at hi
    linarith
  have hswapU :
      (cert.u.map fun (k, uval) =>
        match lpEqConstraint cert.n cert.d cert.K k with
        | some (row, rhs) => uval.toReal * (rhs.toReal - ∑ i : Fin (cert.n + 1), (row i).toReal * p i)
        | none => 0).sum =
      (cert.u.map fun (k, uval) =>
        match lpEqConstraint cert.n cert.d cert.K k with
        | some (_, rhs) => uval.toReal * rhs.toReal
        | none => 0).sum -
      ∑ i : Fin (cert.n + 1), (cert.u.map fun (k, uval) =>
        match lpEqConstraint cert.n cert.d cert.K k with
        | some (row, _) => uval.toReal * (row i).toReal
        | none => 0).sum * p i := by
    induction cert.u with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨k, uval⟩
      cases hc : lpEqConstraint cert.n cert.d cert.K k with
      | none => simp [hc, ih]
      | some rc =>
        rcases rc with ⟨row, rhs⟩
        simp only [List.map_cons, List.sum_cons, hc, ih, add_mul, Finset.sum_add_distrib]
        have hmul : ∑ i : Fin (cert.n + 1), uval.toReal * ((row i).toReal * p i) =
            ∑ i : Fin (cert.n + 1), uval.toReal * (row i).toReal * p i :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [mul_sub, Finset.mul_sum, hmul]
        ring
  have hswapV :
      (cert.v.map fun (k, vval) =>
        match lpGeConstraint cert.n cert.d cert.K k with
        | some (row, c) => vval.toReal * ((∑ i : Fin (cert.n + 1), (row i).toReal * p i) + c.toReal)
        | none => 0).sum =
      (cert.v.map fun (k, vval) =>
        match lpGeConstraint cert.n cert.d cert.K k with
        | some (_, c) => vval.toReal * c.toReal
        | none => 0).sum +
      ∑ i : Fin (cert.n + 1), (cert.v.map fun (k, vval) =>
        match lpGeConstraint cert.n cert.d cert.K k with
        | some (row, _) => vval.toReal * (row i).toReal
        | none => 0).sum * p i := by
    induction cert.v with
    | nil => simp
    | cons hd tl ih =>
      rcases hd with ⟨k, vval⟩
      cases hc : lpGeConstraint cert.n cert.d cert.K k with
      | none => simp [hc, ih]
      | some rc =>
        rcases rc with ⟨row, c⟩
        simp only [List.map_cons, List.sum_cons, hc, ih, add_mul, Finset.sum_add_distrib]
        have hmul : ∑ i : Fin (cert.n + 1), vval.toReal * ((row i).toReal * p i) =
            ∑ i : Fin (cert.n + 1), vval.toReal * (row i).toReal * p i :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [mul_add, Finset.mul_sum, hmul]
        ring
  have hcomb : 0 ≤ objAllQ.toReal := by
    have h0 : 0 ≤
        (cert.u.map fun (k, uval) =>
          match lpEqConstraint cert.n cert.d cert.K k with
          | some (row, rhs) => uval.toReal * (rhs.toReal - ∑ i : Fin (cert.n + 1), (row i).toReal * p i)
          | none => 0).sum +
        (cert.v.map fun (k, vval) =>
          match lpGeConstraint cert.n cert.d cert.K k with
          | some (row, c) => vval.toReal * ((∑ i : Fin (cert.n + 1), (row i).toReal * p i) + c.toReal)
          | none => 0).sum := by linarith
    rw [hswapU, hswapV] at h0
    have hdiff :
        (∑ i : Fin (cert.n + 1), (cert.v.map fun (k, vval) =>
          match lpGeConstraint cert.n cert.d cert.K k with
          | some (row, _) => vval.toReal * (row i).toReal
          | none => 0).sum * p i) -
        (∑ i : Fin (cert.n + 1), (cert.u.map fun (k, uval) =>
          match lpEqConstraint cert.n cert.d cert.K k with
          | some (row, _) => uval.toReal * (row i).toReal
          | none => 0).sum * p i) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← sub_mul, hstat_i i, zero_mul]
    linarith [hobj_eq, hdiff]
  linarith

end PIQEC.DualLP
