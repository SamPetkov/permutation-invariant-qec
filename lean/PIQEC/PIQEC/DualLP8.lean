import PIQEC.DualLP8A
import PIQEC.DualLP8B
import PIQEC.DualLP8C
import PIQEC.DualLP8D
import PIQEC.DualLP8E
import PIQEC.DualLP8F
import Mathlib.Tactic.IntervalCases

/-!
# Exact Rational 2-Copy SU(2) LP Infeasibility Proofs for `d = 8, 1 ≤ n ≤ 42`

Combines all 42 kernel-verified exact rational Farkas LP dual certificates (`n = 1..42, d = 8`)
from `certs/lp_d8_n1_42_exact.json` into a single theorem `lp_infeasible_d8_le_42`.
-/

namespace PIQEC.DualLP8

open PIQEC.DualLP

theorem lp_infeasible_d8_le_42 (n : ℕ) (h1 : 1 ≤ n) (h42 : n ≤ 42) : ¬ LPFeasible n 8 2 := by
  interval_cases n
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n1
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n2
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n3
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n4
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n5
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n6
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n7
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n8
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n9
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n10
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n11
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n12
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n13
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n14
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n15
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n16
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n17
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n18
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n19
  · exact PIQEC.DualLP8A.lp_infeasible_d8_n20
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n21
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n22
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n23
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n24
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n25
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n26
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n27
  · exact PIQEC.DualLP8B.lp_infeasible_d8_n28
  · exact PIQEC.DualLP8C.lp_infeasible_d8_n29
  · exact PIQEC.DualLP8C.lp_infeasible_d8_n30
  · exact PIQEC.DualLP8C.lp_infeasible_d8_n31
  · exact PIQEC.DualLP8C.lp_infeasible_d8_n32
  · exact PIQEC.DualLP8C.lp_infeasible_d8_n33
  · exact PIQEC.DualLP8D.lp_infeasible_d8_n34
  · exact PIQEC.DualLP8D.lp_infeasible_d8_n35
  · exact PIQEC.DualLP8D.lp_infeasible_d8_n36
  · exact PIQEC.DualLP8D.lp_infeasible_d8_n37
  · exact PIQEC.DualLP8E.lp_infeasible_d8_n38
  · exact PIQEC.DualLP8E.lp_infeasible_d8_n39
  · exact PIQEC.DualLP8E.lp_infeasible_d8_n40
  · exact PIQEC.DualLP8F.lp_infeasible_d8_n41
  · exact PIQEC.DualLP8F.lp_infeasible_d8_n42

end PIQEC.DualLP8
