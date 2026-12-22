import PIQEC.Basic
import PIQEC.QRep
import PIQEC.SDP3Core
import PIQEC.Existence28
import PIQEC.LocalErrors28
import PIQEC.PhysicalBridges
import PIQEC.DualLPCore
import PIQEC.DualLP
import PIQEC.DualLPFast
import PIQEC.DualLP8
import PIQEC.SDP3Def
import PIQEC.SDP3Dual
import PIQEC.SDP3Arith
import PIQEC.SDP3Check
import PIQEC.SDP3Verify
import PIQEC.SDP3_12_4
import PIQEC.SDP3_26_6

namespace PIQEC

/-- Combined pure-kernel 3-copy `SU(2)` SDP infeasibility for `d = 6, 1 ≤ n ≤ 26`. -/
theorem d6_sdp3_infeasible_le_26 (n : ℕ) (h1 : 1 ≤ n) (h26 : n ≤ 26) :
    ¬ PIQEC.SDP3Def.SDP3Feasible n 6 2 := by
  by_cases h25 : n ≤ 25
  · exact fun h =>
      PIQEC.DualLP.lp_infeasible_d6_le_25 n h1 h25 (PIQEC.SDP3Def.sdp3_implies_lp n 6 2 h)
  · have h26' : n = 26 := by omega
    subst h26'
    exact PIQEC.SDP3_26_6.sdp3_infeasible_26_6

/-- Combined pure-kernel 3-copy `SU(2)` SDP infeasibility for `d = 8, 1 ≤ n ≤ 42`
    (via the 42 kernel-verified exact rational 2-copy LP duals in `DualLP8`). -/
theorem d8_sdp3_infeasible_le_42 (n : ℕ) (h1 : 1 ≤ n) (h42 : n ≤ 42) :
    ¬ PIQEC.SDP3Def.SDP3Feasible n 8 2 :=
  fun h => PIQEC.DualLP8.lp_infeasible_d8_le_42 n h1 h42 (PIQEC.SDP3Def.sdp3_implies_lp n 8 2 h)

end PIQEC
