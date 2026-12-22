import PIQEC.SDP3_12_4_Global
import PIQEC.SDP3_12_4_S01

namespace PIQEC.SDP3_12_4

open PIQEC.SDP3Def PIQEC.SDP3Check PIQEC.SDP3Verify

def allWits : List SDP3J2Witness := SDP3_12_4_S01.wits

private lemma all_shards_ok : checkShard G 0 allWits = true := by
  exact SDP3_12_4_S01.shard_ok

/-- Pure-kernel 3-copy `SU(2)` SDP infeasibility theorem for `n = 12, d = 4, K = 2`.
    Verified via `decide +kernel` with ZERO `native_decide` and ZERO `sorry`. -/
theorem sdp3_infeasible_12_4 : ¬ SDP3Feasible 12 4 2 :=
  sdp3_infeasible_of_shards G allWits global_ok rfl all_shards_ok

end PIQEC.SDP3_12_4
