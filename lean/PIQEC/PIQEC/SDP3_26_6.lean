import PIQEC.SDP3_26_6_Global
import PIQEC.SDP3_26_6_S01
import PIQEC.SDP3_26_6_S02
import PIQEC.SDP3_26_6_S03
import PIQEC.SDP3_26_6_S04
import PIQEC.SDP3_26_6_S05
import PIQEC.SDP3_26_6_S06
import PIQEC.SDP3_26_6_S07
import PIQEC.SDP3_26_6_S08

namespace PIQEC.SDP3_26_6

open PIQEC.SDP3Def PIQEC.SDP3Check PIQEC.SDP3Verify

def allWits : List SDP3J2Witness := (((((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) ++ SDP3_26_6_S07.wits) ++ SDP3_26_6_S08.wits)

private lemma all_shards_ok : checkShard G 0 allWits = true := by
  unfold allWits
  have h1 : checkShard G 0 SDP3_26_6_S01.wits = true := SDP3_26_6_S01.shard_ok
  have h2 : checkShard G 0 (SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) = true :=
    checkShard_append G 0 SDP3_26_6_S01.wits SDP3_26_6_S02.wits h1 SDP3_26_6_S02.shard_ok
  have h3 : checkShard G 0 ((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) = true :=
    checkShard_append G 0 (SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) SDP3_26_6_S03.wits h2 SDP3_26_6_S03.shard_ok
  have h4 : checkShard G 0 (((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) = true :=
    checkShard_append G 0 ((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) SDP3_26_6_S04.wits h3 SDP3_26_6_S04.shard_ok
  have h5 : checkShard G 0 ((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) = true :=
    checkShard_append G 0 (((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) SDP3_26_6_S05.wits h4 SDP3_26_6_S05.shard_ok
  have h6 : checkShard G 0 (((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) = true :=
    checkShard_append G 0 ((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) SDP3_26_6_S06.wits h5 SDP3_26_6_S06.shard_ok
  have h7 : checkShard G 0 ((((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) ++ SDP3_26_6_S07.wits) = true :=
    checkShard_append G 0 (((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) SDP3_26_6_S07.wits h6 SDP3_26_6_S07.shard_ok
  have h8 : checkShard G 0 (((((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) ++ SDP3_26_6_S07.wits) ++ SDP3_26_6_S08.wits) = true :=
    checkShard_append G 0 ((((((SDP3_26_6_S01.wits ++ SDP3_26_6_S02.wits) ++ SDP3_26_6_S03.wits) ++ SDP3_26_6_S04.wits) ++ SDP3_26_6_S05.wits) ++ SDP3_26_6_S06.wits) ++ SDP3_26_6_S07.wits) SDP3_26_6_S08.wits h7 SDP3_26_6_S08.shard_ok
  exact h8

/-- Pure-kernel 3-copy `SU(2)` SDP infeasibility theorem for `n = 26, d = 6, K = 2`.
    Verified via `decide +kernel` with ZERO `native_decide` and ZERO `sorry`. -/
theorem sdp3_infeasible_26_6 : ¬ SDP3Feasible 26 6 2 :=
  sdp3_infeasible_of_shards G allWits global_ok rfl all_shards_ok

end PIQEC.SDP3_26_6
