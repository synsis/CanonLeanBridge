import WorldRecord_C1b_Data

namespace WorldRecordC1bCert

open WorldRecordC1b

set_option maxHeartbeats 0 in
theorem hMirror : checkMirrorComp PCert QCert (powList BCert dCert) 0 (2 ^ dCert) NCert DCert = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hSum : sumDigitsList PCert (powList BCert dCert) = SCert := by
  decide +kernel

end WorldRecordC1bCert
