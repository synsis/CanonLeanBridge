import WorldRecord_C1a_Data

namespace WorldRecordC1aCert

open WorldRecordC1a

set_option maxHeartbeats 0 in
theorem hCheckP : checkDigitsLeList PCert (powList BCert dCert) AmaxCert = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem hSum : sumDigitsList PCert (powList BCert dCert) = SCert := by
  decide +kernel

end WorldRecordC1aCert
