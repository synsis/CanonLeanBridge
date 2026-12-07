import WorldRecord_C1a_Data

namespace WorldRecordC1aCert

open WorldRecordC1a

set_option maxHeartbeats 0 in
theorem hCheckQ_4 : checkDigitsLeList ((((PCert * PCert) / b21Cert) % b20Cert) % b19Cert) p19Cert MCert = true := by
  decide +kernel

end WorldRecordC1aCert
