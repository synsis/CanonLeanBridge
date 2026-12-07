import WorldRecord_C1b_Data

namespace WorldRecordC1bCert

open WorldRecordC1b

set_option maxHeartbeats 0 in
theorem hCheckProd_6 : checkDigitsLeList ((((PCert * QCert) / b19Cert) / b18Cert) % b17Cert) p17Cert TCert = true := by
  decide +kernel

end WorldRecordC1bCert
