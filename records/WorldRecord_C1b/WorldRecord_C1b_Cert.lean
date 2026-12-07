import WorldRecord_C1b_PCheck
import WorldRecord_C1b_Chunk0
import WorldRecord_C1b_Chunk1
import WorldRecord_C1b_Chunk2
import WorldRecord_C1b_Chunk3
import WorldRecord_C1b_Chunk4
import WorldRecord_C1b_Chunk5
import WorldRecord_C1b_Chunk6
import WorldRecord_C1b_Chunk7

namespace WorldRecordC1bCert

open WorldRecordC1b

theorem hB_pos : 0 < BCert := by decide +kernel
theorem hN_pos : 0 < NCert := by decide +kernel
theorem hD_pos : 0 < DCert := by decide +kernel
theorem hN_le : NCert ≤ 2 ^ dCert := by decide +kernel
theorem hD_lt : DCert < BCert := by decide +kernel
theorem hT_lt : TCert < BCert := by decide +kernel
theorem hNoCarry : 2 ^ dCert * (DCert * DCert) < BCert := by decide +kernel
theorem hMass : 2 * SCert = NCert * DCert := by decide +kernel
theorem hden_pos : 0 < denCert := by decide +kernel
theorem hRatio : 2 * TCert * denCert ≤ numCert * (NCert * (DCert * DCert)) := by decide +kernel

private lemma b17_eq : b17Cert = BCert ^ (2 ^ 17) := rfl

private lemma b18_eq : b18Cert = BCert ^ (2 ^ 18) := by
  change b17Cert * b17Cert = BCert ^ (2 ^ 18)
  rw [b17_eq, ← pow_add, show 2 ^ 17 + 2 ^ 17 = 2 ^ 18 by decide]

private lemma b19_eq : b19Cert = BCert ^ (2 ^ 19) := by
  change b18Cert * b18Cert = BCert ^ (2 ^ 19)
  rw [b18_eq, ← pow_add, show 2 ^ 18 + 2 ^ 18 = 2 ^ 19 by decide]

private lemma powList_20_eq :
    powList BCert (dCert + 1) = b19Cert :: b18Cert :: b17Cert :: p17Cert := by
  change powList BCert 20 = _
  rw [powList_succ, powList_succ, powList_succ, b19_eq, b18_eq, b17_eq]
  rfl

theorem hCheckProd : checkDigitsLeList (PCert * QCert) (powList BCert (dCert + 1)) TCert = true := by
  rw [powList_20_eq]
  exact checkDigitsLeList_cons
    (checkDigitsLeList_cons
      (checkDigitsLeList_cons hCheckProd_0 hCheckProd_1)
      (checkDigitsLeList_cons hCheckProd_2 hCheckProd_3))
    (checkDigitsLeList_cons
      (checkDigitsLeList_cons hCheckProd_4 hCheckProd_5)
      (checkDigitsLeList_cons hCheckProd_6 hCheckProd_7))

/-- Exact rational world-record upper bound on `Constant1b.C1b`:
`C1b ≤ 2595489075605323708122200381462503 / 6814889626826961262446276432101376 = 0.380855629031484897643821...`
strictly improving `[Feng2026b]` (`0.380855629031502488214512...`) by `-1.759057e-14`
on an 8x smaller grid (`N = 301,056` vs `2,408,448`). -/
theorem c1b_world_record_exact :
    Constant1b.C1b ≤ (2595489075605323708122200381462503 : ℝ) / 6814889626826961262446276432101376 :=
  c1b_le_of_kronecker_cert hB_pos hN_pos hD_pos hN_le hD_lt hT_lt hNoCarry
    hMirror hCheckProd hSum hMass hden_pos hRatio

/-- Clean 18-decimal rounded-up world-record bound strictly below `[Feng2026b]` (`0.380855629031502489`). -/
theorem c1b_world_record_decimal :
    Constant1b.C1b ≤ 0.380855629031484898 := by
  refine c1b_world_record_exact.trans ?_
  norm_num

/-- Strict inequality beating `[Feng2026b]` (`28664718063427003272977060178822533352377 / 75264000000000000000000000000000000000000`). -/
theorem c1b_beats_feng2026b :
    Constant1b.C1b < (28664718063427003272977060178822533352377 : ℝ) / 75264000000000000000000000000000000000000 := by
  refine lt_of_le_of_lt c1b_world_record_exact ?_
  norm_num

end WorldRecordC1bCert

#print axioms WorldRecordC1bCert.c1b_world_record_exact
#print axioms WorldRecordC1bCert.c1b_world_record_decimal
#print axioms WorldRecordC1bCert.c1b_beats_feng2026b
