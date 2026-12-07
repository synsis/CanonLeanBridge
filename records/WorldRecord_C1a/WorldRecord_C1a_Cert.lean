import WorldRecord_C1a_PCheck
import WorldRecord_C1a_Chunk0
import WorldRecord_C1a_Chunk1
import WorldRecord_C1a_Chunk2
import WorldRecord_C1a_Chunk3
import WorldRecord_C1a_Chunk4
import WorldRecord_C1a_Chunk5
import WorldRecord_C1a_Chunk6
import WorldRecord_C1a_Chunk7

namespace WorldRecordC1aCert

open WorldRecordC1a

theorem hB_pos : 0 < BCert := by decide +kernel
theorem hAmax_lt : AmaxCert < BCert := by decide +kernel
theorem hM_lt : MCert < BCert := by decide +kernel
theorem hNoCarry : 2 ^ dCert * (AmaxCert * AmaxCert) < BCert := by decide +kernel
theorem hS_pos : 0 < SCert := by decide +kernel
theorem hden_pos : 0 < denCert := by decide +kernel
theorem hRatio : 2 * 2 ^ dCert * MCert * denCert ≤ numCert * (SCert * SCert) := by decide +kernel

private lemma b19_eq : b19Cert = BCert ^ (2 ^ 19) := rfl

private lemma b20_eq : b20Cert = BCert ^ (2 ^ 20) := by
  change b19Cert * b19Cert = BCert ^ (2 ^ 20)
  rw [b19_eq, ← pow_add, show 2 ^ 19 + 2 ^ 19 = 2 ^ 20 by decide]

private lemma b21_eq : b21Cert = BCert ^ (2 ^ 21) := by
  change b20Cert * b20Cert = BCert ^ (2 ^ 21)
  rw [b20_eq, ← pow_add, show 2 ^ 20 + 2 ^ 20 = 2 ^ 21 by decide]

private lemma powList_22_eq :
    powList BCert (dCert + 1) = b21Cert :: b20Cert :: b19Cert :: p19Cert := by
  change powList BCert 22 = _
  rw [powList_succ, powList_succ, powList_succ, b21_eq, b20_eq, b19_eq]
  rfl

theorem hCheckQ : checkDigitsLeList (PCert * PCert) (powList BCert (dCert + 1)) MCert = true := by
  rw [powList_22_eq]
  exact checkDigitsLeList_cons
    (checkDigitsLeList_cons
      (checkDigitsLeList_cons hCheckQ_0 hCheckQ_1)
      (checkDigitsLeList_cons hCheckQ_2 hCheckQ_3))
    (checkDigitsLeList_cons
      (checkDigitsLeList_cons hCheckQ_4 hCheckQ_5)
      (checkDigitsLeList_cons hCheckQ_6 hCheckQ_7))

/-- Exact rational world-record upper bound on `Constant1a.C1a`:
`C1a ≤ 12102254681613519270721088066408448 / 8053862834085592906083711784163041 = 1.502664613357245790858...`
strictly improving `VH2026c` (`1.502664613363156909695...`) by `-5.9111e-12` and
the best prior Lean-verified bound `Kir2026` (`1.502664613439359822...`) by `-8.2114e-11`. -/
theorem c1a_world_record_exact :
    Constant1a.C1a ≤ (12102254681613519270721088066408448 : ℝ) / 8053862834085592906083711784163041 :=
  c1a_le_of_kronecker_cert hB_pos hAmax_lt hM_lt hNoCarry hCheckP hCheckQ hSum hS_pos hden_pos hRatio

/-- Clean 15-decimal rounded-up world-record bound strictly below `VH2026c` (`1.502664613363157`). -/
theorem c1a_world_record_decimal :
    Constant1a.C1a ≤ 1.502664613357246 := by
  refine c1a_world_record_exact.trans ?_
  norm_num

/-- Strict inequality beating `VH2026c` (`39104493905150013064544528629760 / 26023434342829914681000605772801`). -/
theorem c1a_beats_vh2026c :
    Constant1a.C1a < (39104493905150013064544528629760 : ℝ) / 26023434342829914681000605772801 := by
  refine lt_of_le_of_lt c1a_world_record_exact ?_
  norm_num

end WorldRecordC1aCert

#print axioms WorldRecordC1aCert.c1a_world_record_exact
#print axioms WorldRecordC1aCert.c1a_world_record_decimal
#print axioms WorldRecordC1aCert.c1a_beats_vh2026c
