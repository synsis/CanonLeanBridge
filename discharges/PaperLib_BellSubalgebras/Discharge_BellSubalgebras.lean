/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperLib.Order.BooleanAlgebra.BellSubalgebras

/-!
# Verification Witness: Discharge of `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`

Confirms that `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two` and
`Order.Ideal.bell_1983_subalgebra_sequence` are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `megatheoremAx` dependencies.
-/

namespace DischargeBellSubalgebras

theorem bell_1983_ccc_not_isSigmaLinked_two_discharged :
    ∃ B : BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧ ¬ BooleanAlgebra.IsSigmaLinked 2 B :=
  Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two

theorem bell_1983_subalgebra_sequence_discharged :
    ∃ B : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC (B 1) ∧
        ¬ BooleanAlgebra.IsSigmaLinked 2 (B 1) ∧
        ∀ n : ℕ, 2 ≤ n →
          BooleanAlgebra.IsSigmaLinked n (B n) ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (B n) :=
  Order.Ideal.bell_1983_subalgebra_sequence

end DischargeBellSubalgebras
