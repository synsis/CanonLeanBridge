/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PaperLib.Order.BooleanAlgebra.BellSubalgebras

/-!
# Type-Equality Verification for `Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two`

Verifies kernel definitional equality between the discharged declarations in
`PaperLib.Order.BooleanAlgebra.BellSubalgebras` and the original `@[megatheorem]` /
`@[megatheorem_corollary]` signatures.
-/

namespace VerifyTypeEqBell

example :
    ∃ B : BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC B ∧ ¬ BooleanAlgebra.IsSigmaLinked 2 B :=
  Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two

example :
    ∃ B : ℕ → BooleanSubalgebra (Order.Ideal.finiteIdeal ℕ).BooleanQuotient,
      Order.PataraiaAntimatroidSikorski.IsBooleanCCC (B 1) ∧
        ¬ BooleanAlgebra.IsSigmaLinked 2 (B 1) ∧
        ∀ n : ℕ, 2 ≤ n →
          BooleanAlgebra.IsSigmaLinked n (B n) ∧ ¬ BooleanAlgebra.IsSigmaLinked (n + 1) (B n) :=
  Order.Ideal.bell_1983_subalgebra_sequence

#print axioms Order.Ideal.bell_1983_exists_ccc_not_isSigmaLinked_two
#print axioms Order.Ideal.bell_1983_subalgebra_sequence

end VerifyTypeEqBell
