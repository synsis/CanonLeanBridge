# ZariskiCancellation_DimOne — Certified Pure-Mathlib Proof

- **FormalConjectures target:** `FormalConjectures/Arxiv/2208.14736/ZariskiCancellation.lean`
- **Theorem proved (verbatim, unlinked `sorry`, `@[category research solved, AMS 13 14]`):**
  - `Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one` (`{k : Type*} [Field k] : IsCancellative k k[X]`)
- **Live open PRs check:** 0 conflicting open PRs on `google-deepmind/formal-conjectures` (`ZariskiCancellation`).
- **Toolchain & Dependencies:** Lean `v4.36.0` + pure Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, zero external proof libraries).
- **Kernel Verification:**
  - Command: `lake env lean -j 4 Bridge_ZariskiCancellation_DimOne.lean`
  - Result: **exit 0, 0 warnings, 0 errors, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`** (24s).
  - `#print axioms Arxiv.«2208.14736».zariski_cancellation_problem.variants.dim_one`:
    `[propext, Classical.choice, Quot.sound]`.

## Proof Summary (Characteristic-Free Abhyankar–Eakin–Heinzer 1972)
1. **UFD / Integral Closure & Nonconstancy:** From `e : k[X][X] ≃ₐ[k] B[X]`, show `B` is an integrally closed domain (via `UniqueFactorizationMonoid.instIsIntegrallyClosed` on `k[X][X] ≃ B[X]` and retraction `eval 0 : B[X] → B`) and `∃ b₀ : B, e.symm (C b₀) ∉ range (algebraMap k k[X][X])` (otherwise `B ≃ k` would make `k[X][X] ≃ k[X]` a PID, contradicting that `(C X, X)` is not principal).
2. **Kronecker Specialization & Pigeonhole Injectivity:** Specialize `X ↦ X^N` on `k[X][X]` (`N` exceeding inner degrees of `e.symm (C b₀)`) to get `ι : B →ₐ[k] k[X]` with `1 ≤ (ι b₀).natDegree`. Prove `ι` is injective by bounding the `k`-subspace of polynomials of coordinate degree `≤ 3Dm` (`finrank ≤ (3Dm+1)^2 < (m+1)^3`), obtaining an algebraic relation `F(b₀, c) = 0` for any `c ∈ ker ι \ {0}`, minimizing `V`-degree, and applying `ι`.
3. **Lüroth's Theorem over Arbitrary Field `k`:** Prove that any intermediate field `K : IntermediateField k (FractionRing k[X])` containing a nonconstant polynomial `g` is simple (`K = k(u)`) via `minpoly K X`, Gauss's lemma in `k[X][T]`, and the degree-tower inequality `[FractionRing k[X] : k(u)] ≤ [FractionRing k[X] : K]`.
4. **Möbius Degree-Reduction to Polynomial Generator:** Using homogeneous evaluation `homEval` and coprimality preservation, reduce `u = P / Q` to a polynomial generator `w ∈ k[X]` (`1 ≤ w.natDegree`, `K = k(w)`) such that `ι(B) ⊆ k[w]`.
5. **Integral Closure Conclusion:** Since `ι(b₀) ∈ k[w] \ k`, `w` is integral over `ι(B)`; integral closure of `B` forces `w ∈ ι(B)`, giving `ψ = aeval bW' : k[X] ≃ₐ[k] B`.
