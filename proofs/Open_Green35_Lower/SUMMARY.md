# Proof of `Green35.green_35.lower` (`FormalConjectures/GreensOpenProblems/35.lean`)

- **Target**: `FormalConjectures/GreensOpenProblems/35.lean :: Green35.green_35.lower` (`@[category research open, question value]`)
- **NOVELTY_STATUS**: `UNRECORDED_SOLVED` (0 open PRs on `google-deepmind/formal-conjectures`; mathematically solved in the literature prior to this formalization)
- **Prior Literature Attribution**:
  - Ben Green (2001), *The number of squares and $B_h[g]$-sets*, Acta Arith. 100(4), 365–390: established $c(2) \ge \sqrt{4/7} \approx 0.755929$ (Problem 35 in Ben Green's Open Problems).
  - Greg Martin and Kevin O'Bryant (2007), *The Symmetric Subset Problem in Continuous Ramsey Theory* (`arXiv:math/0410004`), and Ethan Patrick White (2023), *An almost-tight $L^2$ autoconvolution inequality* (`arXiv:2210.16437`, proving $c(2)^2 > 0.574635728 > 400/699$), already improved the lower bound on $c(2)$ beyond $\sqrt{4/7}$ in the literature, though `google-deepmind/formal-conjectures` still tags `Green35.green_35.lower` as `@[category research open]` with 0 open PRs.
- **Our Formalization Method**:
  - Pure-Mathlib Lean `v4.36.0` proof with **zero `sorry`**, **zero `native_decide`**, **zero Bochner/Fourier transform imports**, and **zero large discrete arrays**.
  - Defines `green_35.lower.answer p := if p = 2 then ENNReal.ofReal (Real.sqrt (400 / 699)) else 0`, improving Green's $\sqrt{4/7} \approx 0.755929$ to $\sqrt{400/699} \approx 0.756470$ (since $400/699 = 0.572246\ldots > 4/7 = 0.571428\ldots$).
  - Uses an elementary closed-form 20-term orthogonal cosine dual certificate on $[-1, 1]$:
    $$\Phi(t) = 1 + \sum_{k=0}^{19} \frac{2}{\omega_k}\cos(\omega_k t), \qquad \omega_k = \frac{(4k+3)\pi}{2}.$$
  - **Key Steps**:
    1. **Measurable representative**: Replaces any `IsUnitIntervalDensity f` by a genuinely Borel-measurable $f' \ge 0$ supported on $[0, 1]$ with $f =^{\text{a.e.}} f'$ and $f \star f = f' \star f'$ everywhere.
    2. **Tonelli energy identity in $\mathbb{R}_{\ge 0}^\infty$**: $\int^-_s (\int^-_x F(x) F(s-x))^2 = \int^-_t (\int^-_u F(u+t) F(u))^2$, yielding $\|f \star f\|_2 = (\int^-_t (\operatorname{ofReal}(g(t)))^2)^{1/2}$ where $g(t) = \int_u f'(u+t) f'(u)$.
    3. **Trigonometric positivity**: For every $k$, $\int_{\mathbb{R}} g(t)\cos(\omega_k t)\,dt = (\int f'\cos)^2 + (\int f'\sin)^2 \ge 0$, hence $1 = \int g \le \int_{-1}^1 g(t)\Phi(t)\,dt$.
    4. **Cauchy–Schwarz on $(-1, 1]$**: $1 \le (\int_{-1}^1 g^2)(\int_{-1}^1 \Phi^2)$.
    5. **Exact orthogonality**: $\int_{-1}^1 \Phi(t)^2\,dt = 2 - \frac{16}{\pi^2}\sum_{k=0}^{19}\frac{1}{(4k+3)^2} \le \frac{699}{400}$ (using `Real.pi_lt_d4` and exact rational `norm_num`).
    6. Hence $\frac{400}{699} \le \int g^2$, so `ENNReal.ofReal (Real.sqrt (4 / 7)) < ENNReal.ofReal (Real.sqrt (400 / 699)) ≤ c 2`.
- **Verification**:
  - Lean toolchain: `leanprover/lean4:v4.36.0` (pure Mathlib `v4.36.0`, no `PaperLib`).
  - `lake env lean Bridge_Green35_Lower.lean`: exit code `0`, 0 errors, 0 warnings (~15s).
  - `#print axioms Green35.green_35.lower`: `[propext, Classical.choice, Quot.sound]`.
  - Independent `codex exec --sandbox read-only` (`gpt-6-astra`, xhigh) audit: **PASS** on mathematics & formalization (all 708 lines reviewed), **PASS** on proof integrity (0 `sorry`, 0 `native_decide`, 0 custom axioms, pure Mathlib `v4.36.0`), and all 3 formatting/packaging polish items (arrow-form `green_35.lower.answer : ℝ≥0∞ → ℝ≥0∞ := fun p ↦ ...`, `SUMMARY.md` citations, `lake-manifest.json` package name) applied and re-verified.
