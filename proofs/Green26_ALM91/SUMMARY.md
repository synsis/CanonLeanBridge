# Green26_ALM91 (`FormalConjectures/GreensOpenProblems/26.lean`)

## Certified Target
- `Green26.green_26.variants.alm91` (`FormalConjectures/GreensOpenProblems/26.lean`, lines 73–81):
  ```lean
  theorem green_26.variants.alm91 :
      ∀ (p : ℕ) [Fact p.Prime],
        ∃ (k : ℕ → ℕ),
          ((fun n ↦ (k n : ℝ)) =O[atTop] fun n ↦ Real.log n) ∧
          ∀ᶠ n in atTop,
            ∀ A : Fin (k n) → Set (𝔽 p n), (∀ i, IsCube (A i)) →
            ∑ i, A i = univ
  ```
- Status: **100% pure Mathlib `v4.36.0`**, 0 `sorry`, 0 custom `axiom`, 0 `native_decide`, 0 `@[megatheorem]`, exit code `0`, ZERO warnings.
- Axioms (`#print axioms Green26.green_26.variants.alm91`): `[propext, Classical.choice, Quot.sound]`.
- Live PR audit (proxy vars unset): **0 open PRs** across `Green26`, `green_26`, `GreensOpenProblems/26`, `ALM91`, `alm91`, `StandardCube`.

## Proof Summary
- For $p = 2$, `StandardCube n = Set.univ`, so $k(n) = 1$ already covers $\mathbb{F}_2^n$.
- For an odd prime $p \ge 3$, let $\rho = \cos(\pi/p) \in (0, 1)$ and $\psi(a) = e^{2\pi i a/p}$. For any target $w \in \mathbb{F}_p^n$, Fourier inversion counts representations $w = \sum_{j=1}^k \varphi_j(\varepsilon_j)$ ($\varepsilon_j \in \{0,1\}^n$) as
  $$p^n N(w) = 2^{kn} + \sum_{\xi \ne 0} \psi(-\xi \cdot w) \prod_{j=1}^k \prod_{r=1}^n (1 + \psi(y_j(\xi)_r)),$$
  where $y_j(\xi)_r = \xi \cdot \varphi_j(e_r)$ is a bijection $\mathbb{F}_p^n \xrightarrow{\sim} \mathbb{F}_p^n$. Since $|1 + \psi(a)| \le 2\rho$ for $a \ne 0$, AM-GM (`Real.geom_mean_le_arith_mean_weighted`) gives
  $$\sum_{\xi \ne 0} \prod_{j=1}^k \rho^{|\operatorname{supp}(y_j(\xi))|} \le \frac{1}{k} \sum_{j=1}^k \sum_{\xi \ne 0} \rho^{k |\operatorname{supp}(y_j(\xi))|} = (1 + (p - 1)\rho^k)^n - 1.$$
  Choosing $k(n) = \lceil \log n / \log(1/\rho) \rceil + \lceil \log(p / \log 2 + 1) / \log(1/\rho) \rceil + 1 = O_p(\log n)$ ensures $(1 + (p - 1)\rho^{k(n)})^n \le \exp(n(p-1)\rho^{k(n)}) < 2$, hence $p^n N(w) > 0$ for every $w \in \mathbb{F}_p^n$.
