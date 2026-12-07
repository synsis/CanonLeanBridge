# Bridge Summary: `Erdos626_GirthChromatic`

## Target (`google-deepmind/formal-conjectures`)
- **File**: `FormalConjectures/ErdosProblems/626.lean`
- **Open-PR Check (2026-12-07)**: Zero conflicting open PRs via `gh pr list -R google-deepmind/formal-conjectures --state open --search "626"`, `--search "Erdos626"`, `--search "h_upper_odd"`, `--search "h_lower"`, and `--search "kostochka"`.
- **Theorems closed** (2 unlinked `@[category research solved]` theorems):
  1. `Erdos626.erdos_626.variants.h_upper_odd` (`@[category research solved, AMS 5]`):
     `∀ m : ℕ, Odd m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (h m n : ℝ) ≤ (n : ℝ) ^ (2 / ((m : ℝ) + 1) + ε)`
  2. `Erdos626.erdos_626.variants.h_lower` (`@[category research solved, AMS 5]`):
     `∃ c > (0 : ℝ), ∀ m : ℕ, 1 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (c / (m : ℝ) - ε) ≤ (h m n : ℝ)`
- **Verbatim definitions reproduced**: `Erdos626.g`, `Erdos626.h`.

## Proof Architecture (Self-Contained Mathlib v4.36.0; standard Lean axioms only)
- **`h_upper_odd` (Erdős 1959 odd-girth coloring upper bound)**:
  - For `m = 1`: `h 1 n ≤ n ≤ n ^ (1 + ε)` for `n ≥ 1`.
  - For `m = 2k + 1` (`k ≥ 1`): prove by strong induction on `n = |V|` that every graph `G` on `n` vertices with `egirth G > 2k + 1` is `(t + 1 + n / t ^ k)`-colorable for any `t ≥ 1`.
  - If some vertex has degree `≤ t`, delete it and color greedily. Otherwise `δ(G) ≥ t + 1`; around any vertex `v`, the BFS spheres `L_j = {u : edist v u = j}` (`j ≤ k`) are independent sets and satisfy unique-parent branching (via `SimpleGraph.Walk.IsPath.exists_isCycle_length_le_add_of_ne`), giving `|L_k| ≥ t ^ k`. Assigning `L_k` one fresh color reduces `|V|` by at least `t ^ k` and decreases `⌊|V| / t ^ k⌋` by at least `1`.
  - Setting `t = ⌈n ^ (1 / (k + 1))⌉₊` yields `h (2k + 1) n ≤ 2 n ^ (1 / (k + 1)) + 2 ≤ n ^ (2 / (m + 1) + ε)` for all sufficiently large `n`.
- **`h_lower` (Erdős 1959 probabilistic deletion lower bound with explicit `c = 1 / 2`)**:
  - For `m ∈ {1, 2}`: `K_n` has `egirth ≥ 3 > m` and chromatic number `n ≥ n ^ (1 / (2m) - ε)`.
  - For `m ≥ 3`: define the exact finite Bernoulli distribution `bernoulliWeight U p E = p ^ |E| * (1 - p) ^ (|U| - |E|)` on subsets `E ⊆ allEdges n` with `p = n ^ (1 / (2m) - 1)` and `s = ⌈4 n ^ (1 - 1 / (2m)) log n⌉₊`.
  - Exact finite expectations give `𝔼[X] < n / 4` for short-cycle witnesses (`3 ≤ ℓ ≤ m`) and `𝔼[Y] < 1 / 2` for independent `s`-sets, yielding `E₀` with `Y(E₀) = 0` and `2 X(E₀) < n`.
  - Deleting one vertex per short-cycle witness leaves `Uv` of size `≥ n / 2`; keeping only edges inside `Uv` defines `G : SimpleGraph (Fin n)` with `egirth G > m` and every color class inside `Uv` of size `< s`, hence `χ(G) ≥ n / (2 s) ≥ n ^ (1 / (2m) - ε)` for sufficiently large `n`.

## Packaging & Verification (`leanprover/lean4:v4.36.0`, Mathlib-only `LEAN_PATH`, see `verify.log`)
- **File**: `Bridge_Erdos626_GirthChromatic.lean`
- **SHA256**: `4b16f5191b0a957d57c90366e56ef67527aa12b83017df2a48c6a4b603adb4bb`
- **Packaging**: Clean remote `git` `lakefile.toml` (`name = "Erdos626_GirthChromatic"`, `[[lean_lib]] name = "Bridge_Erdos626_GirthChromatic"`, remote `mathlib` at `rev = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"`).
- **Toolchain**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Result**: **exit code 0, zero warnings** (compiled strictly against Mathlib-only `LEAN_PATH`; full transcript in `verify.log`).
```
'Erdos626.erdos_626.variants.h_upper_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos626.erdos_626.variants.h_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```
