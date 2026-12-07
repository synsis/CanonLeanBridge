# BergeFulkerson_Petersen

- **Target:** `FormalConjectures/Wikipedia/BergeFulkersonConjecture.lean#L106-L110` — `BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen` (`@[category research solved, AMS 5]`, 100% unlinked, 0 open PRs; completes 1/1 `research solved` theorems in `BergeFulkersonConjecture.lean`).
- **Upstream / Dependencies:** Pure Mathlib (`leanprover/lean4:v4.36.0`, using `SimpleGraph.tutte`, zero external repos, zero `PaperLib`, zero `sorry`, zero custom `axiom`, zero `megatheorem`).
- **Proof Summary:** Proves Petersen's (1891) theorem — every finite bridgeless cubic graph has a perfect matching — via `SimpleGraph.tutte`. For any $U \subseteq V$ and any odd connected component $C$ of $G - U$, the handshaking lemma on $G[C]$ shows the cut size $e(C, U)$ has the same parity as $3|C|$ (hence is odd), while bridgelessness rules out $e(C, U) = 1$. Therefore $e(C, U) \ge 3$ for every odd component, giving $3 \cdot \mathrm{oddComponents}(G - U) \le \sum_{w \in U} \deg_G(w) = 3|U|$.
- **Verification:**
  - Command: `PATH="/dev/shm/lean_v4360/bin:$PATH" lake env lean Bridge_Petersen.lean`
  - Exit code: `0`, zero warnings/errors.
  - `#print axioms BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.petersen`: `[propext, Classical.choice, Quot.sound]`.
