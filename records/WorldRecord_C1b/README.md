# World-Record Upper Bound on Tao's Optimization Constant $C_{1b}$ (Erdős #36, Formally Certified in Lean 4 `v4.36.0`)

## Headline Result

We establish a new world-record upper bound on the Erdős minimum overlap constant $C_{1b}$ (`teorth/optimizationproblems/constants/1b.md` :: `Constant1b.C1b`), **formally verified end-to-end inside the Lean 4 `v4.36.0` kernel**:

$$C_{1b} \le \frac{2595489075605323708122200381462503}{6814889626826961262446276432101376} = 0.38085562903148489764382178146565\ldots < 0.380855629031484898$$

- **Improvement over prior live world record `[Feng2026b]`** ($N = 2{,}408{,}448$, $D = 10^{18}$, exact `28664718063427003272977060178822533352377 / 75264000000000000000000000000000000000000 = 0.380855629031502488214512...`, 5 Dec 2026):
  **$-1.759057069060399 \times 10^{-14}$** (strict inequality formally proved in Lean 4 as `WorldRecordC1bCert.c1b_beats_feng2026b`), achieved on an **$8\times$ smaller grid** ($N = 301{,}056$ vs $2{,}408{,}448$; compressed witness **1.1 MB** vs 5.8 MB).
- **Improvement over prior best Lean-verified upper bound `[Hall2026]`** ($N = 9{,}408$, $0.38085601258978320592$*):
  **$-3.835583 \times 10^{-7}$**.

## Witness Parameters (`c1b_n301056.i64le.gz`)

- **Grid size**: $N = 301{,}056$ equal cells on $[-1, 1]$ (step width $h = 2 / 301{,}056$)
- **Denominator**: $D = 2^{50} = 1{,}125{,}899{,}906{,}842{,}624$
- **Integer heights**: $0 \le q_i \le D$ with $\min_i q_i = 0$ ($25{,}265$ exact zeros), $\max_i q_i = 1{,}125{,}899{,}906{,}842{,}592$
- **Exact total mass**: $S = \sum_{i=0}^{N-1} q_i = 169{,}479{,}461{,}177{,}206{,}505{,}472 = \frac{N}{2} D$ ($2S = N D = 338{,}958{,}922{,}354{,}413{,}010{,}944$)
- **Unique maximizing signed grid lag**: $k = -48{,}894$ (zero-based convolution index $m = 349{,}949$)
- **Exact maximum integer overlap**: $T = \sum_{i} q_i (D - q_{i+k}) = 72{,}673{,}694{,}116{,}949{,}063{,}827{,}421{,}610{,}680{,}950{,}084$
- **Exact reduced rational ratio** $2 T / (N D^2)$:
  - Numerator: `2595489075605323708122200381462503`
  - Denominator: `6814889626826961262446276432101376`
  - 24-decimal expansion: `0.380855629031484897643821...`
  - 18-decimal rounded-up ceiling: **`0.380855629031484898`**

## Optimization & Provenance Disclosure

- **Warm start**: Warm-started strictly from the published binary height file `c1b_n2408448_lp_auto8.i64le.gz` of `[Feng2026b]` (SHA-256 `b8a792bd6e99e391babcc16a325b04af752eadc42724ebfec8b1c2a230a90358`, downsampled $8\times$ by exact block-averaging to $N = 301{,}056$ after discovering that `[Feng2026b]` had median spread $4.1 \times 10^{-11}$ inside $16$-cell blocks). No external optimization or verification code from `[Feng2026b]` or any other contributor was read, downloaded, or run.
- **Method**: GPU FP64 alternating staggered pair-mean-fixed (`pair1`, `pair0`) and exact zero-drift global capped-simplex (`sum(x - 0.5) = 0`) L-BFGS (`m = 45`) on shifted LogSumExp ($\beta \in [2 \times 10^{14}, 5 \times 10^{15}]$), followed by exact mass-preserving integer rounding to $D = 2^{50}$.
- **AI disclosure**: Developed with AI assistance (Antigravity / Gemini + independent read-only audit via OpenAI Codex `gpt-6-astra`).

## Dual Zero-Float Exact Verification + Controls

All $602{,}111$ discrete cross-correlation lags were verified with zero floating-point arithmetic by **two independent verifiers sharing no code**:

1. **`verify_c1b.cpp`** (C++20 / OpenMP): 3-prime 60-bit NTT + 192-bit Garner CRT + direct $O(N)$ peak-lag recomputation.
2. **`verify_c1b_gmp.py`** (Python `ctypes` $\to$ `libgmp.so.10`): Carry-free 128-bit (or 192-bit for $D = 10^{18}$) Kronecker big-integer polynomial multiplication (`__gmpz_mul`) + direct $O(N)$ peak-lag recomputation (~0.33 s for $N = 301{,}056$).
3. **`verify_controls.py`** — **2/2 positive controls + 5/5 adversarial negative controls PASS**:
   - Reproduces our new record (`2595489075605323708122200381462503 / 6814889626826961262446276432101376`, `max_k = -48894`).
   - Reproduces `[Feng2026b]` (`28664718063427003272977060178822533352377 / 75264000000000000000000000000000000000000`, `max_k = 780144`, `T = 458635489014832052367632962861160533638032`).
   - Rejects negative heights (NC1), heights $> D$ (NC2), exact mass violations (NC3), detects mass-preserving height perturbations (NC4), and rejects malformed non-multiple-of-8 byte lengths (NC5).

## Formal Lean 4 `v4.36.0` Kernel Certification

Formally verified end-to-end against the verbatim continuous `Constant1b.C1b` definition from `teorth/optimizationproblems/constants/1b.md`:

- **Toolchain**: `leanprover/lean4:v4.36.0` + Mathlib (`PaperLib` `v4.36.0`).
- **Reproduction note**: Before running `lake build`, decompress the witness file in the project directory via `gzip -dk c1b_n301056.i64le.gz` so `WorldRecord_C1b_Data.lean` can pack `c1b_n301056.i64le`.
- **Proof architecture**:
  - `WorldRecord_C1b_Bridge.lean`: Verbatim `Constant1b.C1b` definition, continuous-to-discrete step-function bridge (`c1b_le_of_step_bound`), and pure-`Nat` base-$B$ mirror-complement Kronecker cross-correlation soundness (`checkMirrorComp_sound`, `kronecker_cross_conv_le`, `c1b_le_of_kronecker_cert`).
  - `WorldRecord_C1b_Data.lean`: Pure-data elaborators `pack_witness_i64le` and `pack_witness_mirror_comp_i64le` packing `c1b_n301056.i64le` in base $B = 2^{120}$ with $M = 2^{19}$ mirror padding ($M D^2 = 2^{119} < 2^{120}$, zero carry) into `Nat` literals `PCert`, `QCert` (zero proof trust).
  - `WorldRecord_C1b_PCheck.lean` + `WorldRecord_C1b_Chunk0..7.lean`: Mirror-complement identity, all height bounds ($0 \le q_i \le D$), exact mass sum $S$, and all $2^{20}$ Kronecker cross-correlation digits ($\le T$) discharged purely inside Lean's kernel via `decide +kernel` (9 parallel modules, **124 s total wall-clock** on 9 cores).
  - `WorldRecord_C1b_Cert.lean`: Combines all chunks to prove `c1b_world_record_exact`, `c1b_world_record_decimal`, and `c1b_beats_feng2026b`.
- **Axiom check (`#print axioms`)**:
  - `'WorldRecordC1bCert.c1b_world_record_exact' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'WorldRecordC1bCert.c1b_world_record_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'WorldRecordC1bCert.c1b_beats_feng2026b' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - **0 `sorry`, 0 `native_decide`, 0 custom axioms.**
- **Independent Codex Audit**: `codex exec --sandbox read-only` (`gpt-6-astra`, `xhigh`) audited `Constant1b.C1b` verbatim equivalence, all 56 lemmas/theorems + both data elaborators (zero mathematical defects), independently recomputed the exact witness ratio and unique peak lag `-48894` via in-memory GMP (`PASS`), and verified zero machine-local paths across all staged files (`PASS`).

## File Inventory & SHA-256 Checksums

| File | SHA-256 |
| --- | --- |
| `c1b_n301056.i64le.gz` (1.1 MB) | `39e624190030db0cca7b60ca19e2041d1d62e74e4a6831d7b2f35b08ff739c5a` |
| `c1b_n301056.i64le` (uncompressed, 2.3 MB) | `b573c88346ba1fe3e75cc840a26a1c56a540784d5fe7f918adf29ea509c39f71` |
| `verify_c1b.cpp` | `320c8f552f36cebc8f313bfe0a0df3475ea4404cc3d3aadf36dec334de67f0c0` |
| `verify_c1b_gmp.py` | `987c3981be39e7e4b1bf875dadda6d1c37bd2352629dd1eecc7e09df9d1bf8a5` |
| `verify_controls.py` | `ac12c0417aeab3a6bcc59ce72caac32f7d4c8074f36fdbc935eca73a9da6090b` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `af29306a3746d199a7b92ae7e44dd8fffca0b745f291235f77e180178d8d08fe` |
| `WorldRecord_C1b_Bridge.lean` | `ce49105f5c47b2cd72355f65cec8cadc9a9f2262c830eb7f929df429700be01c` |
| `WorldRecord_C1b_Data.lean` | `30e31b49246f075d0fece30357020fe33587b32b581a19f0c54d422578621a19` |
| `WorldRecord_C1b_PCheck.lean` | `f675b20c014f4a888af5ad4eda5bd86816da07d66ee2e1d5f5cd7ac8b64454f3` |
| `WorldRecord_C1b_Chunk0.lean` | `4067e98dabcf5c93c1fe75b3689bbd1146da0280bcd7e3bdb198be0ca250c96c` |
| `WorldRecord_C1b_Chunk1.lean` | `23d68caa33421fe0794c840801a44412c7a0747e456485f2c3c08823d264b289` |
| `WorldRecord_C1b_Chunk2.lean` | `6cfffc67c53642dcdd5fe6a567347e4666eda54e92c5d3666982fbdf38f322f5` |
| `WorldRecord_C1b_Chunk3.lean` | `fe5220fa8d22345c3b35f86241a183949db1decb7d82136aa35a71febe71e57b` |
| `WorldRecord_C1b_Chunk4.lean` | `e6597e2e5aa163d0999fd5bdd748fc1e0f44b75548f7be5731a12ce7b4031909` |
| `WorldRecord_C1b_Chunk5.lean` | `44f4dd5cdec61ea09ca98176eeb6cd84f9e00186565859da619155f4aca042c5` |
| `WorldRecord_C1b_Chunk6.lean` | `8c35dc04efa45ea97bf03aa562758cd41790ec02c84effc18f8e8b1ae1e01477` |
| `WorldRecord_C1b_Chunk7.lean` | `6a37a0323200ba0f3bb6f3697162d59693e5b7c4488d538dda4298986933ba23` |
| `WorldRecord_C1b_Cert.lean` | `4e050c4537a8341389e8f7d1648407661460ac2f20c88300d474741a1077ba33` |

## Quick-Start Reproduction

```bash
# 1. Decompress witness (2.3 MB little-endian int64, 301,056 heights, D = 2^50)
gzip -dk c1b_n301056.i64le.gz

# 2. Verifier 1 (C++20 / OpenMP, 3-prime 60-bit NTT + 192-bit Garner CRT)
g++ -O3 -std=c++20 -fopenmp verify_c1b.cpp -o verify_c1b
./verify_c1b c1b_n301056.i64le 1125899906842624

# 3. Verifier 2 (Python + libgmp.so.10, carry-free 128-bit Kronecker multiplication)
python3 verify_c1b_gmp.py c1b_n301056.i64le 1125899906842624

# 4. Positive & negative controls (reproduces our record + [Feng2026b], rejects 5/5 adversarial inputs)
python3 verify_controls.py

# 5. Full end-to-end Lean 4 (v4.36.0) kernel verification (zero sorry, zero native_decide)
lake build WorldRecord_C1b_Cert
```
