# World-Record Upper Bound on Tao's Optimization Constant $C_{1a}$ (Formally Certified in Lean 4 `v4.36.0`)

## Headline Result

We establish a new world-record upper bound on the Sidon-set autoconvolution constant $C_{1a}$ (`FormalConjectures/OptimizationConstants/1a.lean` :: `Constant1a.C1a`):

$$C_{1a} \le \frac{12102254681613519270721088066408448}{8053862834085592906083711784163041} = 1.502664613357245790858062\ldots < 1.502664613357246$$

- **Improvement over prior live world record `[VH2026c]`** ($N = 2{,}097{,}152$, exact `39104493905150013064544528629760 / 26023434342829914681000605772801 = 1.502664613363156909695...`, 1 Dec 2026):
  **$-5.911119 \times 10^{-12}$** (strict inequality formally proved in Lean 4 as `WorldRecordC1aCert.c1a_beats_vh2026c`).
- **Improvement over prior best Lean-verified record `[Kir2026]`** ($N = 262{,}144$, exact `24440309691768679463247675392 / 16264647129627086646956500225 = 1.502664613439359822...`, Palomar `PALOMAR-2026-11-30-000003 v1`):
  **$-8.211403 \times 10^{-11}$**.

## Witness Parameters (`c1a_n2097152.i64le.gz`)

- **Grid size**: $N = 2^{21} = 2{,}097{,}152$ equal steps on $[-1/4, 1/4]$ (step width $h = 1 / 4{,}194{,}304$)
- **Nonnegative 64-bit integer heights**: $0 \le a_i \le 2^{50} = 1{,}125{,}899{,}906{,}842{,}624$
- **Exact zero count**: $753{,}712$ (compared to $760{,}499$ in `[VH2026c]`; optimization unlocked $6{,}787$ net previously-zero cells)
- **Height sum**: $S = \sum_{i=0}^{N-1} a_i = 5{,}743{,}572{,}248{,}036{,}459{,}456$
- **Unique maximizing discrete autoconvolution**: $M = \max_{0 \le k \le 2N-2} (a * a)_k = 11{,}818{,}608{,}087{,}513{,}202{,}412{,}813{,}562{,}564{,}852$ at zero-based lag $k = 73{,}535$
- **Exact reduced rational ratio** $2 N M / S^2$:
  - Numerator: `12102254681613519270721088066408448`
  - Denominator: `8053862834085592906083711784163041`
  - 22-decimal expansion: `1.5026646133572457908580...`
  - 15-decimal rounded-up ceiling: **`1.502664613357246`**

## Optimization & Provenance Disclosure

- **Warm start**: Warm-started strictly from the published binary height file `c1a_n2097152.i64le.gz` of `[VH2026c]` (SHA-256 `ba82a66ebec304052d8bfbc653957f326fa765cd45d8e285bc95c3bb905051e6`); no external optimization or verification code from `[VH2026c]` or `[Kir2026]` was read or run.
- **Method**: GPU FP64 active-set projected L-BFGS (`m = 50`) with non-monotone Armijo line search and multi-cycle shifted LogSumExp $\beta$-continuation ($\beta \in [2 \times 10^{11}, 3 \times 10^{13}]$), scaled to $\max_i a_i = 2^{50}$ and rounded to nonnegative 64-bit integers.
- **AI disclosure**: Developed with AI assistance (Antigravity / Gemini + independent read-only audit via OpenAI Codex `gpt-6-astra`).

## Dual Zero-Float Exact Verification + Controls

All $4{,}194{,}303$ discrete autoconvolution knots were verified with zero floating-point arithmetic by **two independent verifiers sharing no code**:
1. **`verify_c1a.cpp`** (C++20 / OpenMP): 3-prime 60-bit NTT + 192-bit Garner CRT + direct $O(N)$ peak-lag recomputation (~1.25 s on 32 threads).
2. **`verify_c1a_gmp.py`** (Python `ctypes` $\to$ `libgmp.so.10`): Carry-free 128-bit Kronecker big-integer squaring (`__gmpz_mul`) + direct $O(N)$ peak-lag recomputation (~1.50 s).
3. **`verify_controls.py`** — **4/4 positive controls + 3/3 adversarial negative controls PASS**:
   - Reproduces `[Kir2026]` (`24440309691768679463247675392 / 16264647129627086646956500225`, `max_k = 271058`).
   - Reproduces `[VH2026c]` (`39104493905150013064544528629760 / 26023434342829914681000605772801`, `max_k = 3464135`).
   - Rejects negative heights (NC1), malformed non-multiple-of-8 byte lengths (NC2), and single-cell height perturbations (NC3).

## Formal Lean 4 `v4.36.0` Kernel Certification

Formally verified end-to-end against the verbatim `Constant1a.C1a` definition from `google-deepmind/formal-conjectures` (`FormalConjectures/OptimizationConstants/1a.lean`):

- **Toolchain**: `leanprover/lean4:v4.36.0` + Mathlib (`PaperLib` `v4.36.0`).
- **Proof architecture**:
  - `WorldRecord_C1a_Bridge.lean`: Generic continuous-to-discrete step-function bridge (`c1a_le_of_step_bound`) + pure-`Nat` base-$B$ Kronecker squaring soundness (`kronecker_conv_le`, `c1a_le_of_kronecker_cert`).
  - `WorldRecord_C1a_Data.lean`: Pure-data elaborator `pack_witness_i64le` packing `c1a_n2097152.i64le` in base $B = 2^{122}$ into a single `Nat` literal `PCert` (zero proof trust).
  - `WorldRecord_C1a_PCheck.lean` + `WorldRecord_C1a_Chunk0..7.lean`: All 2,097,152 height bounds ($\le 2^{50}$), the exact height sum $S$, and all 4,194,304 Kronecker convolution digits ($\le M$) discharged purely inside Lean's kernel via `decide +kernel` (9 parallel modules, ~362 s wall-clock on 9 cores).
  - `WorldRecord_C1a_Cert.lean`: Combines all chunks to prove `c1a_world_record_exact`, `c1a_world_record_decimal`, and `c1a_beats_vh2026c`.
- **Axiom check (`#print axioms`)**:
  - `'WorldRecordC1aCert.c1a_world_record_exact' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'WorldRecordC1aCert.c1a_world_record_decimal' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - `'WorldRecordC1aCert.c1a_beats_vh2026c' depends on axioms: [propext, Classical.choice, Quot.sound]`
  - **0 `sorry`, 0 `native_decide`, 0 custom axioms.**
- **Independent Codex Audit**: `codex exec --sandbox read-only` (`gpt-6-astra`) audited `Constant1a.C1a` verbatim equivalence, all 21 bridge lemmas/theorems (zero defects found), and independently recomputed the exact witness ratio and lag `73535` via GMP.

## File Inventory & SHA-256 Checksums

| File | SHA-256 |
| --- | --- |
| `c1a_n2097152.i64le.gz` (4.9 MB) | `e48427f4deb5215ac04728214a0656dfd7b879c18942e096dd6ef760e24c8ec9` |
| `c1a_n2097152.i64le` (uncompressed, 16 MB) | `1c5163bb89776c5beeb9b1da259451a8c5fb826509865d353c128817ee535c97` |
| `verify_c1a.cpp` | `86ad80ee4e924c74c9eb4733f916032afecfb3bffb5d7a1cb3ed382c2e6a5b89` |
| `verify_c1a_gmp.py` | `11736b4c0cc3ccea18882b64dc39bfa67a0db722193323d8a4df0ba6edab1133` |
| `verify_controls.py` | `e7eaa03590eb15c8bae8537a0775b595e8ad010db67f15801159494b97a2ece9` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `a1ff76b4abed1eee3149a9e154e4cd33463ee34182b94ec891676b7b2267f237` |
| `WorldRecord_C1a_Bridge.lean` | `3d4ec62a0bdf7a51c7aa23fa11ca13d3bcd0eef192cd2a9fea4152226af6a367` |
| `WorldRecord_C1a_Data.lean` | `d3ed3119c858d3c59b1b3e3c1e6113e5d0db256a215e1edbe6c77ae7a6462399` |
| `WorldRecord_C1a_PCheck.lean` | `b778c4c8dd12f48d40eacd093ab1c444efb25db1a3d3c448eee2ac00c8b87633` |
| `WorldRecord_C1a_Chunk0.lean` | `ba97635dae7cfd7d31d840f0fe4235adb53be98f3e74b6ba3b34a3c2d4ba6bbe` |
| `WorldRecord_C1a_Chunk1.lean` | `5b167432c565f665d6550c909e7f4996bf3e7b7a2b4f6ec5504c7455f98f6aef` |
| `WorldRecord_C1a_Chunk2.lean` | `b97ebbd136ef8b2d6198eb7814e2d085583c5e783af0f35ccec5b9c5ee876fec` |
| `WorldRecord_C1a_Chunk3.lean` | `e6ded1462b166eb61dedcd9f929f44ed8e59ee402d4b03a11599e34312b8b11e` |
| `WorldRecord_C1a_Chunk4.lean` | `c0569605d1f6fc552fad7b2a8119ee07d9e76f346114001d8cd7c50ebc819725` |
| `WorldRecord_C1a_Chunk5.lean` | `ffe65f63a138f529f452d44c56648b6d8d13c97d02b0deda0bd0784fd81585af` |
| `WorldRecord_C1a_Chunk6.lean` | `5acb1ca1cd3f95ed7515bcbef56badba76568f83c895952e627b8d167ec9454f` |
| `WorldRecord_C1a_Chunk7.lean` | `1781f805e5b9428db4af4bfb2d711476fa65b636124e6976160387517070b341` |
| `WorldRecord_C1a_Cert.lean` | `dccb69c2d0d98478afe957b321427712d247e47147fdd5b430a88e67345444dd` |

## Quick-Start Reproduction

```bash
# 1. Decompress witness (16 MB little-endian int64, 2,097,152 heights)
gunzip -k c1a_n2097152.i64le.gz

# 2. Verifier 1 (C++20 / OpenMP, 3-prime 60-bit NTT + 192-bit Garner CRT)
g++ -O3 -std=c++20 -fopenmp verify_c1a.cpp -o verify_c1a
./verify_c1a c1a_n2097152.i64le

# 3. Verifier 2 (Python + libgmp.so.10, 128-bit Kronecker squaring)
python3 verify_c1a_gmp.py c1a_n2097152.i64le

# 4. Positive & negative controls (self-contained offline mode; pass --fetch-external to also fetch & verify pinned [Kir2026] and [VH2026c] by SHA-256)
python3 verify_controls.py
python3 verify_controls.py --fetch-external

# 5. Full end-to-end Lean 4 (v4.36.0) kernel verification (zero sorry, zero native_decide)
lake build WorldRecord_C1a_Cert
```
