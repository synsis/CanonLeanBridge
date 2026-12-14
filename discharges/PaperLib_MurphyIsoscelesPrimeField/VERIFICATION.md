# Verification Record: `PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples` Discharge

- **PR URL:** https://github.com/google-deepmind/formal-papers/pull/110
- **Branch:** `synsis:discharge/murphy-isosceles-prime-field`
- **Commit:** `22a0f8cf29aaeac9c7c1d8b95598f3627b628389`
- **Base Commit:** `6fbdced1be1cb1154052f19f5ca64052e32dc819` (`google-deepmind/formal-papers` `main`, Lean 4 `v4.36.0`)
- **Target Discharged:** `PaperLib.FiniteFieldIncidence.murphy_petridis_pham_rudnev_stevens_nonzeroIsoscelesTriples.{u}` (Murphy–Petridis–Pham–Rudnev–Stevens, *J. London Math. Soc.* (2) **105** (2022), no. 1, 469–499, Theorem 4)
- **Downstream `@[megatheorem_corollary]` Cleared (4 across 2 modules):**
  - `PaperLib.FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_zmod_le`
  - `PaperLib.FiniteFieldIncidence.exists_const_card_nonzeroIsoscelesTriples_le_cubic_div_prime`
  - `PlanarDistance.murphy_isoscelesTriples_prime_le`
  - `PlanarDistance.murphy_isoscelesTriples_prime_le_cube_div`

## Mathematical Note on $p \equiv 1 \pmod 4$
Section 5 `Eq. (B2)` of the published JLMS 2022 paper fails as stated when $-1$ is a square in $\mathbb{F}_p$ (e.g., on isotropic grids). This formalization proves the full prime-field theorem cleanly without `Eq. (B2)` by combining heavy isotropic-line pruning (`prune_heavy_isotropic_lines`), a 5-line pointwise bisector-multiplicity balance inequality (`sq_bisectorMult_sub_two_bAvg_le`), a multiplicative-character fourth-moment $L^2$ discrepancy bound $D \le 8|F|K|A'|$ (`sum_mIso_sub_muIso_sq_le`), and a restricted Rudnev point–plane incidence bound (`rudnev_point_plane_incidence_restricted`) on good bisector quadruples.

## Files (22 total: 7 new Lean modules + 5 modified Lean modules + 10 companion annotations)
- New: `PaperLib/Combinatorics/PointPlaneIncidence/RestrictedRudnev.lean` (1,162 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/RichCurves.lean` (583 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/KinematicAnnulus.lean` (804 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/IsotropicBalance.lean` (1,036 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/IsotropicBalanceFourier.lean` (906 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/GoodBisectorQuads.lean` (812 lines)
- New: `PaperLib/Combinatorics/PlanarDistance/IsoscelesPrimeField.lean` (1,122 lines)
- Modified: `PaperLib/Combinatorics/Additive/FiniteFieldIncidence/IsoscelesPillar.lean`
- Modified: `PaperLib/Combinatorics/PlanarDistance/IsoscelesEnergy.lean`
- Modified: `PaperLib/Combinatorics/PointPlaneIncidence/LineSurface.lean`
- Modified: `PaperLib/Combinatorics/PointPlaneIncidence/KleinProjection.lean`
- Modified: `PaperLib/Combinatorics/PlanarDistance/IsoscelesKinematic.lean`
- Annotations (7 new + 3 updated): matching `annotations/PaperLib/.../*.jsonl` companions.

## Official PaperLib CI Gates (All Passed Locally on `22a0f8cf2`)
1. `scripts/check_annotations.py --require-authorities`: 32 annotations across 12 files (171 declarations), **0 errors**.
2. `scripts/pre_commit.py --diff-base HEAD --fast`: **PASSED (7/7 checks)** — syntactic lint, `check_source_options.py` (0 `set_option` overrides anywhere; all proofs compile under the default 200,000 heartbeat limit), static hygiene, literature-links annotations, 0 FQN collisions across Mathlib/TauCeti/Cslib/CslibFrontier/PaperLib, Import DAG clean (0 cycles, 0 layer violations).
3. `scripts/reverse_cone_ci.py --execute`: all **35 affected modules** in the reverse cone built cleanly with `lake build --no-ansi`, passed `runLinter --no-build`, and passed `kernel-check` — every declaration audited depends strictly on `[Quot.sound, Classical.choice, propext]`.
4. `lake exe module-system`: all 12 new/modified modules opt into the module system cleanly.
5. Exact signature regression check & `#print axioms`: all 5 discharged/cleared theorems depend strictly on `[propext, Classical.choice, Quot.sound]` with verbatim universe-polymorphic signature preservation.

## Independent Codex Audit
- Full 12-file inspection (`gpt-6.1-sol`, 81k tokens): **0 MUST-FIX blockers**, explicit verdict **"PR-ready from a correctness and build-integrity standpoint."**
- Additionally removed both `set_option maxHeartbeats` overrides flagged during upstream `check_source_options.py` preflight so every declaration compiles cleanly under Lean's default 200,000 heartbeat budget.
