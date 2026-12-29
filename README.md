# The Reduced Baum–Connes Conjecture Holds for Closed Real-Analytic Nonpositively Curved 5-Manifolds with Flat-Intersecting Rank-2 Walls, Including Abresch–Schroeder Blow-Ups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/CBWPV.WKHPB  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25762883  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25762882

## Abstract

We establish membership in the operator diameter-halving class C_ODH, zero exponential convolution decay rate lim_(R -> ∞) R^(-1) log C_w(R) = 0, and the reduced Baum–Connes conjecture with trivial complex coefficients for new classes of irreducible rank-1 closed real-analytic nonpositively curved 5-manifolds with intersecting codimension-1 walls, addressing the rank-2 wall regime of the higher-dimensional real-analytic manifold problem posed in Goel (2026). First, we prove that every closed irreducible rank-1 real-analytic nonpositively curved 5-manifold satisfying the rank-2 wall hypotheses (H1)–(H2)—whose maximal higher-rank submanifolds consist of finitely many Γ-orbits of closed rank-2 walls W ≅ Q³ × ℝ_W (with irreducible nonflat 3-dimensional bases Q³ and pairwise 3-flat intersections) and isolated flats disjoint from walls with isolated Tits components—automatically satisfies pairwise wall orthogonality, absence of triple wall intersections (ruling out both transverse and co-axial triple intersections), and the isolated flats property in every base Q³; combining these geometric constraints with radial-band localization and three-dimensional CAT(0) Assouad–Nagata compression yields M̃⁵ ∈ C_ODH. Second, we show that every closed real-analytic 5-manifold equipped with the metric constructed by Abresch and Schroeder (1996) satisfies these hypotheses—resolving the non-orientability of blown-up 3-dimensional strata via a finite cover diffeomorphic to the orientable double D(M₀⁺)—and exhibit explicit infinite pairwise non-homeomorphic arithmetic families with intersecting walls whose universal covers lie in C_ODH, without establishing finiteness of asymptotic Assouad–Nagata dimension. Third, for Abresch–Schroeder blow-ups in all dimensions n ≥ 4, we prove an N-fold CAT(0) tree-of-spaces reduction to closed convex chambers C, uncover an exponential indexed overlap trap c₁ exp(cR) for naive codimension-2 stratum neighborhoods in dimension 6 when a triple wall intersection occurs together with a hierarchical-threshold repair restoring uniform overlap multiplicity 1 per codimension (total ≤ 2, without claiming coverage of the bad set), and give an explicit concise ℍ³ convex-chamber counterexample showing that uniform boundary adherence fails to lock geodesics to a single supporting wall.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_reduced_baum_connes_rank2_wall_5manifolds/tree/main/lean

This partial Lean 4 formalization covers 9 compared statements in `lean/RegistryChallenge.lean` (plus 5 definition lemmas) — 8 proved without external literature hypotheses and 1 (`thm_1_4_a`) given one explicit cited hypothesis (`CAT0TreeOfSpacesClosure`, Goel 2026, Theorem 4.4(1)), with no custom axioms — together with 4 mapped companion theorems. It proves the `ℍ³` semicircle counterexample of Theorem 1.4(c) unconditionally, the abstract `N`-fold dual-tree reduction of Theorem 1.4(a), the abstract metric/counting core of Theorem 1.4(b) Part 1 in `Q × ℝ × ℝ`, the explicit `O⁺(q; ℤ[√2])` arithmetic and congruence-tower constructions of Theorem 1.2, and isolated supporting steps of Section 2 and Theorem 1.1. Separately from the cited hypothesis from Goel (2026), the abstract and supporting theorems assume steps of this paper's own proof (manifold-topology, geometric, and volume hypotheses that remain outside Lean), and the full Riemannian-analytic, manifold-topology, and 3-manifold blow-up proofs of Theorems 1.1, 1.2, 1.4(a), 1.4(b), and the dimension-6 remarks of Theorem 1.4(c) are not formalized. All 14 compared declarations (9 theorems and 5 definition lemmas) pass `lake comparator` statement matching against `lean/RegistryChallenge.lean` and independent proof checking with `nanoda`. See `lean/README.md`, `lean/WHAT_TO_READ.md`, and `lean/CLAIM_MAP.tsv` for details and verification commands.

Theorem numbers as in version 1 of the paper.
Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_reduced_baum_connes_rank2_wall_5manifolds/

## Contents

- `paper/reduced_baum_connes_rank2_wall_5manifolds_v1.pdf`: the paper (v1, 30 pages).
- `paper/reduced_baum_connes_rank2_wall_5manifolds_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 verification files (`lean/README.md`, `lean/WHAT_TO_READ.md`, `lean/CLAIM_MAP.tsv`).
- `LICENSE`: copyright and license terms.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 formalization (`lean/`): Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reduced_baum_connes_rank2_wall_5manifolds/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_reduced_baum_connes_rank2_wall_5manifolds/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:30:51 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reduced_baum_connes_rank2_wall_5manifolds/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_reduced_baum_connes_rank2_wall_5manifolds/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (27 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 21:48:07 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-29 21:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
