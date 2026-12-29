# Kernel axiom audit

Lean reported dependencies for 18 distinct declarations in 14 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 3.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Rank2WallBC.CAT0.prop_3_1_3_orthogonal_normals` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.CAT0.prop_3_2_flat_dim_inter` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.CAT0.prop_3_2_freeGroup_not_solvable` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Prop64.prop_6_4_hier_mult1_of_uniqueness` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Witnesses.arithmetic_witness` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Witnesses.h3_witnesses` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Witnesses.isCAT0_real` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Witnesses.realIntWallCutSystem` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.Witnesses.realPointWall` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.cat0_constant_dist_isometry` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.norm_loss_absorption` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.prop_3_1_3_positivity` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.r3_euclidean_packing_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.thm_1_2_arithmetic_family` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.thm_1_4_a` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.thm_1_4_b_naive_overlap_trap` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.thm_1_4_c` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Rank2WallBC.two_step_wall_compression` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
