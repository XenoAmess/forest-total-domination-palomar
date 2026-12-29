# Nonattainment and Sharp Finite Approximation for Minimum Total Dominating Sets in Forests

[Jin Xu, preprint v3](https://doi.org/10.5281/zenodo.25757293) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean)

For a nonempty forest without isolates, write n for its order, t for its total domination number and M for its number of minimum total dominating sets. Put λ = M^(1/t) / √(2n/t − 1). If λ exceeds one, a single edge between two copies improves it. No finite forest attains the supremum S. For every positive integer k, some tree on at most 1500(3k + 8) vertices has logarithmic error at most 10/k. Let S_N be the maximum on trees of order at most N. The v3 theorem gives positive c with c/N ≤ log(S/S_N) ≤ 90000/N for every N ≥ 33000.

## Verify

Run `lake exe cache get` and `lake build Challenge Solution` with the pinned Lean toolchain. The two modules compile separately. Challenge imports only Mathlib and marks the 249 statements with placeholders. Solution imports the proof chain. All proofs are independent of the exploratory enumeration.

The 32 proof modules come from the verified v3 archive. The script used to replay the archive makes the internal lemmas public. Here each module also has a module header and public imports. AllClaims.lean is named Solution.lean. The proof bodies agree with the replayed sources. The two questions at the end of the paper remain open.

## Correspondence

The score is log λ and L is log S. Theorems `Forest.normalize` and `Forest.normalized_supremum` connect these encodings to the paper. A positive minimum and a feasible set in `Forest.HasStats` ensure nonemptiness and exclude isolates. The universal quantifier in `Forest.any_best_tree` permits ties. See [formalization.yaml](formalization.yaml) for the defining modules.

| Group | Paper location | Lean declarations in Forest |
| --- | --- | --- |
| P | Lemma 2.1 | `pack_le`, `exists_pack`, `exists_sparse`, `pivot`, `pack_cover` |
| C | Lemma 2.2, (7) and tight block choices | `core_add_free_le`, `sum_degree_le`, `sols_le_prod_blocks`, `few_free`, `mem_block`, `block_pos`, `block_budget`, `block_card_eq_degree`, `degree_budget`, `log_le_sum_of_prod`, `log_card_le_sum`, `score_le_zero_of_budget`, `tight_blocks`, `few_free_power` |
| E | Lemma 3.1, forced set specialization | `free_two_neighbours`, `forest_degree_sum_gap`, `outside`, `forest_degree_sum`, `adj_sum_swap`, `choose_neighbours`, `free_no_core`, `not_free_core`, `compare_outer_sets` |
| H | Lemma 3.2, existence of a prescribed exception | `single_hole`, `branch_injective`, `branchLabel_inj`, `branchLabel_const`, `branch_solutions`, `selected_image` |
| B | Theorem 1.1, first part | `Glue.joined_acyclic`, `Glue.joined_connected`, `Glue.joined_pack`, `bridge_witness`, `single_edge`, `improve`, `doubling`, `Glue.lift_reach`, `Glue.copies_separate`, `Glue.copies_acyclic`, `Glue.packing_bound`, `Glue.joined_solutions`, `Glue.joined_extra`, `Glue.outside_solution`, `bridge`, `multiple` |
| W | Theorem 1.1, 19-vertex witness including connectivity and counts | `DoubleHub.acyclic`, `DoubleHub.packed`, `DoubleHub.multiplicity`, `example19`, `positive_example`, `DoubleHub.sides`, `DoubleHub.left_ok`, `DoubleHub.right_ok`, `DoubleHub.connected` |
| D | Lemma 5.1, (11) | `pruning`, `noncore_adj`, `excess`, `exact_degree_budget` |
| U | Theorem 1.2, (2), (3), (12) and the degree ratio estimate | `log_degree_bound`, `mean_bound_strong`, `upper`, `normalized_upper`, `cap`, `bounded`, `log_ratio_bound`, `log_degree_step`, `sum_log_tangent`, `mean_bound_budget`, `mean_bound`, `score_le`, `L_bounds`, `loss_product`, `pointwise_loss`, `degree_step_ratio` |
| N | Theorem 1.1, nonattainment | `nonattainment`, `normalized_supremum`, `normalized_nonattainment` |
| F | Theorem 4.1, (9), (10) and the minimum under relaxation | `relaxed_strict`, `fan_witness`, `repeated_bound`, `gain`, `relaxed_bound`, `relaxed_lub`, `normalized_relaxed_supremum`, `log_gap`, `mem_relaxed`, `sols_subset_relaxed`, `mem_rooted`, `rooted_step`, `rooted_fan`, `fan`, `improves_to_relaxed`, `relaxed_minimum` |
| R | Theorem 1.2, near extremizers and (13) | `density_sum_refined`, `density_sharp`, `density_positive`, `density`, `finite_bounds`, `escape`, `order_ratio`, `near_extremizers`, `degree_tangent`, `density_sum`, `density_bound`, `positive_summand` |
| T | Section 1, the forest domain, natural logarithm and (1) | `HasStats.facts`, `HasStats.two_le`, `normalize`, `mem_sols`, `feasible`, `positive_minimum_iff` |
| J | Section 1, (6) and finite component reduction | `Split.count_product`, `Split.score_product`, `tree_reduction`, `normalized_tree_supremum`, `Split.mem_cut`, `Split.cut_card`, `Split.combine_card`, `Split.cut_combine`, `Split.combine_cut`, `Split.combine_dom`, `Split.cut_dom`, `Split.split_min`, `Split.positive_size`, `Split.reduce_size`, `Split.tangent`, `component_average`, `Sharp.two_vertex_stats`, `Sharp.best_all`, `Sharp.finite_max_exists`, `Sharp.finite_max_mono` |
| L | Theorem 1.2 and Proposition 4.2, (3), Figure 1 and the 13-vertex count | `FourLeg.connected`, `FourLeg.acyclic`, `FourLeg.packed`, `FourLeg.minimum`, `FourLeg.marked_not_free`, `FourLeg.ordinary_count`, `FourLeg.relaxed_count`, `lower_trees`, `lower_family`, `lower`, `endpoints`, `FourLeg.two_forced`, `FourLeg.forced`, `FourLeg.valid`, `FourLeg.decomposition`, `FourLeg.family_count`, `FourLeg.admissible`, `FourLeg.multiplicity`, `FourLeg.ordinary`, `FourLeg.figure_blocks`, `FourLeg.central_set` |
| S | Lemma 6.1 | `Sep.flip`, `Sep.balanced`, `Sep.twig`, `Sep.cut_sum` |
| I | Lemma 6.2, boundary conditions | `Sep.ordinary`, `Sep.force`, `Sep.waive`, `Sep.plain_side`, `Sep.pinned_side`, `Sep.supplied_side`, `Sep.forest_leaf`, `Sep.in_lift`, `Sep.out_lift`, `Sep.drop_lift`, `Sep.size_lift`, `Sep.leaf_dom`, `Sep.restrict_family`, `Sep.side_iff`, `Sep.congr_family`, `Sep.weight` |
| K | Lemma 6.2, two-case table, minimum sizes and product inequality | `Sep.factor`, `Sep.divide`, `Sep.halve`, `Sep.orient` |
| A | Section 6, (14) to (16) and the numerical charge bounds | `Sep.seed`, `Sep.compact`, `Sep.cut_loss`, `Sep.budget`, `Sep.finite_upper`, `Sep.cost`, `Sep.tangent`, `Sep.log_power`, `Sep.seed_strict`, `Sep.cost_constants`, `Sep.strict_cost` |
| V | Theorem 1.3, (5) for every maximizer and the size bound for prescribed error | `Sep.best`, `tree_reduction`, `finite_window`, `log_gap`, `normalize`, `any_best_tree`, `epsilon_tree` |
| E3 | Lemma 3.1 for every superset of the forced set, and the bounded degree step in Proposition 7.1 | `Sharp.adj_sum_swap`, `Sharp.choose_neighbours`, `Sharp.compare_outer_sets`, `Sharp.inside_bound`, `Sharp.exception_count`, `Sharp.small_exception` |
| H3 | Lemma 3.2, branch exchange (8) and the successive omissions in Proposition 7.1 | `Sharp.branch_injective`, `Sharp.branchLabel_inj`, `Sharp.branchLabel_const`, `Sharp.mem_mix`, `Sharp.mix_mix`, `Sharp.mix_card`, `Sharp.mix_lower`, `Sharp.mix_valid`, `Sharp.exchange`, `Sharp.avoid_bound`, `Sharp.omission_fraction`, `Sharp.fraction`, `Sharp.avoid_partition`, `Sharp.avoid_exact` |
| T3 | Proposition 7.1, (17), the weight displays, tangent estimate and surplus of uncovered blocks | `Sharp.choices`, `Sharp.together`, `Sharp.popular_card`, `Sharp.log_count`, `Sharp.favourite`, `Sharp.weighted`, `Sharp.tangent_surplus`, `Sharp.many_uncovered`, `Sharp.tangent_display`, `Sharp.symbolWeight_pos`, `Sharp.wordWeight_partition`, `Sharp.wordWeight_sum`, `Sharp.mean_log_le_log_mean`, `Sharp.wordWeight_log`, `Sharp.representative_encoding`, `Sharp.favourite_unique`, `Sharp.packingWeight_encoding`, `Sharp.packingWeight_sum`, `Sharp.packingWeight_log` |
| G3 | Proposition 7.1, degree threshold, proportion bound and pointwise logarithmic gap | `Sharp.saving_eq`, `Sharp.saving_pos`, `Sharp.saving_anti`, `Sharp.gap_pos`, `Sharp.uniform_gain`, `Sharp.pointwise`, `Sharp.many_exceptions`, `Sharp.fraction_of_relaxed`, `Sharp.exact_pointwise` |
| V3 | Theorem 1.3, (4), every maximizing tree, integer rounding and the asymptotic order in the abstract | `Sharp.rate_of_max`, `Sharp.sharp_rate`, `Sharp.rounding`, `Sharp.any_best_sharp`, `Sharp.sharp_log_ratio` |

## Authorship and license

Jin Xu selected the problem and set the research objectives. OpenAI Codex (GPT-6) carried out the literature searches, derivations, formalization, experiments, drafting and verification setup. The preprint credits the earlier results and constructions. Original code is available under the [MIT license](LICENSE).
