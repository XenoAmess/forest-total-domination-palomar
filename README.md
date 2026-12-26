# Nonattainment of the Normalized Supremum for Minimum Total Dominating Sets in Forests

[Jin Xu, preprint v1](https://doi.org/10.5281/zenodo.25646019) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean)

For a nonempty forest without isolates, write n for its order, t for its total domination number and M for its number of minimum total dominating sets. Put λ = M^(1/t) / √(2n/t − 1). If λ exceeds one, a single edge between two copies improves it. No finite forest attains the supremum S. For every positive integer k, some tree on at most 1500(3k + 8) vertices has logarithmic error at most 10/k.

## Verify

Run `lake exe cache get` and `lake build Challenge Solution` with the pinned Lean toolchain. The two modules compile separately. Challenge imports only Mathlib and marks the 192 statements with placeholders. Solution imports the proof chain. All proofs are independent of the exploratory enumeration.

This snapshot gives the 22 first-party modules in the v1 archive public imports and exposes their declarations. It preserves the proof bodies of 116 public and 58 internal theorems. Eighteen further statements make explicit the graph domain, connectivity of the double-hub witness, packing counts, the displayed blocks in Figure 1, degree estimates, strict numerical comparisons and finite approximation, including the error corollary and the bound for every maximizing tree.

## Correspondence

The score is log λ and L is log S. Theorems `Forest.normalize` and `Forest.normalized_supremum` connect these encodings to the paper. A positive minimum and a feasible set in `Forest.HasStats` ensure nonemptiness and exclude isolates. The universal quantifier in `Forest.any_best_tree` permits ties. See [formalization.yaml](formalization.yaml) for the defining modules.

| Group | Paper location | Lean declarations in Forest |
| --- | --- | --- |
| P | Lemma 2.1 | `pack_le`, `exists_pack`, `exists_sparse`, `pivot`, `pack_cover` |
| C | Lemma 2.2 | `core_add_free_le`, `sum_degree_le`, `sols_le_prod_blocks`, `few_free`, `mem_block`, `block_pos`, `block_budget`, `block_card_eq_degree`, `degree_budget`, `log_le_sum_of_prod`, `log_card_le_sum`, `score_le_zero_of_budget`, `tight_blocks`, `few_free_power` |
| E | Lemma 3.1 | `free_two_neighbours`, `forest_degree_sum_gap`, `outside`, `forest_degree_sum`, `adj_sum_swap`, `choose_neighbours`, `free_no_core`, `not_free_core`, `compare_outer_sets` |
| H | Lemma 3.2 | `single_hole`, `branch_injective`, `branchLabel_inj`, `branchLabel_const`, `branch_solutions`, `selected_image` |
| B | Theorem 1.1, first part | `Glue.joined_acyclic`, `Glue.joined_connected`, `Glue.joined_pack`, `bridge_witness`, `single_edge`, `improve`, `doubling`, `Glue.lift_reach`, `Glue.copies_separate`, `Glue.copies_acyclic`, `Glue.packing_bound`, `Glue.joined_solutions`, `Glue.joined_extra`, `Glue.outside_solution`, `bridge`, `multiple` |
| W | Theorem 1.1, proof | `DoubleHub.acyclic`, `DoubleHub.packed`, `DoubleHub.multiplicity`, `example19`, `positive_example`, `DoubleHub.sides`, `DoubleHub.left_ok`, `DoubleHub.right_ok`, `DoubleHub.connected` |
| D | Lemma 5.1 | `pruning`, `noncore_adj`, `excess`, `exact_degree_budget` |
| U | Theorem 1.2, (2) and (3), upper bounds | `log_degree_bound`, `mean_bound_strong`, `upper`, `normalized_upper`, `cap`, `bounded`, `log_ratio_bound`, `log_degree_step`, `sum_log_tangent`, `mean_bound_budget`, `mean_bound`, `score_le`, `L_bounds`, `loss_product`, `pointwise_loss`, `degree_step_ratio` |
| N | Theorem 1.1, nonattainment | `nonattainment`, `normalized_supremum`, `normalized_nonattainment` |
| F | Theorem 4.1, (7) and (8) | `relaxed_strict`, `fan_witness`, `repeated_bound`, `gain`, `relaxed_bound`, `relaxed_lub`, `normalized_relaxed_supremum`, `log_gap`, `mem_relaxed`, `sols_subset_relaxed`, `mem_rooted`, `rooted_step`, `rooted_fan`, `fan`, `improves_to_relaxed`, `relaxed_minimum` |
| R | Theorem 1.2, (2) and last assertions, (11) | `density_sum_refined`, `density_sharp`, `density_positive`, `density`, `finite_bounds`, `escape`, `order_ratio`, `near_extremizers`, `degree_tangent`, `density_sum`, `density_bound`, `positive_summand` |
| T | Section 1, (1) | `HasStats.facts`, `HasStats.two_le`, `normalize`, `mem_sols`, `feasible`, `positive_minimum_iff` |
| J | Section 1, (5) | `Split.count_product`, `Split.score_product`, `tree_reduction`, `normalized_tree_supremum`, `Split.mem_cut`, `Split.cut_card`, `Split.combine_card`, `Split.cut_combine`, `Split.combine_cut`, `Split.combine_dom`, `Split.cut_dom`, `Split.split_min`, `Split.positive_size`, `Split.reduce_size`, `Split.tangent`, `component_average` |
| L | Proposition 4.2 and Theorem 1.2, (3) | `FourLeg.connected`, `FourLeg.acyclic`, `FourLeg.packed`, `FourLeg.minimum`, `FourLeg.marked_not_free`, `FourLeg.ordinary_count`, `FourLeg.relaxed_count`, `lower_trees`, `lower_family`, `lower`, `endpoints`, `FourLeg.two_forced`, `FourLeg.forced`, `FourLeg.valid`, `FourLeg.decomposition`, `FourLeg.family_count`, `FourLeg.admissible`, `FourLeg.multiplicity`, `FourLeg.ordinary`, `FourLeg.figure_blocks`, `FourLeg.central_set` |
| S | Lemma 6.1 | `Sep.flip`, `Sep.balanced`, `Sep.twig`, `Sep.cut_sum` |
| I | Lemma 6.2, boundary conditions | `Sep.ordinary`, `Sep.force`, `Sep.waive`, `Sep.plain_side`, `Sep.pinned_side`, `Sep.supplied_side`, `Sep.forest_leaf`, `Sep.in_lift`, `Sep.out_lift`, `Sep.drop_lift`, `Sep.size_lift`, `Sep.leaf_dom`, `Sep.restrict_family`, `Sep.side_iff`, `Sep.congr_family`, `Sep.weight` |
| K | Lemma 6.2, product inequality | `Sep.factor`, `Sep.divide`, `Sep.halve`, `Sep.orient` |
| A | Section 6, (12)–(14) | `Sep.seed`, `Sep.compact`, `Sep.cut_loss`, `Sep.budget`, `Sep.finite_upper`, `Sep.cost`, `Sep.tangent`, `Sep.log_power`, `Sep.seed_strict`, `Sep.cost_constants`, `Sep.strict_cost` |
| V | Theorem 1.3, (4) | `Sep.best`, `tree_reduction`, `finite_window`, `log_gap`, `normalize`, `any_best_tree`, `epsilon_tree` |

## Authorship and license

Jin Xu selected the problem and set the research objectives. OpenAI Codex (GPT-6) carried out the literature searches, derivations, formalization, experiments, drafting and verification setup. The preprint credits the earlier results and constructions. Original code is available under the [MIT license](LICENSE).
