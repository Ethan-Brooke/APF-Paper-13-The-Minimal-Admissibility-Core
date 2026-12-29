# Paper 13: the formal proofs

This folder contains formal proofs of Theorems S1 to S4 of the Technical Supplement of *The Minimal Admissibility Core* in the proof assistant Lean 4.

**To see what is assumed, read [`TheAssumptions.lean`](TheAssumptions.lean).** It contains the nineteen assumptions as definitions, with an explanation beside each, and nothing else.

The `.lean` files are those of the archive `Paper_13_Lean_files_v10.3.zip`, which is published with the supplement ([doi:10.5281/zenodo.24732702](https://doi.org/10.5281/zenodo.24732702)), without change.

## The results and their formal counterparts

The numbers are those of the [Technical Supplement](../paper/Paper_13_Minimal_Admissibility_Core_Supplement_v10.3.pdf), version 10.3. In the paper the theorems have the same numbers without the prefix S. The names are informal, and every statement has a short explanation beside it.

| Result | What it states | Formal counterpart |
|---|---|---|
| **Theorem S1** | One family of finite systems satisfies all nineteen assumptions | [`all_together`](AllTogether.lean#L181), [`overlaps_of_the_strips`](AllTogether.lean#L96), [`one_page_for_both`](AllTogether.lean#L214) |
| **Theorem S2** | For each assumption, a system in which the others of its group hold and this one does not | [`without_the_budget`](EachIsNeeded.lean#L47), [`without_the_least_cost`](EachIsNeeded.lean#L65), [`without_persistence`](EachIsNeeded.lean#L84), [`without_the_return`](EachIsNeeded.lean#L96), [`without_the_comparison`](EachIsNeeded.lean#L150), [`without_finiteness`](EachIsNeeded.lean#L215), [`without_adjoints`](EachIsNeeded.lean#L277), [`without_a_quarter_turn`](EachIsNeeded.lean#L294), [`without_negations`](EachIsNeeded.lean#L404), [`without_parts`](EachIsNeeded.lean#L415), [`without_sums`](EachIsNeeded.lean#L432), [`without_enough`](EachIsNeeded.lean#L451), [`without_additive_chances`](EachIsNeeded.lean#L478), [`without_names`](EachIsNeeded.lean#L545), [`without_division`](EachIsNeeded.lean#L583), [`without_commuting_parts`](EachIsNeeded.lean#L593), [`without_one_turn`](EachIsNeeded.lean#L606), [`without_making_the_pair`](EachIsNeeded.lean#L638), [`without_copies`](EachIsNeeded.lean#L658)<br>[`without_persistence_no_bound`](MarkForever.lean#L18) |
| **Theorem S3** | What each group of assumptions gives, with the converse for four of them | [`records_group`](WhatFollows.lean#L30), [`comparison_group`](WhatFollows.lean#L126), [`answers_group`](WhatFollows.lean#L198), [`additive_group`](WhatFollows.lean#L223), [`names_and_division`](WhatFollows.lean#L281), [`squares_satisfy_both`](WhatFollows.lean#L295), [`copies_group`](WhatFollows.lean#L306) |
| **Theorem S4** | There are never more exclusive kinds than irreducible parts | [`independent_kinds_le_parts`](ClosedKinds.lean#L480), [`parts_are_closed_kinds`](ClosedKinds.lean#L528), [`one_factor`](ClosedKinds.lean#L391), [`one_number`](ClosedKinds.lean#L149), [`a_root_of`](ClosedKinds.lean#L85), [`closed_kinds_le_parts`](ClosedKinds.lean#L253), [`contains_an_irreducible`](ClosedKinds.lean#L410), [`straighten`](ClosedKinds.lean#L432) |
| **Proposition A** | A classical system satisfies the assumptions on comparison. The converse, part (b), has not been formalized | [`a_classical_system_too`](AllTogether.lean#L75) |
| **Proposition B** | The sums that give 61, 19, 16, 3 and 42. That the parts are irreducible is not formalized | [`the_four_numbers`](HowManyKinds.lean#L137), [`components_content`](HowManyKinds.lean#L128), [`multiplets_content`](HowManyKinds.lean#L131) |

## The files

The supplement refers to a file by its letter. The first seven files of the list below contain 110 theorems. They are numbered 1 to 4 in the comments, for S1 to S4 in the text. The numbers in the comments of the other files are those of the papers from which they come.

| File | Letter | Contents |
|---|:---:|---|
| [`TheAssumptions`](TheAssumptions.lean) |  | The nineteen assumptions. Definitions only |
| [`AllTogether`](AllTogether.lean) | T | Theorem S1: one family of systems satisfies all of them. Proposition A(a): a classical system satisfies the assumptions on comparison |
| [`EachIsNeeded`](EachIsNeeded.lean) | N | Theorem S2: for each assumption, a system in which the others of its group hold and this one does not |
| [`MarkForever`](MarkForever.lean) | R | Theorem S2, a second example for persistence: without it the number of steps that cannot be undone has no bound |
| [`WhatFollows`](WhatFollows.lean) | F | Theorem S3: what the groups are equivalent to |
| [`ClosedKinds`](ClosedKinds.lean) | K | Theorem S4: the number of kinds that symmetries distinguish |
| [`HowManyKinds`](HowManyKinds.lean) | H | Proposition B: the sums that give 61, 19, 16, 3 and 42. Theorem S4 for modules without a topology |
| [`Checked`](Checked.lean) |  | Prints the axioms used by the 46 results named in the supplement |
| [`WhatCannotBeUndone`](WhatCannotBeUndone.lean), [`ThingsApart`](ThingsApart.lean), [`TimeReversalIsLocal`](TimeReversalIsLocal.lean), [`TheStripsMeetIt`](TheStripsMeetIt.lean) |  | From the files of Paper 1, without change |
| [`WhatNoComparisonShows`](WhatNoComparisonShows.lean), [`AQuarterTurnIsEnough`](AQuarterTurnIsEnough.lean), [`TheTraceRule`](TheTraceRule.lean), [`TheStripsAreAnExample`](TheStripsAreAnExample.lean), [`AnswersAtFullStrength`](AnswersAtFullStrength.lean), [`ASureAnswer`](ASureAnswer.lean), [`EqualPieces`](EqualPieces.lean), [`ThreeAnswersAreEnough`](ThreeAnswersAreEnough.lean), [`ACopyBesideIt`](ACopyBesideIt.lean) |  | From the files of Paper 5, without change |
| [`SimpleDirect`](SimpleDirect.lean), [`MinimalPage`](MinimalPage.lean), [`MinimalAgain`](MinimalAgain.lean), [`MinimalStages`](MinimalStages.lean) |  | From the published files of Paper 50, without change ([doi:10.5281/zenodo.25728918](https://doi.org/10.5281/zenodo.25728918)) |

## Building

Install Lean as described at [lean-lang.org/install](https://lean-lang.org/install/), open a terminal in the main folder of this repository, and run

```
lake exe cache get
lake build
```

The versions of Lean (4.33.1) and of the library Mathlib are fixed in `lean-toolchain` and `lake-manifest.json`. `Checked` lists the axioms behind 46 results. Only `propext`, `Classical.choice` and `Quot.sound` occur, which are standard in Lean. Warnings about unused names come from `MinimalPage` and `MinimalStages` and have no effect.

## What a formal proof shows

It shows that a conclusion follows from the definitions in the files. Whether the definitions express what is meant physically has to be judged by reading them. Appendix B of the supplement prints the assumptions. That the multiplets of the Standard Model give irreducible representations is a standard fact and is not formalized here. The comparison with cosmological observations is not part of the files.

## Author and license

The conceptual framework, the questions and the interpretations are due to Ethan S. Brooke. The Lean code was written by the language models Claude (Anthropic) and Codex (OpenAI) under his direction. The files are under the [Apache License 2.0](../LICENSE).
