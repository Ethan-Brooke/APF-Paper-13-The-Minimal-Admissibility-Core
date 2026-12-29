# The Minimal Admissibility Core

**Paper 13 of the [Admissibility Physics Framework](https://admissibilityphysics.com)**, by Ethan S. Brooke

[Paper, version 10.1 (PDF)](paper/Paper_13_Minimal_Admissibility_Core_v10.1.pdf) · [Technical Supplement, version 10.3 (PDF)](paper/Paper_13_Minimal_Admissibility_Core_Supplement_v10.3.pdf) · [Proofs in Lean 4](Lean/README.md) · [For reviewers](REVIEWERS_GUIDE.md)

[![Check the proofs](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core/actions/workflows/build.yml/badge.svg)](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core/actions/workflows/build.yml)

A theory that starts from assumptions should be able to answer three questions about them: whether they are consistent, whether each of them is needed, and which results depend on which. This paper answers the three questions for the assumptions of [Paper 1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction), on records and their price, and of [Paper 5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems), on comparisons, answers, chances and pairs of systems. A second part concerns the number 61.

## The assumptions

There are nineteen, in six groups. The [guide for reviewers](REVIEWERS_GUIDE.md) states each of them in one line, together with the kind of observation that would contradict it.

![The six groups of assumptions and what each of them gives](figures/groups.png)

*What each group gives. A double arrow means that the group is equivalent to its conclusion, and a single arrow that the conclusion follows. C is the budget, ε the least cost of a record.*

- **They are consistent.** One family of finite systems, the model of [Paper 50](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics), satisfies all of them (Theorem 1).
- **None can be omitted.** For each of the nineteen there is a system in which the others of its group hold and this one fails (Theorem 2). The method goes back to Huntington, who applied it to Boolean algebra in 1904.
- **For four of the groups the converse holds.** The conclusion implies the assumptions. A reader who accepts the conclusion has accepted the assumptions, and every other list with the same conclusion implies this one (Theorem 3).

No assumption of the list separates quantum from classical systems. That some operations of a quantum system do not commute has to be found by experiment.

## The number 61

How many different things the fields of the Standard Model are depends on what is counted as different. The paper defines a *kind* of states by what a given set of symmetries cannot change, and proves that the greatest number of exclusive kinds is the number of irreducible parts (Theorem 4). Applied to the free fields of the Standard Model before the Higgs mechanism, with three generations and without right-handed neutrinos, this gives 61 kinds under the symmetries of space-time together with CPT, and 19 if the gauge symmetry is included.

![The 61 parts of the Standard Model, field by field](figures/kinds.png)

*The 61 parts, field by field and generation by generation. A cell is one part under the symmetries of space-time and CPT. A box is one part if the gauge symmetry is included.*

The list of fields is taken from experiment. The number is a property of this list and does not explain it, and other lists give the same number.

**A conjecture.** The ratios 19/61 and 42/61 are proposed as the shares of matter and of dark energy in the universe today, and 3/19 as the share of baryons in matter. No derivation is known. Data of the microwave background alone agree with these numbers. Combinations that include baryon acoustic oscillations deviate from them by 1.5 to 3.2 standard deviations. The theorem and the list of assumptions do not depend on the conjecture.

## What is not shown

- The assumptions are not derived from anything more fundamental, and it is not claimed that no shorter list could be written in other words.
- The gauge group, the fields, the number of generations, the masses and the coupling constants are not derived, and neither is gravity.
- Independence is shown inside each group.
- Two papers of the series, 4 and 43, use right-handed neutrinos. This is not compatible with the number 61 and has not been resolved.

## What is in this repository

| | |
|---|---|
| [`paper/`](paper) | The paper and its Technical Supplement, with the LaTeX source |
| [`Lean/`](Lean) | The formal proofs. All nineteen assumptions are in one short file, [`TheAssumptions.lean`](Lean/TheAssumptions.lean). The [guide](Lean/README.md) lists every numbered result with its formal counterpart |
| [`REVIEWERS_GUIDE.md`](REVIEWERS_GUIDE.md) | The nineteen assumptions, what would contradict each, where the argument can be attacked, and what has not been formalized |

The four theorems of the paper have been verified in Lean.

## Checking the proofs

Install Lean as described at [lean-lang.org/install](https://lean-lang.org/install/), download this repository, open a terminal in its folder, and run

```
lake exe cache get
lake build
```

The first command fetches Mathlib, the library on which the proofs rest. The second checks every proof, which takes about a minute on a machine with Mathlib in place. At the end the axioms behind the 46 results named in the supplement are listed. Only the three that are standard in Lean should occur: `propext`, `Classical.choice` and `Quot.sound`. The same check runs on GitHub whenever a file changes.

A proof in Lean shows that a conclusion follows from the stated definitions. Whether the definitions describe the world has to be judged by reading them.

## The foundations of the series

| Paper | Title | Subject |
|---|---|---|
| [1](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction) | [The Enforceability of Distinction](https://github.com/Ethan-Brooke/APF-Paper-1-The-Enforceability-of-Distinction) | What it takes to hold a record, and what cannot be undone |
| [5](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems) | [Quantum Structure in Finite Systems](https://github.com/Ethan-Brooke/APF-Paper-5-Quantum-Structure-in-Finite-Systems) | Which conditions lead to the formalism of quantum mechanics |
| **13** | **The Minimal Admissibility Core** | The assumptions of Papers 1 and 5 in one list, which is consistent and of which none can be omitted |
| [50](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics) | [A Finite Foundation for Quantum Mechanics from Bits and Records](https://github.com/Ethan-Brooke/A-Finite-Foundation-For-Quantum-Mechanics) | One finite model, constructed from pairs of bits and records |

The model of Paper 50 satisfies all nineteen assumptions, which shows that they are consistent. An illustrated introduction to the series is at [admissibilityphysics.com](https://admissibilityphysics.com), and all papers are listed in its [Reading Room](https://admissibilityphysics.com/reading-room.html).

## Citation

> E. S. Brooke, *The Minimal Admissibility Core*, APF Paper 13, version 10.1, 2026. [doi:10.5281/zenodo.18361446](https://doi.org/10.5281/zenodo.18361446)
>
> E. S. Brooke, *The Minimal Admissibility Core. Technical Supplement*, version 10.3, 2026. [doi:10.5281/zenodo.24732702](https://doi.org/10.5281/zenodo.24732702)

These DOIs lead to the newest version. Each version also has a DOI of its own, which is given on its page.

## Authorship and licenses

The ideas, the questions and the interpretations are Ethan S. Brooke's. The Lean files, the proofs and the greater part of the text were produced by the language models Claude (Anthropic) and Codex (OpenAI) under his direction.

No outside expert has reviewed the work yet. Corrections and questions are welcome at brooke.ethan@gmail.com.

The paper and its supplement are © 2026 Ethan S. Brooke, under the Creative Commons Attribution 4.0 license ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The Lean files are under the [Apache License 2.0](LICENSE).

Earlier editions of the paper, and the code that belonged to them, are superseded. They are kept in the branch [`earlier-editions`](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core/tree/earlier-editions).
