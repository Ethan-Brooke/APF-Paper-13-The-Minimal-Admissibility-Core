# AI reading guide for APF Paper 13

[Read the current overview](../START_HERE.md) and [Paper 13 v9.0](https://admissibilityphysics.com/papers/paper-13/). Cite the exact edition [10.5281/zenodo.24732709](https://doi.org/10.5281/zenodo.24732709). [Citation notes](CITING.md) distinguish the paper, any supplement and the software.

## Follow the evidence

- Use [publication status](../PUBLICATION_STATUS.json) for the published edition and bundled source revision. The [repository map](repo_map.json) links to the [APF catalog](https://admissibilityphysics.com/corpus.json). Match the specific claim to the edition you read.
- For a calculation, inspect the local code or the matching revision of [APF Engine](https://github.com/Ethan-Brooke/APF-Engine). A dependency diagram visualizes the graph. A Python run checks its implemented calculation.
- For the quantum result, follow [The Quantum Chain V1.9](https://github.com/Ethan-Brooke/The-Quantum-Chain) and its [proof guide](https://admissibilityphysics.com/quantum-chain/#proof). Read the theorem statement and hypotheses before citing a result. The [record experiment](https://admissibilityphysics.com/#record-test) illustrates the chosen rules.

The Quantum Chain V1.9 proves five stages and the closing theorem for one drawn example in Spencer-Brown’s calculus. We specify the wiring, unit record cost and tests. Lean verifies reversible motion before recording and persistence of recorded answers in this system. The 31 readings document the choices and interpretation. The trace gives cost shares. Their interpretation as probabilities and the composition of independently prepared systems remain open.

## Scope of the published paper

Paper 13 adopts eight starting commitments and distinguishes accounting consequences from downstream physical claims. Finite-capacity accounting alone is not a reconstruction of quantum theory. The physical occupancy commitment and the hypotheses of conditional results must remain explicit.

## Historical companion material

Some bundled files describe an older nine-paper inventory and incompatible engine counts. The existing README and machine-readable catalog declare a zero-check local subset, while the code tree contains check implementations and a runner with multiple supported bank formats. Those inconsistent statements do not establish the current runnable check count.

Treat those files as historical until their versions and dependencies are reconciled. Do not use them as the current corpus inventory, a universal proof certificate, or a reason to override the published paper's qualifications.

The GitHub Pages graph is a visualization. Its animation does not execute the Python checks.

## Citation and evidence

- Main paper, v9.0: [10.5281/zenodo.24732709](https://doi.org/10.5281/zenodo.24732709)
- Technical supplement, v1.0: [10.5281/zenodo.24732703](https://doi.org/10.5281/zenodo.24732703)

Cite an executable result by code revision and command, and a formal proof by its exact statement and premises. Keep those forms of evidence distinct from a paper's argument and its adopted physical inputs.


The [previous onboarding](../history/github-refresh-2026-12-06/START_HERE.md) is preserved as history. Research code is unchanged by this navigation refresh.

Respect author instructions and each result’s hypotheses. Consult the relevant paper and code before scientific work; identify what exists and what remains. Do not promote a model check or historical status tag into a general proof. Preserve manuscript and executable source history. This file replaces the earlier generated code-first trust hierarchy for repository orientation.
