# For reviewers: Paper 13

This page lists the assumptions of *The Minimal Admissibility Core* with the kind of observation that would contradict each, and states where the argument can be attacked. The numbers refer to the [paper](paper/Paper_13_Minimal_Admissibility_Core_v10.1.pdf), version 10.1. In the [Technical Supplement](paper/Paper_13_Minimal_Admissibility_Core_Supplement_v10.3.pdf) the theorems have the same numbers with the prefix S.

## The nineteen assumptions

| | Assumption | What would contradict it |
|---|---|---|
| **R1** | *Budget.* What is held never has a price above a fixed number *C* | a bounded system in which the number of lasting records grows without limit at a fixed supply, if each has at least a fixed price |
| **R2** | *Least cost.* Every additional record raises the price by at least a fixed amount *ε* > 0 | records that remain readable while the cost of a further one tends to zero |
| **R3** | *Persistence.* No operation removes a record | nothing. It states which marks are called records: a mark that is removed is not a record in this sense |
| **R4** | *Return.* If an operation leaves the set of records unchanged, there is a way back | a change that leaves no record anywhere and cannot be undone. Models of spontaneous collapse predict such changes, and experiments search for them |
| **C1** | *Comparison.* The comparison of two preparations is symmetric, and that of a formal sum with itself is not negative | overlaps of finitely many preparations whose matrix has a negative eigenvalue |
| **C2** | *Finiteness.* Finitely many formal sums determine all others | a bounded system in which the number of independent preparations grows without limit as the precision increases |
| **C3** | *Adjoints.* What an operator does to the first member of a comparison can be done to the second instead | an operation that changes overlaps in a way for which no combination of available operations supplies the counterpart on the other preparation |
| **C4** | *Quarter turn.* One operator commutes with all others, and applied twice it reverses the sign of every comparison | phases that do not commute, or a system without phases |
| **E1** | *Negations.* The sure answer is available, and with each answer its negation | for E1 to E3: an effect that belongs to the algebra of a system and that no apparatus can realize, even approximately |
| **E2** | *Parts.* With each answer every fraction of it is available | |
| **E3** | *Sums.* If two available answers do not exceed the sure answer together, their sum is available | |
| **E4** | *Enough answers.* Every self-adjoint operator is a combination of available answers | two preparations that differ in the comparison and in the chance of no answer |
| **P1** | *Additivity.* If the sum of two effects is an effect, its chance is the sum of their chances | an answer whose chance depends on which other answers the question has |
| **P2** | *Names.* If the answers are listed in another order, each keeps its chance | nothing. It states that a list is a description. A chance that depends on the order indicates a property that the amplitudes do not contain |
| **P3** | *Division.* If answers are divided by a further question, the chance of each is the sum of the chances of its pieces | a beam that is divided into two, with a total that differs from the undivided one |
| **D1** | *Commuting parts.* Operators of different parts commute | an operation on one part that changes the chances of the other |
| **D2** | *One quarter turn.* The two parts share a quarter turn | two systems whose phases have no common reference |
| **D3** | *Nothing further.* The operators of the parts together generate those of the pair | two states of a pair that agree in all joint chances of tests on the parts and differ in another test |
| **K** | *Copies.* No negative chance results if a copy, to which nothing is done, stands beside the system | an operation on one member of an entangled pair, not correlated with the pair before, whose result has a negative chance |

The exact statements are in [`TheAssumptions.lean`](Lean/TheAssumptions.lean) and in Section S2 of the supplement. The labels C1 to C4 denote other conditions in Paper 50.

## Where the argument can be attacked

1. **Independence inside a group.** Theorem 2 gives, for each assumption, a system in which the others of its group hold. The groups build on one another, and the theorem does not state that an assumption could not be replaced by one that is weaker in some other sense (Section 4).
2. **What the model shows.** In Theorem 1 the answers, the chances, the pair and the transformations are specified as mathematical objects. It is not claimed that each of them can be carried out by a run of the model, nor that the chances follow from the rules for records (Section 3).
3. **Records and pairs.** For these two groups only one direction is proved. The conclusion does not imply the assumptions.
4. **The number 61.** It depends on what is put in: the gauge group, the multiplets, three generations, free fields before the Higgs mechanism, CPT, and no right-handed neutrino. Without CPT the number would be 118. With three right-handed neutrinos the numbers would be 64 and 22. Four colors and two generations also give 61 (Section 6.2).
5. **The conjecture.** It was formulated when the observed values were known. No reason is known why every kind should count equally in an energy, nor why the equality should hold at present. If any division is permitted, about ten of the 111 denominators from 10 to 120 reproduce the values of Planck for the three shares to one standard deviation (Section 7).

## The conjecture and the data

| Data | Ω<sub>b</sub>/Ω<sub>m</sub>, conjectured 3/19 = 0.1579 | | Ω<sub>m</sub>, conjectured 19/61 = 0.3115 | |
|---|---|---:|---|---:|
| Planck | 0.1564 ± 0.0016 | +0.9 σ | 0.3153 ± 0.0073 | −0.5 σ |
| Planck, ACT | 0.1580 ± 0.0015 | 0.0 σ | 0.3116 ± 0.0071 | 0.0 σ |
| Planck, ACT, SPT | 0.1563 ± 0.0012 | +1.4 σ | 0.3175 ± 0.0055 | −1.1 σ |
| Planck, ACT, lensing, DESI | 0.1606 ± 0.0009 | −2.9 σ | 0.3003 ± 0.0035 | +3.2 σ |
| Planck, ACT, SPT, DESI | 0.1592 ± 0.0009 | −1.5 σ | 0.3045 ± 0.0033 | +2.1 σ |

The deviations are those of the conjectured from the observed value. The rows are not independent of one another, and all of them assume a cosmological constant and a flat universe. The sources are given in Table 5 of the paper. The conjecture is false if the share of baryons in matter is established to differ from 3/19, if a further elementary field is discovered, in particular a particle of dark matter, or if neutrinos are shown to have right-handed partners.

## The formal proofs

The [guide to the Lean files](Lean/README.md) lists the formal counterpart of every result.

**Not formalized.** The statements on the representations of the Standard Model, that is, that the multiplets give irreducible parts. The remarks on subspaces that are not closed. Proposition A for the direction from commuting operators to a classical system. The comparison with observations.

## Contact

No outside expert has reviewed the work yet. Corrections and questions are welcome at brooke.ethan@gmail.com or as an [issue](https://github.com/Ethan-Brooke/APF-Paper-13-The-Minimal-Admissibility-Core/issues) in this repository.
