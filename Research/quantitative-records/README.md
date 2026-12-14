# Factor complexity in finite records of rational powers and greedy expansions

14 December 2026

[Manuscript](../../Papers/quantitative-records.pdf) · [AMS-LaTeX source](../../Papers/quantitative-records.tex) · [Statements and axiom reports](Extensions.txt)

## Reading the statements

The namespace is `CriticalArc.Records`. The [inspection commands](Inspection.txt) print the record definitions, finite and infinite statements, and transitive axioms. The report contains 100 axiom inspections, including the three interval results listed in the [port notes](../IntervalPort.md).

In `Gain` the constant is chosen before the record length, input and lifts. At every sufficiently large integer T each admissible word has **some** successful length in the specified window. A word in Lean is a function on the natural numbers. Only the first T letters enter `recordFactors`, including the last possible start T−k. Steering uses T+1 integer lifts. Greedy digits require distinct states through time T. The height in both inputs is the absolute logarithmic height of the complex image. The input field can change between applications of a theorem, but remains fixed throughout each application.

| Paper | Lean declarations and scope |
| --- | --- |
| Theorem 1.1 | [steering_gain](../../Proofs/NumberTheory/RecordResults.lean) allows nonzero real inputs in the given number field and arbitrary integer lifts with a common bound. |
| Theorem 1.2 | [greedy_gain](../../Proofs/NumberTheory/RecordResults.lean) uses the minimal-polynomial definition of SmallConjugates. The endpoints 0 and 1 are included in the input interval. |
| Corollary 1.3 | [Gain.infinite, steering_infinite, greedy_infinite](../../Proofs/NumberTheory/RecordResults.lean) express the two limsup assertions by arbitrarily late strict inequalities. |
| §2 | [domain_grid_count](../../Proofs/NumberTheory/DomainGrid.lean) applies the common interval cover. [threshold_scale and uniform_domains](../../Proofs/NumberTheory/DomainUniform.lean) keep the product of the height bound and inverse saving. |
| §3 | [steering_match and greedy_match](../../Proofs/NumberTheory/RecordMatches.lean) produce actual repetitions. [steering_nonzero and early_uniform](../../Proofs/NumberTheory/RecordHeights.lean) exclude zero and bound early errors. |
| §4 | [RecordWeights](../../Proofs/NumberTheory/RecordWeights.lean), [RecordMass](../../Proofs/NumberTheory/RecordMass.lean) and [RecordBudget](../../Proofs/NumberTheory/RecordBudget.lean) give the two systems, the signed sums and the height bounds. |
| §5 | [powers_no_plane and powers_no_line](../../Proofs/NumberTheory/RecordPlanes.lean) control exceptional subspaces. [count_matches](../../Proofs/NumberTheory/RecordCount.lean) gives the grid bound. [window_gain](../../Proofs/NumberTheory/RecordWindow.lean) and [gain_of_grid_bound](../../Proofs/NumberTheory/GridScale.lean) transfer it to a power window. |

The estimates use distinct normalizations of the same product formula. The paper divides by the field degree and includes the local degrees in the absolute values. Lean counts infinite places with multiplicity. The short-gap threshold may be taken smaller and the constants enlarged in the formal estimates. The proof takes the compositum with the base field and passes to a normal closure to choose a coefficient at each expanding place.

The [module order](modules.txt) includes the number-field Subspace Theorem and simultaneous interval theorem. See the [adaptation and provenance notes](../IntervalPort.md) and [Apache license](../../Proofs/NumberTheory/Subspace-LICENSE.txt). Neither companion paper is required to read or check this one.

## Checking the sources

See the [verification instructions](../../VERIFY.md) for the combined repository or download the [individual ZIP](../../docs/2026-12-14/quantitative-records.zip) for the independent check.
