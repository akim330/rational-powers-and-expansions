# Critical arcs for powers of rational numbers

14 December 2026

[Manuscript](../../Papers/critical-arcs.pdf) · [Self-contained LaTeX source](../../Papers/critical-arcs.tex) · [Formal statements](ArcStatements.txt) · [Axiom reports](ArcAxioms.txt)

## Scope of the formalization

The main declarations are in `CriticalArc`. The elementary argument gives Theorems 1.1 and 2.1 and Corollary 1.2. Theorems 1.3 and 1.4 use the number-field Subspace Theorem specialized to rational data. The [audit](../../Scratch/ArcAudit.lean) prints the definitions and checks the conclusions of both arguments.

| Result | Declaration | Interpretation |
| --- | --- | --- |
| Theorem 1.1 | [`flatto_lagarias_pollington`](../../Proofs/NumberTheory/CriticalArc.lean) | For each real nonzero multiplier, each real left endpoint and every starting index, there is a later escape or an escape at that index. |
| Original half-open question | [`generalizedZ_empty`](../../Proofs/NumberTheory/CriticalArc.lean) | The set of positive multipliers confined from time zero is empty. |
| Theorem 2.1 | [`Uniform.two_error_bound`](../../Proofs/NumberTheory/BalancedRecurrence.lean) | A record of length $CH$ is impossible. Any longer record would have such a prefix. The two integer errors may vary with the record. |
| Finite escape | [`Uniform.uniform_escape`](../../Proofs/NumberTheory/UniformEscape.lean) | An escape occurs by $CH$ even at width $1/p+1/(4p^{CH+2})$ under the size hypotheses in §2. |
| Corollary 1.2 | [`logarithmic_lower`](../../Proofs/NumberTheory/ArcConsequences.lean) | A positive constant depending only on the base gives at least $c\log N$ escapes in $[0,N)$, uniformly over the left endpoint, for all sufficiently large $N$ depending on the multiplier. |
| Theorem 1.3 | [`periodic_targets`](../../Proofs/NumberTheory/PeriodicTargets.lean) | Every $\varepsilon>0$, every nonnegative integer $E$ and every positive period $D$. The count through $\lceil C\log X\rceil$ inclusive is strictly greater than $E$. |
| Theorem 1.4 | [`bounded_remainders` and `record_threshold`](../../Proofs/NumberTheory/RecordComplexity.lean) | For each new record, both the real multiplier and every integer lift can vary. The complexity ratio tends to infinity as $n$ and $L/n$ do. |
| Infinite record | [`infinite_remainders`](../../Proofs/NumberTheory/ArcConsequences.lean) | Any fixed nonzero real multiplier with uniformly bounded remainders. |

In `InArc`, membership means that subtracting some integer places the given real number between the two endpoints, inclusively. This admits wrapped arcs. In `BalancedOn`, both orders of the two starting indices occur in the quantifiers. Thus the one-sided inequality on counts gives the required absolute difference bound.

### Following the proof in Lean

Each link opens the module containing the named steps. The names in the table are local to the linked files. The [audit](../../Scratch/ArcAudit.lean) prints the definitions of the counts, windows and endpoints used in §1.

| Section | Mathematical step | Lean declarations |
| --- | --- | --- |
| §1 and the deduction in §2 | Compare successive remainders, lift a trapped run, restart at geometric times | [`compare_windows`, `finite_balance`, `trapped_segment`, `uniform_escape`, `escape_windows`](../../Proofs/NumberTheory/UniformEscape.lean) and [`logarithmic_lower`](../../Proofs/NumberTheory/ArcConsequences.lean) |
| §2.1 | Extend a finite balanced prefix and find separated return lengths | [`BalancedOn.extend`, `Segment.gap`, `Segment.scales`](../../Proofs/NumberTheory/BalancedRecurrence.lean) |
| §2.2 | Pass to a limiting word and transform the two recurrences | [`limit_properties`, `Good.flow`, `Runs.sum`, `Runs.nonzero`, `Good.heights`](../../Proofs/NumberTheory/BalancedRecurrence.lean) |
| §§2.3–2.4 | Construct the auxiliary polynomial, expose a coefficient and use divisibility | [`auxiliary`, `exposed`, `vanish`](../../Proofs/NumberTheory/CriticalArc.lean) and [`sample_contradiction`, `balanced_obstruction`, `two_error_bound`](../../Proofs/NumberTheory/BalancedRecurrence.lean) |
| §3 | Bound ranks within phases, charge missed windows and choose the logarithmic scale | [`window_rank`, `one_phase`, `periodic_count`](../../Proofs/NumberTheory/PeriodicFactors.lean), [`periodic_scales`](../../Proofs/NumberTheory/PeriodicScales.lean) and [`lift_count`, `periodic_targets`](../../Proofs/NumberTheory/PeriodicTargets.lean) |
| §4 | Mark branching factors, commute short returns and evaluate the resulting pieces | [`spare_scale`, `mark_vertices`](../../Proofs/NumberTheory/BlockMarks.lean), [`returns_commute`, `dictionary`](../../Proofs/NumberTheory/BlockArcs.lean), [`compress`](../../Proofs/NumberTheory/BlockCompression.lean) and [`varying_route_mem`](../../Proofs/NumberTheory/BlockEvaluation.lean) |
| §5 | Clear denominators before choosing the precision, then pass to a finite lattice | [`clear_moving`, `finite_lattice`, `no_separation_at`](../../Proofs/NumberTheory/MovingPowers.lean) and [`exponent_lattice`, `laurent_nonzero`](../../Proofs/NumberTheory/CobhamRank.lean) |
| §5 | Choose the pivot and translate the form across the box | [`least_term`, `pivot_bound`](../../Proofs/NumberTheory/CobhamPivot.lean), [`choose_boxes`](../../Proofs/NumberTheory/CobhamBoxes.lean), [`row_independent`, `row_gain`](../../Proofs/NumberTheory/CobhamRows.lean) and [`number_field_subspace`](../../Proofs/NumberTheory/CobhamComplete.lean) |
| §6 | Pad the record, shift the exponents and separate the two absolute values | [`padded`](../../Proofs/NumberTheory/RecordFactors.lean), [`telescope`](../../Proofs/NumberTheory/RecordPlaces.lean), [`record_mem`](../../Proofs/NumberTheory/RecordForms.lean), [`prefix_estimates`](../../Proofs/NumberTheory/RecordEstimates.lean) and [`no_records`](../../Proofs/NumberTheory/RecordSeparation.lean) |
| §6 and Theorem 1.4 | Pass from a uniform threshold to divergence | [`record_threshold`, `bounded_remainders`](../../Proofs/NumberTheory/RecordComplexity.lean) and [`infinite_remainders`](../../Proofs/NumberTheory/ArcConsequences.lean) |

**Scope.** The paper deduces infinitely many escapes from the finite estimate. Lean also gives a direct proof in [`Trapped.impossible`, `infinite_escapes`](../../Proofs/NumberTheory/CriticalArc.lean). The comparisons in §§2–3 use the explicit tolerance $1/(4p^{k+1})$ in Lean. The paper gives the sharper threshold $w_{n-1}$ as well. In §4 the application uses the infinite-word construction after zero padding. Lean keeps a representative short return and evaluates it by commutation. The primitive-root formulation for finite words is an additional deduction. In §5 the checked argument specializes the number-field theorem to rational data. The paper writes the final normalization using primitive integer vectors. Remark 5.2 on algebraic coefficients is outside the formalization.

### Finite records and periodic targets

`recordFactors` counts the distinct length-$n$ error blocks at starts $0\le i\le L-n$. The record uses $L+1$ lifts. [Padding by zero](../../Proofs/NumberTheory/RecordFactors.lean) adds at most $n$ blocks, so the compression theorem applies. At each precision the prefix used in the proof eventually ends inside the original record.

The [two-place proof](../../Proofs/NumberTheory/RecordSeparation.lean) puts the small estimate at a finite place dividing $q$. A fixed linear shift absorbs the possible exponential decay of the real multiplier. The initial integral coordinate and the dictionary values are chosen before the precision. For periodic targets, [paired windows](../../Proofs/NumberTheory/PeriodicFactors.lean) in the same phase give at most $n+1$ good blocks. Each missed point spoils at most $n+1$ starts.

The [48 axiom reports](ArcAxioms.txt) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. The supplement includes the [local port of Ralf Stephan's Subspace Theorem](../SubspacePort.md) and its [license](../../Proofs/NumberTheory/Subspace-LICENSE.txt).

### Entropy and Hausdorff dimension

Theorem 7.1 is [CriticalArc.Entropy.dimension and dimension_zero](../../Proofs/NumberTheory/LiftEntropy.lean). The [cover argument](../../Proofs/NumberTheory/LiftCovers.lean) fixes a dictionary, initial lift and integer remainder bound. The exceptional set takes the union over all such choices. There is no coprimality restriction in this section and q may be 1. Lean uses the infimum of normalized log factor counts directly. The almost-everywhere consequence in the text follows by a countable union.

The [inspection commands](Inspection.txt) and [eight additional axiom reports](Extensions.txt) cover the metric result independently of the earlier arc audit.

## Checking the sources

See the [verification instructions](../../VERIFY.md) for the combined repository or download the [individual ZIP](../../docs/2026-12-14/critical-arcs.zip) for the independent check.
