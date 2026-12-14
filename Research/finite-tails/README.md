# Finite tails and transcendence in algebraic bases

14 December 2026

[Manuscript](../../Papers/finite-tails.pdf) · [Self-contained LaTeX source](../../Papers/finite-tails.tex) · [Morphic statements](CobhamStatements.txt) · [Finite-tail statements](FiniteTailAxioms.txt)

## Scope of the formalization

Lean checks Theorems 1.1 and 1.2, including agreement at contracting places, the estimate at first occurrences, and the return to the field of the actual digits. The [morphic audit](MorphicStatements.txt) contains the strengthened conclusion and the coded quadratic complexity bound under the original fixed-point and spectral-radius hypotheses.

The declarations below are in `Cobham`. Historical filenames and comments in the Lean code refer to earlier drafts. The numbering in this table refers to the present manuscript.

| Result | Declarations or files | Scope |
| --- | --- | --- |
| Theorem 1.1 | [`finite_tails`, `finite_tails_simultaneous`](../../Proofs/NumberTheory/TailCharacterization.lean), [`weighted_tail_iff`](../../Proofs/NumberTheory/WeightedTails.lean) | All equivalences, local determination, the actual digit field and convergence, including the common-scale version. |
| Theorem 1.2 | [`morphic_finite_tails`](../../Proofs/NumberTheory/MorphicTails.lean), [`spectral_cobham`](../../Proofs/NumberTheory/CobhamStatements.lean) | The finite-tail equivalence, the local rule, the field and convergence conclusions, and the integer-digit dichotomy. |
| Lemma 4.1 | [`morphic_coded_quadratic`](../../Proofs/NumberTheory/MorphicTails.lean) | Every coding has at most $Cn^2$ factors for all $n\ge2$. Empty substitution images are allowed. |
| Theorem 2.1 and Lemma 2.2 | [`theorem_2_1`](../../Proofs/NumberTheory/CobhamCriterion.lean) and [`lemma_2_2`](../../Proofs/NumberTheory/CobhamConcatenations.lean) | Lean derives the Laurent-coordinate criterion and its application to concatenations independently of the variable-exponent lemma. |
| Lemma 2.3 | [`no_moving_separation`](../../Proofs/NumberTheory/MovingPowers.lean) | Variable exponents expressed as a span in the field of germs. |
| Lemmas 3.1 and 3.2 | [`exponential_of_infinite_tails`](../../Proofs/NumberTheory/DistinctTails.lean), [`digit_local_iff`, `digit_agreement`](../../Proofs/NumberTheory/TailCharacterization.lean) | Local bounds, counting first visits, local determination and field descent. |
| Compression in §4 | [`compress`](../../Proofs/NumberTheory/BlockCompression.lean), [`common_tails_bounded`](../../Proofs/NumberTheory/CommonCuts.lean) | The common-scale construction of Lemma 4.3 with a separate endpoint for each component. |
| Corollary 5.1 | [`greedy_dichotomy`](../../Proofs/NumberTheory/GreedyComplexity.lean), [`rational_base_one`, `three_halves_one`](../../Proofs/NumberTheory/GreedyOne.lean) | Every algebraic input in the closed unit interval, including the stated rational-base consequences. |
| Corollary 5.2 | [`dendric_transcendence`](../../Proofs/NumberTheory/Dendric.lean) | Extension graphs of the individual word. The identifications of named systems as minimal dendric shifts use the literature. |
| Corollary 5.3 and Appendix A | [`arnoux_transcendence`, `letter_independence`](../../Proofs/NumberTheory/CobhamComplete.lean), [`arnoux_digits`](../../Proofs/NumberTheory/CobhamStatements.lean) | Direct proof for all the prescribed directive sequences, independent of the classification as dendric. |
| Corollary 6.1 | [`sturmian_pairwise`, `sturmian_independence`](../../Proofs/NumberTheory/SturmianIndependence.lean) | Both mechanical conventions, arbitrary intercepts and independence including the constant 1. The characterization of Sturmian words as mechanical is classical. |

### Following the proof in Lean

The table above lists the conclusions. These links follow the arguments in reading order. Names are given within the linked modules.

| Section | Mathematical step | Lean declarations |
| --- | --- | --- |
| §1 | Identify the relevant field, the local rule and the simultaneous criterion | [`digit_local_iff`, `digit_agreement`, `finite_tails_simultaneous`](../../Proofs/NumberTheory/TailCharacterization.lean) and the [printed definitions](MorphicStatements.txt) |
| §2.1 | Turn concatenations into Laurent tuples and compare completions | [`lemma_2_2`](../../Proofs/NumberTheory/CobhamConcatenations.lean), [`no_laurent_separation`, `laurent_tails`](../../Proofs/NumberTheory/CobhamLaurentPlaces.lean) and [`laurent_descent`, `finite_list_criterion`](../../Proofs/NumberTheory/CobhamAgreement.lean) |
| §2.2 | Select independent coordinates and a lattice of exponent sequences | [`select_coordinates`, `prepare_coordinates`](../../Proofs/NumberTheory/CobhamCoordinates.lean), [`exponent_lattice`, `laurent_nonzero`](../../Proofs/NumberTheory/CobhamRank.lean) and [`clear_moving`, `finite_lattice`, `no_moving_separation`](../../Proofs/NumberTheory/MovingPowers.lean) |
| §2.2 | Pivot, translate and apply the Subspace Theorem | [`least_estimate`, `pivot_bound`](../../Proofs/NumberTheory/CobhamPivot.lean), [`choose_boxes`](../../Proofs/NumberTheory/CobhamBoxes.lean), [`row_independent`, `row_gain`](../../Proofs/NumberTheory/CobhamRows.lean) and [`number_field_subspace`](../../Proofs/NumberTheory/CobhamComplete.lean) |
| §3 | Estimate the first visits and deduce finiteness | [`visit_count`, `growth_by_visits`, `state_collision`, `exponential_of_infinite_tails`, `finite_tails_of_places`](../../Proofs/NumberTheory/DistinctTails.lean) |
| §4.1 | Control both ends, locate a crossing and count coded factors | [`lead_cycle`, `cycle_growth`, `stable_left`, `end_representatives`](../../Proofs/NumberTheory/MorphicEnds.lean), [`crossing`, `quadratic`](../../Proofs/NumberTheory/MorphicFactors.lean) and [`morphic_coded_quadratic`](../../Proofs/NumberTheory/MorphicTails.lean) |
| §4.1 | Choose growing scales, present the prefixes and bound the tails | [`incidence_growth`, `scale`, `morphic_prefixes`](../../Proofs/NumberTheory/Cobham.lean), [`presented_morphic`](../../Proofs/NumberTheory/CobhamTransfer.lean) and [`presented_polynomial`, `morphic_finite_tails`](../../Proofs/NumberTheory/MorphicTails.lean) |
| §4.2 | Mark, jump and evaluate | [`spare_scale`, `mark_vertices`](../../Proofs/NumberTheory/BlockMarks.lean), [`returns_commute`, `dictionary`](../../Proofs/NumberTheory/BlockArcs.lean), [`compress`](../../Proofs/NumberTheory/BlockCompression.lean) and [`block_identity`, `route_mem`](../../Proofs/NumberTheory/BlockEvaluation.lean) |
| §4.3 | Clear all binomials and compare the different endpoints to one cut | [`binomials_bounds`, `combined_mem`](../../Proofs/NumberTheory/BlockDenominators.lean) and [`cut_bound`, `common_tails_bounded`](../../Proofs/NumberTheory/CommonCuts.lean) |
| §§5.1–5.2 | Recover deterministic greedy states and propagate equality through extension graphs | [`greedy_states`, `greedy_dichotomy`](../../Proofs/NumberTheory/GreedyComplexity.lean), [`integral_of_greedy_one`](../../Proofs/NumberTheory/GreedyOne.lean) and [`Dendric.difference`, `Dendric.chains`, `dendric_transcendence`](../../Proofs/NumberTheory/Dendric.lean) |
| §5.3 and Appendix A | Find early markers, obtain agreement and descend the common fixed point | [`early_marker`, `presentation`, `common_fixed`, `undo`, `constant_of_agreement`](../../Proofs/NumberTheory/ArnouxRauzy.lean), [`agreement_of_places`](../../Proofs/NumberTheory/ArnouxPlaces.lean) and [`letter_independence`](../../Proofs/NumberTheory/CobhamComplete.lean) |
| §6 | Approximate phases from both sides of one jump | [`translate_difference`, `torus_annihilator`, `linear_orbit`](../../Proofs/NumberTheory/TorusClosure.lean), [`avoid_phases`, `isolated_phase`](../../Proofs/NumberTheory/SlopePhases.lean) and [`both_sides`, `isolated_digits`](../../Proofs/NumberTheory/MechanicalJump.lean) |
| §6 | Amplify the two digit changes through a long match | [`isolated_pair`, `zero_coeff_of_states`, `sturmian_pairwise`](../../Proofs/NumberTheory/SturmianIndependence.lean) |

The two versions of §2 use the same translated forms. For the fixed list the exponent lattice is known before choosing the precision. For moving powers one first clears denominators over the full algebra of linearly bounded powers and only then selects a finite lattice. The proof in §4.1 uses the agreement argument over the field containing the value before descending to the field of the coded digits.

### Conventions and comparison with the paper

The morphic hypothesis in [`CobhamTargets`](../../Proofs/NumberTheory/CobhamTargets.lean) requires each letter to occur and each substituted prefix to be a prefix. The argument with a prefix containing all letters in (4.1) guarantees that the images exhaust the word, including when some images are empty. The incidence matrix has one row per source letter. [`InShift`](../../Proofs/NumberTheory/ArnouxRauzy.lean) requires each prefix to occur inside some substituted letter. This is equivalent to the language condition of §5.3. Agreement for positions at most $4n$ suffices for the direct proof.

The formal compression argument takes $s=\lfloor n/3\rfloor$. From $p(n)\le Cn$ it gets $p(3s)\le 5Cs$ and marks the position $s^2$ as well as the initial and branching vertices. It uses the same commutation identity as §4.2. To compare different component endpoints, the bounds in [CommonCuts](../../Proofs/NumberTheory/CommonCuts.lean) refer each approximation to the common cut $Bs$.



* `complexity w n` counts the distinct maps $r\mapsto w(i+r)$ on
  $\{0,\ldots,n-1\}$ for all $i\ge0$. The range is finite in these
  statements. The empty factor contributes one at $n=0$.
  `LowComplexity` asks for an integer $C$ such that for every $L$ there
  is an $n\ge L$ with $p(n)\le Cn$. This is equivalent to finite liminf
  of $p(n)/n$ for positive lengths. An integer strictly above the liminf
  works in one direction and the good lengths give a subsequence in the
  other. `CommonLinear` puts the choice of $n$ before the component index.
* `TailCriterion` uses $T_j=\sum_{k\ge0}d_{j+k}\beta^{-k}$. It equates
  algebraicity of $T_0$, finiteness of the tail range and determination
  by a fixed finite initial block, allowing length zero. In the algebraic
  case `DigitAgreement` gives $T_0\in F=\mathbb Q(\beta^{-1},\{d_j\})$
  and `HasSum` in the completion at every absolute value of $F$ where
  $|\beta^{-1}|_v<1$. For sums, $d$ denotes the combined digits.
* The greedy input is any real sequence satisfying $r_0=y$ and
  $r_{i+1}=\beta r_i-\lfloor\beta r_i\rfloor$. These equations determine
  all the remainders. The digits are integers. The alternatives are a
  positive period after a finite prefix and `Tendsto` of $p(n)/n$ to
  $+\infty$. The initial series value in this indexing is $\beta y$.
* `Dendric` represents the two vertex classes at a factor $P$ by
  $aP$ and $Pb$, and the edges by $aPb$. Connectedness is expressed
  by constancy of every labeling by truth values agreeing across edges.
  Every left vertex has a neighbor. The edge count plus one equals the
  total vertex count. This is the finite tree condition, including at
  the empty factor. In a minimal shift every forward word has the full
  language, so the word-level theorem applies. Identification of specific
  shifts as dendric uses the references in the paper.
* `rotationWord` takes consecutive differences of floors or ceilings of
  $\rho_i+n\alpha_i$ with $\alpha_i\in(0,1)$. The Boolean choice is
  independent for each index. `SeparateSlopes` requires every slope to
  be irrational and each triple $1,\alpha_i,\alpha_j$ for $i\ne j$ to
  be rationally independent. This also handles a single slope.
  `Option I` includes $1$ at `none` and each series at `some i`.
  The scalar field in the conclusion is `algebraicClosure ℚ ℂ`.


### A direct proof of Lemma 4.1

The manuscript and Lean use the same direct argument. [MorphicEnds](../../Proofs/NumberTheory/MorphicEnds.lean) first discards transient letters after a fixed delay. Following the first surviving letter is eventually periodic with fixed period. On each cycle the leading block is unchanged or grows by at least one letter per return. Inducting on $n$ shows that prefixes of length $n$ stabilize periodically after $O(n)$ levels. Reversal handles suffixes.

[MorphicFactors](../../Proofs/NumberTheory/MorphicFactors.lean) descends the substitution until the factor meets a cut. One of finitely many templates, one of $O(n)$ levels, and one offset in $0,\ldots,n$ determine the factor. This proves the required quadratic estimate directly. The spectral radius ensures that iterates of a prefix containing all the letters exhaust the fixed point.

The local port of [Ralf Stephan's number-field Subspace Theorem](../SubspacePort.md) retains the original copyright notices and [Apache 2.0 licence](../../Proofs/NumberTheory/Subspace-LICENSE.txt). The three audits give [147 Cobham reports](CobhamAxioms.txt), [115 finite-tail reports](FiniteTailAxioms.txt) and [27 reports for the extension](MorphicStatements.txt). Each list is a subset of `propext`, `Classical.choice` and `Quot.sound`.

### Concatenations and block images

The [inspection commands](Inspection.txt) and [54 additional axiom reports](Extensions.txt) cover the following results.

| Paper | Lean declarations and scope |
| --- | --- |
| After Lemma 2.2 | [no_templates](../../Proofs/NumberTheory/SquareTemplates.lean) excludes a decomposition of the square indicator by bounded lists of words. This observation concerns literal concatenations only. |
| Theorem 7.1 | [block_image_unique](../../Proofs/NumberTheory/ImageStreams.lean) and [morphic_block_image](../../Proofs/NumberTheory/MorphicBlockImages.lean). The source substitution may erase letters. Every output block must be nonempty. |
| Theorem 7.2 | [BinaryTower](../../Proofs/NumberTheory/BinaryTower.lean) constructs the marked stream. [TowerCuts](../../Proofs/NumberTheory/TowerCuts.lean) descends from three cuts. [algebraic_iff](../../Proofs/NumberTheory/TowerCriterion.lean) compares periodic values. Only [radix_algebraic_iff](../../Proofs/NumberTheory/TowerRadix.lean) requires conventional integer-base digits. |

## Checking the sources

See the [verification instructions](../../VERIFY.md) for the combined repository or download the [individual ZIP](../../docs/2026-12-14/finite-tails.zip) for the independent check.
