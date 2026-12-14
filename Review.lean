
import Proofs.NumberTheory.CobhamConcatenations

-- Display both the resulting declarations and the definitions that
-- determine the mathematical scope, before auditing the proofs.
#print Cobham.GeneralizedCobham
#print Cobham.ArnouxTranscendence
#print Cobham.LetterIndependence
#print Cobham.incidence
#print Cobham.Begins
#print ArnouxRauzy.InShift
#print ArnouxRauzy.block
#print Cobham.letterSeries
#check Cobham.algebraic_base_theorems
#check Cobham.spectral_cobham
#check Cobham.algebraic_digit_cobham
#check Cobham.arnoux_digits
#check Cobham.presented_dichotomy

#print Cobham.IsPlace
#print Cobham.LaurentTuple
#print Cobham.FiniteList
#print Cobham.LaurentPrefixes
#check Cobham.finite_list_criterion
#check Cobham.theorem_2_1
#check Cobham.lemma_2_2

#print axioms Cobham.scale
#print axioms Cobham.decompose
#print axioms Cobham.prefix_scales
#print axioms Cobham.expansion
#print axioms Cobham.incidence_growth
#print axioms Cobham.morphic_prefixes
#print axioms Cobham.pivot_triangular
#print axioms Cobham.independent_shifts
#print axioms Cobham.product_estimate
#print axioms ArnouxRauzy.block_bounds
#print axioms ArnouxRauzy.switch_bound
#print axioms ArnouxRauzy.switches
#print axioms ArnouxRauzy.conjugacy
#print axioms ArnouxRauzy.early_marker
#print axioms ArnouxRauzy.presentation
#print axioms ArnouxRauzy.common_fixed
#print axioms ArnouxRauzy.undo
#print axioms ArnouxRauzy.constant_of_agreement
#print axioms ArnouxRauzy.agreement_of_places
#print axioms ArnouxRauzy.constant_of_places
#print axioms Cobham.presented_morphic
#print axioms Cobham.presented_arnoux
#print axioms Cobham.series_summable
#print axioms Cobham.equal_of_bounded
#print axioms Cobham.outside_field
#print axioms Cobham.morphic_obstruction
#print axioms Cobham.arnoux_obstruction
#print axioms Cobham.residual
#print axioms Cobham.original_bound
#print axioms Cobham.separated_tail
#print axioms Cobham.word_height
#print axioms Cobham.word_places
#print axioms Cobham.separation
#print axioms Cobham.letter_sum
#print axioms Cobham.independence_of_transcendence
#print axioms Cobham.joint_reduction
#print axioms Cobham.quotient_torsion_free
#print axioms Cobham.exponent_lattice
#print axioms Cobham.gap_limit
#print axioms Cobham.laurent_nonzero
#print axioms Cobham.common_denominator
#print axioms Cobham.select_coordinates
#print axioms Cobham.power_sum
#print axioms Cobham.translated_nonzero
#print axioms Cobham.escapes_subspaces
#print axioms Cobham.prepare_coordinates
#print axioms Cobham.polynomial_representation
#print axioms Cobham.evaluation_height
#print axioms Cobham.exponent_bound
#print axioms Cobham.shift_mem
#print axioms Cobham.clear_template
#print axioms Cobham.clear_residual
#print axioms Cobham.prepare_forms
#print axioms Cobham.prepared_reduction
#print axioms Cobham.place_zpow
#print axioms Cobham.absorb_constant
#print axioms Cobham.translate_product
#print axioms Cobham.restricted_le_height
#print axioms Cobham.restricted_unit
#print axioms Cobham.place_le_height
#print axioms Cobham.local_upper
#print axioms Cobham.local_lower
#print axioms Cobham.least_term
#print axioms Cobham.least_estimate
#print axioms Cobham.pivot_bound
#print axioms Cobham.choose_precision
#print axioms Cobham.normalized_estimate
#print axioms Cobham.coordinate_nonzero
#print axioms Cobham.rank_positive
#print axioms Cobham.savings_of_prepared
#print axioms Cobham.cube_ratio
#print axioms Cobham.choose_boxes
#print axioms Cobham.Boxes.translated_sum
#print axioms Cobham.Boxes.row_gain
#print axioms Cobham.Boxes.row_entry
#print axioms Cobham.Boxes.row_independent
#print axioms Cobham.triangular_duals
#print axioms Cobham.coordinate_duals
#print axioms Cobham.approximation_eq
#print axioms Cobham.restricted_mono
#print axioms Cobham.restricted_prod
#print axioms Cobham.restricted_mul
#print axioms Cobham.restricted_div
#print axioms Cobham.restricted_exp
#print axioms Cobham.different_places
#print axioms Cobham.restricted_discount
#print axioms Cobham.height_le_restricted
#print axioms Cobham.Boxes.forms_independent
#print axioms Cobham.Boxes.rowSize_nonneg
#print axioms Cobham.Boxes.rowSize_bound
#print axioms Cobham.Boxes.numerator_bound
#print axioms Cobham.box_saving
#print axioms Cobham.Boxes.dimension
#print axioms Cobham.Boxes.avoid
#print axioms Cobham.Boxes.entries_nonzero
#print axioms Cobham.Boxes.integral
#print axioms Cobham.Boxes.entry_height
#print axioms Cobham.Boxes.denominator_bound
#print axioms Cobham.Boxes.approximation_bound
#print axioms Cobham.normalize_product
#print axioms Cobham.approximation_formula
#print axioms Cobham.prepared_refutes_subspace
#print axioms Cobham.subspace_reduction
#print axioms Cobham.targets_of_subspace
#print axioms Height.finiteSupSupport
#print axioms NumberField.exists_finset_submodule_of_approxProd_le
#print axioms Cobham.number_field_subspace
#print axioms Cobham.no_prepared_forms
#print axioms Cobham.algebraic_base_theorems
#print axioms Cobham.generalized_cobham
#print axioms Cobham.arnoux_transcendence
#print axioms Cobham.letter_independence
#print axioms Cobham.no_disagreement
#print axioms Cobham.presented_dichotomy
#print axioms Cobham.algebraic_digit_cobham
#print axioms Cobham.count_weight
#print axioms Cobham.eigenweight_of_radius
#print axioms Cobham.spectral_cobham
#print axioms Cobham.arnoux_digits
#print axioms Cobham.all_scales
#print axioms Cobham.FiniteList.bounds
#print axioms Cobham.map_combination
#print axioms Cobham.LaurentPrefixes.map
#print axioms Cobham.primes_above
#print axioms Cobham.extend_integral
#print axioms Cobham.ListBounds.extend_field
#print axioms Cobham.signed_linear
#print axioms Cobham.include_length
#print axioms Cobham.scale_length
#print axioms Cobham.clear_linear
#print axioms Cobham.laurent_mem
#print axioms Cobham.clear_laurent
#print axioms Cobham.prefix_error
#print axioms Cobham.no_laurent_separation
#print axioms Cobham.laurent_tails
#print axioms Cobham.norm_in_completion
#print axioms Cobham.hasSum_of_bounded_tails
#print axioms Cobham.laurent_descent
#print axioms Cobham.finite_list_criterion
#print axioms Cobham.monomial_substitution
#print axioms Cobham.combination_eq
#print axioms Cobham.generatedField
#print axioms Cobham.theorem_2_1
#print axioms Cobham.evaluate_insert
#print axioms Cobham.template_tuple
#print axioms Cobham.value_prefix
#print axioms Cobham.lemma_2_2
