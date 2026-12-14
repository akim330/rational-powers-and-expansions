import Proofs.NumberTheory.TailConsequences
import Proofs.NumberTheory.BlockMarks
import Proofs.NumberTheory.BlockArcs
import Proofs.NumberTheory.BlockCompression
import Proofs.NumberTheory.BlockEvaluation
import Proofs.NumberTheory.BlockDenominators
import Proofs.NumberTheory.CommonCuts
import Proofs.NumberTheory.FiniteTails
import Proofs.NumberTheory.GreedyComplexity
import Proofs.NumberTheory.Dendric
import Proofs.NumberTheory.TorusClosure
import Proofs.NumberTheory.SlopePhases
import Proofs.NumberTheory.MechanicalBlocks
import Proofs.NumberTheory.MechanicalJump
import Proofs.NumberTheory.WeightedTails
import Proofs.NumberTheory.SturmianIndependence
import Proofs.NumberTheory.TailCharacterization
import Proofs.NumberTheory.GreedyOne

-- The new targets have no list, place, separation or compression
-- assumption. Print the definitions of their nonstandard predicates
-- alongside the statements so the quantifiers can be checked directly.
#print Cobham.factorAt
#print Cobham.complexity
#print Cobham.LowComplexity
#print Cobham.CommonLinear
#print Cobham.tailSeries
#print Cobham.digitTails
#print Cobham.LocallyDetermined
#print Cobham.DigitAgreement
#print Cobham.TailCriterion
#check Cobham.compress
#check Cobham.common_tails_bounded
#check Cobham.finite_tails
#check Cobham.finite_tails_simultaneous
#check Cobham.weighted_tail_iff
#check Cobham.greedy_dichotomy
#check Cobham.rational_base_one
#check Cobham.three_halves_one
#print Cobham.factors
#print Cobham.center
#print Cobham.extensionConnected
#print Cobham.Dendric
#check Cobham.dendric_transcendence
#print Cobham.SeparateSlopes
#print Cobham.reading
#print Cobham.rotationWord
#print Cobham.slopeValue
#check Cobham.sturmian_pairwise
#check Cobham.sturmian_independence

-- Inspect the imported statements so the distinction between the
-- fixed-list and moving-prefix hypotheses is visible in one place.
#print Cobham.slowFactors
#print Cobham.MovingPrefixes
#check Cobham.finite_list_tail_iff
#check Cobham.moving_prefix_tails
#check Cobham.constant_of_connected_tails
#check Cobham.greedy_periodic_of_finite
#print axioms ArnouxRauzy.matched_growth
#print axioms ArnouxRauzy.finite_product
#print axioms ArnouxRauzy.matched_product
#print axioms ArnouxRauzy.agreement_of_places
#print axioms ArnouxRauzy.constant_of_places
#print axioms Cobham.finite_lattice
#print axioms Cobham.clear_moving
#print axioms Cobham.impossible_saving
#print axioms Cobham.no_moving_separation
#print axioms Cobham.segment_of_factor
#print axioms Cobham.visit_count
#print axioms Cobham.growth_by_visits
#print axioms Cobham.state_collision
#print axioms Cobham.arch_by_visits
#print axioms Cobham.exponential_of_infinite_tails
#print axioms Cobham.finite_tails_of_places
#print axioms Cobham.tailSeries_eq
#print axioms Cobham.field_of_finite_tails
#print axioms Cobham.finite_series_of_bounds
#print axioms Cobham.finite_list_tail_iff
#print axioms Cobham.moving_prefix_tails
#print axioms Cobham.digits_periodic_of_finite
#print axioms Cobham.greedy_periodic_of_finite
#print axioms Cobham.determined_of_finite
#print axioms Cobham.constant_of_connected_tails
#print axioms Cobham.factor_eq_iff
#print axioms Cobham.slide_factor
#print axioms Cobham.complexity_mono
#print axioms Cobham.spare_scale
#print axioms Cobham.mark_vertices
#print axioms Cobham.Marking.propagate
#print axioms Cobham.Marking.next
#print axioms Cobham.Marking.arc_size
#print axioms Cobham.Marking.arc_word
#print axioms Cobham.Marking.truncate
#print axioms Cobham.Marking.returns_commute
#print axioms Cobham.Marking.dictionary
#print axioms Cobham.slice_size
#print axioms Cobham.slice_split
#print axioms Cobham.get_marking
#print axioms Cobham.idle_route
#print axioms Cobham.Marking.jump
#print axioms Cobham.Marking.trace
#print axioms Cobham.compress
#print axioms Cobham.block_append
#print axioms Cobham.block_split
#print axioms Cobham.block_identity
#print axioms Cobham.choose_offsets
#print axioms Cobham.offset_mem
#print axioms Cobham.route_mem
#print axioms Cobham.binomials_mem
#print axioms Cobham.binomials_bounds
#print axioms Cobham.block_bounds
#print axioms Cobham.combined_mem
#print axioms Cobham.value_bound
#print axioms Cobham.cut_bound
#print axioms Cobham.common_tails_bounded
#print axioms Cobham.working_scales
#print axioms Cobham.parallel_count
#print axioms Cobham.finite_parallel
#print axioms Cobham.tail_hasSum
#print axioms Cobham.tail_recurrence
#print axioms Cobham.tail_field
#print axioms Cobham.simultaneous_tail_iff
#print axioms Cobham.finite_tail_iff
#print axioms Cobham.greedy_states
#print axioms Cobham.complexity_map
#print axioms Cobham.finite_alphabet_iff
#print axioms Cobham.low_of_not_superlinear
#print axioms Cobham.series_of_states
#print axioms Cobham.greedy_dichotomy
#print axioms Cobham.center_count
#print axioms Cobham.Dendric.difference
#print axioms Cobham.Dendric.low
#print axioms Cobham.factor_of_segment
#print axioms Cobham.Dendric.chains
#print axioms Cobham.dendric_transcendence
#print axioms Cobham.monomial_translate
#print axioms Cobham.translate_difference
#print axioms Cobham.torus_annihilator
#print axioms Cobham.frequency_one
#print axioms Cobham.linear_orbit
#print axioms Cobham.separate_of_joint
#print axioms Cobham.prescribe
#print axioms Cobham.avoid_phases
#print axioms Cobham.isolated_phase
#print axioms Cobham.orbit_lift
#print axioms Cobham.reading_mono
#print axioms Cobham.reading_shift
#print axioms Cobham.reading_one
#print axioms Cobham.rotation_shift
#print axioms Cobham.binary_readings
#print axioms Cobham.rotation_complexity
#print axioms Cobham.reading_stable
#print axioms Cobham.reading_jump
#print axioms Cobham.both_sides
#print axioms Cobham.isolated_digits
#print axioms Cobham.finite_summable
#print axioms Cobham.weighted_sum
#print axioms Cobham.weighted_tail_iff
#print axioms Cobham.weighted_step
#print axioms Cobham.isolated_pair
#print axioms Cobham.one_change
#print axioms Cobham.zero_coeff_of_states
#print axioms Cobham.sturmian_coefficients
#print axioms Cobham.sturmian_pairwise
#print axioms Cobham.sturmian_independence
#print axioms Cobham.digit_recurrence
#print axioms Cobham.digit_local_iff
#print axioms Cobham.digit_agreement
#print axioms Cobham.finite_tails_simultaneous
#print axioms Cobham.finite_tails
#print axioms Cobham.integral_of_greedy_one
#print axioms Cobham.rational_base_one
#print axioms Cobham.three_halves_one
