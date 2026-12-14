import Proofs.NumberTheory.PeriodicTargets
import Proofs.NumberTheory.ArcConsequences

-- Read the definitions that fix all rounding conventions and the
-- treatment of both endpoints before inspecting the theorem statements.
#print CriticalArc.InArc
#print CriticalArc.generalizedZ
#print CriticalArc.Uniform.BalancedOn
#print CriticalArc.Uniform.Escape
#print CriticalArc.Uniform.width
#print CriticalArc.Uniform.tol
#print CriticalArc.digit
#print Cobham.factorAt
#print Cobham.complexity
#print CriticalArc.recordFactors
#print CriticalArc.phase
#print CriticalArc.misses
#check CriticalArc.escape_of_lt_sq
#check CriticalArc.flatto_lagarias_pollington
#check CriticalArc.infinite_escapes
#check CriticalArc.flatto_lagarias_pollington_half_open
#check CriticalArc.generalizedZ_empty
#check CriticalArc.Uniform.balanced_obstruction
#check CriticalArc.Uniform.two_error_bound
#check CriticalArc.Uniform.no_balanced_errors
#check CriticalArc.Uniform.uniform_escape
#check CriticalArc.Uniform.escape_windows
#check CriticalArc.Uniform.many_escapes
#check CriticalArc.Uniform.logarithmic_escapes

#check CriticalArc.logarithmic_lower
#check CriticalArc.periodic_targets
#check CriticalArc.record_threshold
#check CriticalArc.bounded_remainders
#check CriticalArc.infinite_remainders

-- Include all transitive axiom dependencies of the results above and their helpers.
#print axioms CriticalArc.escape_of_lt_sq
#print axioms CriticalArc.flatto_lagarias_pollington
#print axioms CriticalArc.infinite_escapes
#print axioms CriticalArc.flatto_lagarias_pollington_half_open
#print axioms CriticalArc.generalizedZ_empty
#print axioms CriticalArc.Uniform.balanced_obstruction
#print axioms CriticalArc.Uniform.two_error_bound
#print axioms CriticalArc.Uniform.no_balanced_errors
#print axioms CriticalArc.Uniform.uniform_escape
#print axioms CriticalArc.Uniform.escape_windows
#print axioms CriticalArc.Uniform.many_escapes
#print axioms CriticalArc.Uniform.logarithmic_escapes
#print axioms CriticalArc.Uniform.compare_windows
#print axioms Cobham.discount_at_place
#print axioms Cobham.no_separation_at
#print axioms Cobham.varying_route_mem
#print axioms CriticalArc.Records.integral
#print axioms CriticalArc.Records.natural
#print axioms CriticalArc.Records.contracting
#print axioms CriticalArc.Records.real_eval
#print axioms CriticalArc.Records.initial_height
#print axioms CriticalArc.Records.telescope
#print axioms CriticalArc.Records.remainder_step
#print axioms CriticalArc.Records.bounded_letters
#print axioms CriticalArc.Records.padded
#print axioms CriticalArc.Records.shift_rate
#print axioms CriticalArc.Records.start_bound
#print axioms CriticalArc.Records.real_lower
#print axioms CriticalArc.Records.shift_cancel
#print axioms CriticalArc.Records.prefix_estimates
#print axioms CriticalArc.Records.coordinate_bounds
#print axioms CriticalArc.Records.negative_shift
#print axioms CriticalArc.Records.record_mem
#print axioms CriticalArc.Records.no_records
#print axioms CriticalArc.record_threshold
#print axioms CriticalArc.bounded_remainders
#print axioms CriticalArc.Records.window_rank
#print axioms CriticalArc.Records.one_phase
#print axioms CriticalArc.Records.periodic_count
#print axioms CriticalArc.Records.slope_pos
#print axioms CriticalArc.Records.width_at_scale
#print axioms CriticalArc.Records.periodic_scales
#print axioms CriticalArc.bounded_lift
#print axioms CriticalArc.lift_count
#print axioms CriticalArc.periodic_targets
#print axioms CriticalArc.discrete_log_lower
#print axioms CriticalArc.logarithmic_lower
#print axioms CriticalArc.infinite_remainders
