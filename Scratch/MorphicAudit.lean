import Proofs.NumberTheory.MorphicTails

-- The substituted prefixes need only be prefixes. Spectral growth
-- forces exhaustion of the word even for erasing substitutions.
#print Cobham.Begins
#print Cobham.incidence
#print Cobham.factorAt
#print Cobham.complexity
#print Cobham.tailSeries
#print Cobham.digitTails
#print Cobham.LocallyDetermined
#print Cobham.DigitAgreement
#print Cobham.TailCriterion
#check Cobham.Morphic.end_representatives
#check Cobham.morphic_coded_quadratic
#check Cobham.morphic_finite_tails
#check Cobham.spectral_cobham

-- Include all transitive axiom dependencies of the results above and their helpers.
#print axioms Cobham.discount_at_place
#print axioms Cobham.no_separation_at
#print axioms Cobham.varying_route_mem
#print axioms Cobham.Morphic.split
#print axioms Cobham.Morphic.single
#print axioms Cobham.Morphic.append
#print axioms Cobham.Morphic.cons
#print axioms Cobham.Morphic.death_bound
#print axioms Cobham.Morphic.lead_empty
#print axioms Cobham.Morphic.first_block
#print axioms Cobham.Morphic.lead_iter
#print axioms Cobham.Morphic.lead_cycle
#print axioms Cobham.Morphic.cycle_growth
#print axioms Cobham.Morphic.next_take
#print axioms Cobham.Morphic.stable_left
#print axioms Cobham.Morphic.reverse_iter
#print axioms Cobham.Morphic.repeat_period
#print axioms Cobham.Morphic.end_representatives
#print axioms Cobham.Morphic.locate
#print axioms Cobham.Morphic.cut_eq
#print axioms Cobham.Morphic.crossing
#print axioms Cobham.Morphic.in_prefix
#print axioms Cobham.Morphic.quadratic
#print axioms Cobham.morphic_quadratic
#print axioms Cobham.morphic_coded_quadratic
#print axioms Cobham.presented_polynomial
#print axioms Cobham.morphic_finite_tails
