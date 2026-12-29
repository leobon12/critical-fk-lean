import CriticalFK.F11Chains
import CriticalFK.F11Probability
import CriticalFK.F11FirstFailure
import CriticalFK.F11InitialGrowth
import CriticalFK.F11Records
import CriticalFK.F11Circuits
import CriticalFK.F11Witness

/-! All completed F11 results. This file does not import F11Statement.
The FK realization of the shell-cover and strict-retest inputs remains open;
the abstract reductions here are not an unconditional proof of Lemma 9.2 or
of the initial-growth assertion for the paper's quantiles. -/

namespace CriticalFK.F11

#print axioms upper_chain_bound
#print axioms lower_chain_bound
#print axioms upper_chain_limit
#print axioms lower_chain_limit
#print axioms lower_chain_liminf
#print axioms infinite_lower_comparison
#print axioms shell_events_subsequence
#print axioms shell_covers_subsequence
#print axioms small_surrounding_circuits
#print axioms no_first_failure
#print axioms quantile_growth
#print axioms quantile_growth_ennreal
#print axioms initial_growth
#print axioms initial_growth_ennreal
#print axioms preceding_threshold
#print axioms barrier_amplification
#print axioms arbitrarily_late_records
#print axioms record_scales

end CriticalFK.F11
