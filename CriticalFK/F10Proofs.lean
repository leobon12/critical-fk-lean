import CriticalFK.F10Allocation
import CriticalFK.F10RecordBound
import CriticalFK.F10Normalization
import CriticalFK.F10DiskFixedPoint
import CriticalFK.F10BarrierIntegral
import CriticalFK.F10RealRecords
import CriticalFK.F10LandingSingularity
import CriticalFK.F10BarrierSmallMoves
import CriticalFK.F10WordCharacteristic
import CriticalFK.F10RawSpectral
import CriticalFK.F10BarrierSuperharmonic
import CriticalFK.F10RecordsBound
import CriticalFK.F10RangeBins

/-!
Complete proofs for F10: Lemmas 11.6 and 11.8, normalization, the allocation
error, and the discrete barrier input. This module does not import the statement
file. Exact statement-type checks are in `F10Verification`; the declarations
below audit the analytic and probabilistic proof chains.
-/
open scoped ENNReal
namespace CriticalFK.F10

example (s : ℕ) :
    atypicalAllocationMass s ≤ ENNReal.ofReal (2 * Real.exp (-(s : ℝ) / 8)) :=
  atypical_allocation_bound s

#print axioms atypical_allocation_bound
#print axioms tsum_prod_fin
#print axioms columnsMass_eq_prod
#print axioms columnsMass_le_prod
#print axioms wordWeight_sum
#print axioms wordMass_mono
#print axioms wordMass_le_one
#print axioms recordIn_iff_first_descent
#print axioms firstLandingMass_barrier_bound
#print axioms firstLandingMass_iSup_barrier_bound
#print axioms recordBarrier_antitone
#print axioms firstLandingMass_le_barrier_ratio
#print axioms point_mass_one_large_move
#print axioms wordMass_exists_fin_le
#print axioms point_mass_large_move
#print axioms wordMass_cons
#print axioms wordMass_landingEvent
#print axioms landingEvent_barrier_bound
#print axioms recordIn_iff_landingEvent
#print axioms recordBarrier_ratio_le
#print axioms descending_record_bound_of_superharmonic
#print axioms nbCumulative_complement
#print axioms tsum_nbKernel
#print axioms diskStep_sum
#print axioms diskCoeff_sum
#print axioms rawWeight_sum
#print axioms diskCoeff_fixed
#print axioms diskCoeff_unique_normalized
#print axioms barrierIntegral_intervalIntegrable
#print axioms barrierIntegral_strict_negative
#print axioms descending_record_bound_from_eventual_superharmonic
#print axioms scaled_landingSingularPart_le
#print axioms power_barrier_quadratic_remainder
#print axioms accelerated_small_moves_bound
#print axioms diskCoeff_spectral_formula
#print axioms diskCoeff_asymptotic
#print axioms rawWeight_negative_spectral
#print axioms rawWeight_nonnegative_spectral
#print axioms diskLoopResidual_eq_zero
#print axioms spectralCoeff_fixed
#print axioms rawWeight_negative_asymptotic_unshifted
#print axioms rawWeight_positive_asymptotic_unshifted
#print axioms rawWeight_firstMoment_asymmetry_summable
#print axioms symmetric_barrier_generator_limit
#print axioms halfKernel_integral_zero
#print axioms cauchyKernel_integral_negative
#print axioms asymmetric_barrier_generator_limit
#print axioms eventual_recordBarrier_superharmonic
#print axioms descending_record_bound
#print axioms descending_records_bound
#print axioms raw_charFun_small_decay
#print axioms raw_pointMass_logarithmic
#print axioms raw_pointMass_chunkScale_sixteen
#print axioms wordMass_exponential_maximal
#print axioms truncated_mgf_logarithmic
#print axioms truncated_pointMass_range
#print axioms rawWeight_tail_supremum
#print axioms range_cutoff_exponential_bound
#print axioms raw_pointMass_range_power
#print axioms point_mass_range_bin_bound
#print axioms point_mass_range_bins_bound
end CriticalFK.F10
