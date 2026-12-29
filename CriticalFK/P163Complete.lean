import CriticalFK.P163Localized
import CriticalFK.P163LocalCoupling
import CriticalFK.P163FreshCoupling

/-! P163: localized laws, one exact marked coupling, finite fresh iteration,
and countable consistency. No terminal-time or area limit is used. -/
namespace CriticalFK.P163

theorem L5_10f_of (h1 : CriticalFK.S08.E5_1) (h2 : CriticalFK.S08.L5_10e)
    (h3 : CriticalFK.S07.L5_1) (h4 : CriticalFK.S08.L5_10b)
    (h5 : CriticalFK.S08.L5_10d) : CriticalFK.S08.L5_10f := by
  have hlocal : ∀ P b z, S08.ConvergingStarts P b z → S08.LocalCoupling P b z :=
    fun _ _ _ hs => local_coupling_of h1 h2 h3 h4 h5 hs
  exact ⟨bounded_likelihoods_of h2, localized_of h1 h2 h3 h4, hlocal,
    fresh_finite_of h3 h4 hlocal, peeling_projective⟩

#print axioms L5_10f_of

end CriticalFK.P163
