import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.Map

/-! P626: the order argument used after exchanging the two sides of a loop.
The hypotheses concern the joint sample law. No finite-measure or moment
assumption is needed, and the good events need not be Borel. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace CriticalFK.P626

variable {Ω A : Type*} [MeasurableSpace Ω] [PartialOrder A]
  {μ : Measure Ω} {T : Ω → Ω} {inside outside : Ω → A}

/-- Almost-sure domination becomes equality under a nonsingular exchange of
the two observations. This applies to measures as well as to total lengths. -/
theorem ae_eq_of_exchange
    (hT : Measure.QuasiMeasurePreserving T μ μ)
    (hdom : ∀ᵐ x ∂μ, inside x ≤ outside x)
    (hin : ∀ᵐ x ∂μ, inside (T x) = outside x)
    (hout : ∀ᵐ x ∂μ, outside (T x) = inside x) :
    inside =ᵐ[μ] outside := by
  filter_upwards [hdom, hT.ae hdom, hin, hout] with x hx hTx hi ho
  exact le_antisymm hx (by simpa only [hi, ho] using hTx)

/-- Invariance of the joint law is a sufficient special case. -/
theorem ae_eq_of_invariant_exchange
    (hT : Measurable T) (hlaw : μ.map T = μ)
    (hdom : ∀ᵐ x ∂μ, inside x ≤ outside x)
    (hin : ∀ᵐ x ∂μ, inside (T x) = outside x)
    (hout : ∀ᵐ x ∂μ, outside (T x) = inside x) :
    inside =ᵐ[μ] outside := by
  apply ae_eq_of_exchange ⟨hT, ?_⟩ hdom hin hout
  rw [hlaw]

/-- The same nonsingular change of samples transfers existence of a one-sided
limit. The existence predicate is kept separate from the value of a total
selector, whose fallback need not be a genuine limit. -/
theorem ae_both_of_exchange {goodIn goodOut : Ω → Prop}
    (hT : Measure.QuasiMeasurePreserving T μ μ)
    (hgood : ∀ᵐ x ∂μ, goodIn x)
    (hexchange : ∀ᵐ x ∂μ, goodIn (T x) → goodOut x) :
    ∀ᵐ x ∂μ, goodIn x ∧ goodOut x := by
  filter_upwards [hgood, hT.ae hgood, hexchange] with x hx hTx he
  exact ⟨hx, he hTx⟩

end CriticalFK.P626

#print axioms CriticalFK.P626.ae_eq_of_exchange
#print axioms CriticalFK.P626.ae_eq_of_invariant_exchange
#print axioms CriticalFK.P626.ae_both_of_exchange
