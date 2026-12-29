import CriticalFK.P787Disk
import CriticalFK.P787Cut

/-! P787: `Gap3` of P605. The disk is read by the absolute height `h = edge + M` instead of the height `M` above the circle; the
samples whose maximum is close to the circle are discarded and cost at most `2 * badMass`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P787
open S49 P605
open P616 (dil)

/-! ## The comparison -/

theorem Gap3_of : P605.Gap3 := by
  intro b hb K m l R _ _ hl hKR
  have hae := ae_centredDisk hb K hl
  refine ⟨⟨_, (measurable_disk hb.1 K l).comp (measurable_up hb.1 l), hae⟩, fun F hF hF1 hs => ?_⟩
  have e : ∫⁻ p, F (centredDisk K l p) ∂polarLaw = ∫⁻ x, full b K l F x ∂base m :=
    (lintegral_congr_ae (hae.mono fun p hp => congrArg F hp)).trans (int_disk hb.1 l m hF hs)
  rw [e, cutIntegral_eq hb.1 hKR m l hF, badMass_eq hb.1]
  constructor
  · rw [← mul_add, ← lintegral_add_left (measurable_kept hb.1 l R hF)]
    refine mul_le_mul_right (lintegral_mono fun x => ?_) 2
    unfold full kept bad
    by_cases h : good b l R (x.1, x.2.2) (collar x.2.1)
    · rw [ite_eq_left h, ite_eq_left h, add_zero]; split_ifs <;> simp
    · rw [ite_eq_right h, ite_eq_right h, zero_add]; split_ifs <;> simp [hF1]
  · refine le_add_right (mul_le_mul_right (lintegral_mono fun x => ?_) 2)
    unfold full kept
    by_cases h : good b l R (x.1, x.2.2) (collar x.2.1)
    · rw [ite_eq_left h, ite_eq_left (show edge b l (collar x.2.1) < x.2.2 from h.1)]
    · rw [ite_eq_right h]; simp

end CriticalFK.P787
