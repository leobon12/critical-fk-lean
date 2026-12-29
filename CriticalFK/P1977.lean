import CriticalFK.P1977Fub
import CriticalFK.P1945Meas
import CriticalFK.P1945Event
import CriticalFK.P1943Ray
import CriticalFK.P1944Plan

/-! P1977: **covariance of the sweep** (`Gap4_of`), the piece `P1944.Gap4` of the plan of P1944. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1977
open S11 P1854

theorem Gap4_known (K : P1940.Known) : CriticalFK.P1944.Gap4 := by
  intro _ Λ h
  have := h.prob
  rw [ae_all_iff]
  intro A
  have ms := P1945.shown_meas h K A
  have mf := P1945.fieldAt_meas h K A
  have mc := P1945.chartOf_meas A.1
  have pX : IsProbabilityMeasure ((Λ.prod tapesLaw).map (P1945.shownAt A)) := (Measure.isProbabilityMeasure_map_iff ms).2 inferInstance
  have pQ : IsProbabilityMeasure (((Λ.prod tapesLaw).map (P1945.shownAt A)).map (P1945.chartOf A.1)) :=
    (Measure.isProbabilityMeasure_map_iff mc.aemeasurable).2 inferInstance
  have a1 : ∀ᵐ p ∂Λ.prod tapesLaw, ∀ (k : ℤ) (D : Window), P227.Tame (P1945.chartOf A.1 (P1945.shownAt A p)) D → ∀ T : Fld D,
      Seen (P1945.chartOf A.1 (P1945.shownAt A p)) T (shift (P1945.fieldAt A p) (k * S10.heightGap)) →
        GoodM (P1945.chartOf A.1 (P1945.shownAt A p)) D k (P1945.fieldAt A p) T := by
    rw [ae_all_iff]
    intro k
    have b := random_ae P201.U6_1a_new (((Λ.prod tapesLaw).map (P1945.shownAt A)).map (P1945.chartOf A.1)) k
    rw [show (gffLaw dWin fun _ => (0:ℝ) * S10.heightGap) = S44.levelLaw 0 by simp [S44.levelLaw]] at b
    have e : (((Λ.prod tapesLaw).map (P1945.shownAt A)).map (P1945.chartOf A.1)).prod (S44.levelLaw 0) =
        (((Λ.prod tapesLaw).map (P1945.shownAt A)).prod (S44.levelLaw 0)).map (Prod.map (P1945.chartOf A.1) id) := by
      rw [← Measure.map_prod_map _ _ mc measurable_id, Measure.map_id]
    rw [e, ← P1945.field_fresh h K A] at b
    exact ae_of_ae_map (ms.prodMk mf) (ae_of_ae_map (mc.prodMap measurable_id).aemeasurable b)
  filter_upwards [a1, P1945.chart_eq h K A] with p hp hc D k T ht hr
  rw [← hc] at hp
  exact twin_of ht.fits (hp k D ht T (seen_of ht.fits hr.scalar))

/-- **Covariance of the sweep.** -/
theorem Gap4_of (h1 : CriticalFK.S44.P5_3) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return) (h5 : CriticalFK.S44.Q17_clock) :
    CriticalFK.P1944.Gap4 := Gap4_known (P1940.known_of h1 P1943.tour_unique h3 h4 h5)

end CriticalFK.P1977
#print axioms CriticalFK.P1977.Gap4_of
