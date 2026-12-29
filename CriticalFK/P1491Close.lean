import CriticalFK.P1491Law
import CriticalFK.P1491Fine
import CriticalFK.P1491Inner
import CriticalFK.P1490

/-! P1491: `InnerLaw` is proved from the extraction and the main limit; both goals from the four statements `Caught`, `MainLimit`,
`StartLimit`, `Compare`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1491
open I01 P579

/-- For most regular samples the step of the disk in use is regular. -/
theorem fine_tight (hd : Drawing) (hC : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ)
    (hL : MainLimit) (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign) (he : e.Valid d) (hh : e.hasHelper = true) (hδ : δ.Valid)
    (η : ℝ≥0) (hη : 0 < η) : ∃ a > 0, ∀ᶠ r : ℝ in atTop,
      pairedLaw red e δ r (unitPerimeter r) {w | Tested e r (unitPerimeter r) w.2 ∧ ¬ Fine e a r w.2} ≤ η := by
  have hη2 : 0 < η/2 := half_pos hη
  obtain ⟨a, ha, h1⟩ := tight (Q := fun r w _ _ _ ε => ∀ ε' > 0, ε' ≤ ε → Fine e ε' r w.2) (hC red d e δ he hδ)
    (fun r w J h i ε ε' hle H x hx hx' => H x hx (hx'.trans hle)) (fine_eventual hL hd he hh) hη2
  refine ⟨a, ha, ?_⟩
  filter_upwards [h1, (P1490.GapLaw_of red d e δ he hδ).2.1 _ hη2] with r g1 g2
  refine small_two (fun w hw => ?_) g1 g2
  by_cases hc : ∃ J h, Coloured.joinedAt red w.2.main.2 = some J ∧ ChartFor red w.1 w.2 J h
  · obtain ⟨J, h, hJ, hCh⟩ := hc
    exact .inl ⟨J, h, (), hJ, hCh, hw.1, fun H => hw.2 (H a ha le_rfl)⟩
  · exact .inr hc

theorem inner_law (hd : Drawing) (hC : ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid → Caught red e δ)
    (hL : MainLimit) : InnerLaw :=
  inner_law_of fun red d e δ he hh hδ η hη => fine_tight hd hC hL red d e δ he hh hδ η hη

end CriticalFK.P1491
