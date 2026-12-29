import CriticalFK.P605Plan
import CriticalFK.P788Inner
import CriticalFK.P788Sphere

/-! P788: the cutoff on the independent sphere costs at most `2 * badMass` (`P605.Gap4`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P788
open S49 P605

variable {K : ℝ} {F : ℝ × Fld (coreWin K) → ℝ≥0∞}

theorem avg_le_one (hF1 : ∀ x, F x ≤ 1) (a : Rad × ℝ) : avg K F a ≤ 1 :=
  (lintegral_mono fun _ => hF1 _).trans (by simp)

/-- **`P605.Gap4`.** -/
theorem Gap4_of : CriticalFK.P605.Gap4 := by
  intro b hb K m l R _ _ _ _ F hF hF1 hFs
  have hS := sphere_eq (K := K) m hF hFs
  have hC : cutIntegral K m l R b F (independent K) =
      2 * ∫⁻ a, ∫⁻ c, (if good b l R a c then avg K F a else 0) ∂collarLaw ∂radHeight m := by
    unfold cutIntegral
    simp only [inner_eq b hb l R hF]
  rw [hS, hC]
  constructor
  · refine le_add_right ?_
    gcongr with a
    calc ∫⁻ c, (if good b l R a c then avg K F a else 0) ∂collarLaw
        ≤ ∫⁻ _, avg K F a ∂collarLaw := lintegral_mono fun c => by dsimp only; split_ifs <;> simp
      _ = avg K F a := by simp
  · have hbad : Measurable fun a : Rad × ℝ =>
        ∫⁻ c, (if good b l R a c then 0 else 1 : ℝ≥0∞) ∂collarLaw :=
      Measurable.lintegral_prod_right' (f := fun p : (Rad × ℝ) × Collar =>
        (if good b l R p.1 p.2 then 0 else 1 : ℝ≥0∞))
        (Measurable.ite (measurableSet_good b hb l R) measurable_const measurable_const)
    unfold badMass
    rw [← mul_add, ← lintegral_add_right _ hbad]
    gcongr with a
    have hg : Measurable fun c => (if good b l R a c then avg K F a else 0 : ℝ≥0∞) :=
      Measurable.ite (measurable_good b hb l R a) measurable_const measurable_const
    rw [← lintegral_add_left hg]
    calc avg K F a = ∫⁻ _, avg K F a ∂collarLaw := by simp
      _ ≤ _ := lintegral_mono fun c => by
        dsimp only
        split_ifs
        · simp
        · simpa using avg_le_one hF1 a

end CriticalFK.P788
