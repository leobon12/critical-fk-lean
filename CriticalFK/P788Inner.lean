import CriticalFK.P788Field

/-! P788: for fixed radial data the zoom disappears from the cut integral. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P788
open S49 P605

variable {K : ℝ} {F : ℝ × Fld (coreWin K) → ℝ≥0∞}

theorem measurable_good (b : Collar → ℝ) (hb : Measurable b) (l R : ℝ) (a : Rad × ℝ) :
    MeasurableSet {c | good b l R a c} :=
  measurable_prodMk_left (measurableSet_good b hb l R)

/-- For fixed radial data the zoom disappears. -/
theorem inner_eq (b : Collar → ℝ) (hb : Measurable b) (l R : ℝ) (hF : Measurable F) (a : Rad × ℝ) :
    ∫⁻ q, cutTest K l R b F a q ∂independent K =
      ∫⁻ c, (if good b l R a c then avg K F a else 0) ∂collarLaw := by
  let T : Collar → ℝ := fun c => lastTime a.1 (a.2 - edge b l c) - R
  have hT : Measurable T :=
    (measurable_lastTime.comp (measurable_const.prodMk
      (measurable_const.sub (measurable_const.sub hb)))).sub_const R
  let f : Collar × Fld (coreWin K) → ℝ≥0∞ := fun q =>
    if good b l R a q.1 then F (paint K a.1 a.2 (zoom K (max (T q.1) 0) q.2)) else 0
  have hf : Measurable f := by
    refine Measurable.ite (measurable_fst (measurable_good b hb l R a)) ?_ measurable_const
    have hp : Measurable fun q : Collar × Fld (coreWin K) => (q.2, T q.1) :=
      measurable_snd.prodMk (hT.comp measurable_fst)
    have hz := (measurable_zoom K).comp hp
    have hq := hF.comp ((measurable_paint K a.1 a.2).comp hz)
    exact hq
  have he : cutTest K l R b F a = f := by
    funext q
    by_cases hq : good b l R a q.1
    · have h0 : 0 ≤ T q.1 := sub_nonneg.2 hq.2.le
      simp only [cutTest, f, ite_eq_left hq, max_eq_left h0]
      rfl
    · simp only [cutTest, f, ite_eq_right hq]
  rw [he, independent, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun c => ?_
  by_cases hc : good b l R a c
  · simp only [f, ite_eq_left hc]
    have hm := hF.comp (measurable_paint K a.1 a.2)
    have h := lintegral_zoom (le_max_right (T c) 0) hm
    exact h
  · simp only [f, ite_eq_right hc, lintegral_zero]

end CriticalFK.P788
