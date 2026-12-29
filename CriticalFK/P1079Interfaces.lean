import CriticalFK.P1079Defs

/-! Independent analytic and measurable obligations for the Palm transport. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1079
open S10 P801 P1013

def pairPast (W : S10.Wall) (s : Side) (n : ℕ) : MeasurableSpace PlaneField :=
  MeasurableSpace.comap (restrictField (sideWindow W s))
      (generationPast (sideWindow W s) (W.datum s) n) ⊔
    MeasurableSpace.comap (restrictField (sideWindow W s.opp)) inferInstance

theorem fieldPast_le (he : ∀ (W : S10.Wall), W.Valid → ∀ (s : Side) (φ : PlaneTest),
      Disjoint (tsupport φ) (points (sideWindow W s)) →
      ∃ R : Fld (sideWindow W s.opp) → ℝ, Measurable R ∧
        ∀ h : PlaneField, R (restrictField (sideWindow W s.opp) h) = h φ) {W : S10.Wall} (hW : W.Valid)
    (s : Side) (n : ℕ) : fieldPast W s n ≤ pairPast W s n := by
  apply sup_le le_sup_left
  apply iSup_le
  intro φ
  apply Measurable.comap_le
  change Measurable[pairPast W s n] (fun h : PlaneField => exterior s φ (W, h))
  by_cases hφ : Disjoint (tsupport φ) (points (sideWindow W s))
  · obtain ⟨R, hm, hr⟩ := he W hW s φ hφ
    have hh : Measurable[pairPast W s n] (restrictField (sideWindow W s.opp)
        : PlaneField → Fld (sideWindow W s.opp)) :=
      Measurable.of_comap_le le_sup_right
    simpa only [Function.comp_def, exterior, if_pos hφ, hr] using hm.comp hh
  · simpa only [exterior, if_neg hφ] using (measurable_const :
      Measurable[pairPast W s n] (fun _ : PlaneField => (0 : ℝ)))

end CriticalFK.P1079
