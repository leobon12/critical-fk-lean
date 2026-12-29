import CriticalFK.P622Plan
import CriticalFK.P53Chart

/-! The two area measures in the prescribed closed charts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P904
open S49 P622

theorem area_support (h : PField) : ∀ᵐ w ∂S41.area 2 h, w ∈ ring 0 := by
  simpa [S41.area, P615.points_ringWin] using
    (ae_iff.2 (P53.criticalChaos_localMeasure h).1)

theorem chart_aemeasurable (h : PField) {b : ℂ → ℂ}
    (hb : ContinuousOn b (ring 0)) : AEMeasurable b (S41.area 2 h) := by
  apply P53.aemeasurable_on_support (U := pWin)
  · simpa [S41.area] using (P53.criticalChaos_localMeasure h).1
  · simpa only [P615.points_ringWin] using hb

theorem inner_area (v : ValidInput) (c : ClosedCharts v) :
    (S41.area 2 v.r.core.1).map c.b =
      (S41.area 2 v.r.1.1.1).restrict (inside v.r.1.2) := by
  obtain ⟨b, hb, _, _, ha⟩ := v.hole.inner
  have he := P612.inner_chart_unique v.hole.simple (old_loop_avoids_pole v)
    v.hole.around c.inner hb
  rw [← ha]
  apply Measure.map_congr
  filter_upwards [area_support v.r.core.1] with w hw
  exact he (Or.inl hw)

theorem outer_area (v : ValidInput) (c : ClosedCharts v) :
    (S41.area 2 v.r.rim.core.1).map c.c =
      (S41.area 2 v.r.1.1.1).restrict (outside deletedPlane v.r.1.2) := by
  obtain ⟨b, hb, _, _, _, ha⟩ := v.hole.outer
  have hr : ‖v.r.rim.1‖ = 0 := by rw [c.radiusZero, norm_zero]
  have he := (P613.outer_chart_unique (Or.inr rfl) v.hole.simple v.hole.sub
    v.hole.around c.outer hb).2
  have ham := ha 0 (by simp only [radius_zero, hr, le_refl])
  change (S41.area 2 v.r.rim.core.1).map b =
    (S41.area 2 v.r.1.1.1).restrict (b '' ring 0) at ham
  rw [← hr, hb.image] at ham
  rw [← ham]
  apply Measure.map_congr
  filter_upwards [area_support v.r.rim.core.1] with w hw
  exact he (Or.inl hw)

theorem measurable_root_label (z : ℂ) (h : PField) (u : ℝ) :
    Measurable (fun w => rootMap z (w / label 2 h u)) := by
  unfold S49.rootMap
  fun_prop

theorem disk_mass {A : ℝ} {I : Core} {d : S04.DiskState}
    {Δ : ST3.LoopCollection} {z : ℂ} {u : ℝ} (h : SideOf A I d Δ z u) :
    (d.2.1 : Measure ℂ) univ = ENNReal.ofReal A⁻¹ * mass 2 I.1 := by
  rw [h.area, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_root_label _ _ _) MeasurableSet.univ, preimage_univ]
  rfl

theorem area_scale (v : ValidInput) :
    ENNReal.ofReal (areaOf v.r)⁻¹ = (mass 2 v.r.1.1.1)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos]
  · rw [areaOf, ENNReal.ofReal_toReal v.state.2.2.1.ne]
  · exact ENNReal.toReal_pos v.state.2.1.ne' v.state.2.2.1.ne

theorem inverse_dilation (v : ValidInput) (w : ℂ) :
    v.M.symm (pt w) = pt (w / v.a) := by
  apply v.M.injective
  rw [v.M.apply_symm_apply, v.dilation]
  congr 1
  exact (mul_div_cancel₀ w v.state.1).symm

/-- The pushforward of either disk area is the normalized image of the
corresponding old restriction. All compositions use measurable or a.e.
measurable maps, including the arbitrary values of a ring chart. -/
theorem side_transport (v : ValidInput) {I : Core} {d : S04.DiskState}
    {Δ : ST3.LoopCollection} {z : ℂ} {u : ℝ} {b : ℂ → ℂ} {U : Set ℂ}
    {e : S08.SphereClosureMap} (h : SideOf (areaOf v.r) I d Δ z u)
    (hb : ContinuousOn b (ring 0))
    (ha : (S41.area 2 I.1).map b = (S41.area 2 v.r.1.1.1).restrict U)
    (he : ∀ w ∈ ring 0, S08.closureExtension e
      (rootMap z (w / label 2 I.1 u)) = v.M.symm (pt (b w))) :
    (d.2.1 : Measure ℂ).map (S08.closureExtension e) =
      (mass 2 v.r.1.1.1)⁻¹ • ((S41.area 2 v.r.1.1.1).restrict U).map
        (fun w => pt (w / v.a)) := by
  have mf : Measurable (fun w : ℂ => pt (w / v.a)) :=
    OnePoint.continuous_coe.measurable.comp (measurable_id.div_const _)
  rw [h.area, Measure.map_smul _ (P170.measurable_closureExtension e).aemeasurable,
    Measure.map_map (P170.measurable_closureExtension e) (measurable_root_label _ _ _)]
  have heq : (S08.closureExtension e ∘ fun w => rootMap z (w / label 2 I.1 u))
      =ᵐ[S41.area 2 I.1] (fun w => pt (w / v.a)) ∘ b := by
    filter_upwards [area_support I.1] with w hw
    exact (he w hw).trans (inverse_dilation v (b w))
  rw [Measure.map_congr heq,
    ← AEMeasurable.map_map_of_aemeasurable mf.aemeasurable (chart_aemeasurable I.1 hb),
    ha, area_scale v]

theorem pushed_le (v : ValidInput) (c : ClosedCharts v) (s : Bool) :
    ((pairDisk v s).2.1 : Measure ℂ).map (S08.closureExtension (c.e s)) ≤
      (v.x.2 : Measure ST3.Sphere) := by
  have mf : Measurable (fun w : ℂ => pt (w / v.a)) :=
    OnePoint.continuous_coe.measurable.comp (measurable_id.div_const _)
  have hle (U : Set ℂ) :
      (mass 2 v.r.1.1.1)⁻¹ • ((S41.area 2 v.r.1.1.1).restrict U).map
        (fun w => pt (w / v.a)) ≤ (v.x.2 : Measure ST3.Sphere) := by
    rw [v.state.2.2.2.2]
    exact _root_.smul_le_smul_left _ (Measure.map_mono Measure.restrict_le_self mf)
  cases s
  · change (v.q.2.1.1.2.1 : Measure ℂ).map _ ≤ _
    rw [side_transport v c.first c.inner.hol.continuousOn (inner_area v c) c.firstValues]
    exact hle _
  · change (v.q.2.1.2.2.1 : Measure ℂ).map _ ≤ _
    rw [side_transport v c.second c.outer.hol.continuousOn (outer_area v c) c.secondValues]
    exact hle _

#print axioms pushed_le
end CriticalFK.P904
