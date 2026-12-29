import CriticalFK.P49EndsConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P49
open ST2 S01

theorem endSamples_fst {γ : ℝ} (hD : S33.EndsAreSamples) (hγ : Subcritical γ)
    (hs : SubcriticalSetup γ) : (S33.endSamples γ).map Prod.fst = ordinarySphere γ := by
  rw [S33.endSamples, map_bind_measurable _ (hD γ hγ).1 measurable_fst]
  calc
    _ = (ordinarySphere γ).bind Measure.dirac := by
      apply Measure.bind_congr_right
      filter_upwards [hs.raw_area_one] with h hh
      have hm : Measurable (fun x => (h, S33.endMarks x)) :=
        measurable_const.prodMk continuous_endMarks.measurable
      rw [Measure.map_map measurable_fst hm]
      change (originalArea γ h).map (fun _ => h) = _
      rw [Measure.map_const, hh, one_smul]
    _ = _ := Measure.bind_dirac

theorem endSamples_marks {γ : ℝ} (hD : S33.EndsAreSamples) (hγ : Subcritical γ) :
    ∀ᵐ s ∂S33.endSamples γ, s.2 = S33.endMarks (s.2 1) := by
  have hm : MeasurableSet {s : SubcriticalSample | s.2 = S33.endMarks (s.2 1)} :=
    measurableSet_eq_fun measurable_snd
      (continuous_endMarks.measurable.comp ((measurable_pi_apply 1).comp measurable_snd))
  apply P11.ae_bind_of_measurable (hD γ hγ).1.aemeasurable hm
  apply Eventually.of_forall
  intro h
  apply (ae_map_iff
    (measurable_const.prodMk continuous_endMarks.measurable).aemeasurable hm).mpr
  exact ae_of_all _ fun x => by simp [S33.endMarks]

theorem endMarks_avoids_of_distinct {x : Sphere} (hd : DistinctMarks (S33.endMarks x)) :
    x ≠ pt 0 ∧ x ≠ pole := by
  constructor
  · intro hx
    have he := hd (a₁ := 1) (a₂ := 0) (by simpa [S33.endMarks] using hx)
    norm_num at he
  · intro hx
    have he := hd (a₁ := 1) (a₂ := 2) (by simpa [S33.endMarks] using hx)
    norm_num at he

theorem endSamples_normalize {γ : ℝ} (hD : S33.EndsAreSamples) (hγ : Subcritical γ)
    (hs : SubcriticalSetup γ) :
    ∀ᵐ s ∂S33.endSamples γ, subcriticalState γ s =
      safeNormalize ((QGamma γ, rawShiftState γ s.1), s.2) := by
  have hpos : 0 < γ := (Real.sqrt_nonneg _).trans_lt hγ.1
  have hraw := hs.raw_regular.and (hs.raw_area_one.and
    (P11.sphere_area_rule ⟨hpos, hγ.2⟩ 1))
  change ∀ᵐ h ∂ordinarySphere γ, _ at hraw
  rw [← endSamples_fst hD hγ hs] at hraw
  have hraw' := ae_of_ae_map measurable_fst.aemeasurable hraw
  filter_upwards [hraw', endSamples_marks hD hγ, (hD γ hγ).2.2.1]
    with s hr he hd
  have hd' : DistinctMarks (S33.endMarks (s.2 1)) := he ▸ hd
  have hx := endMarks_avoids_of_distinct hd'
  simpa only [← he] using
    (end_subcriticalState_normalize hγ hr.1 hr.2.2 hr.2.1 hx.1 hx.2)

theorem subcriticalLaw_endNormalize {γ : ℝ} (hD : S33.EndsAreSamples)
    (hγ : Subcritical γ) (hs : SubcriticalSetup γ) (hP : S01.U2_4_Pullback) :
    (subcriticalLaw γ : Measure State) =
      ((ordinarySphere γ).map (rawShiftState γ)).bind (endNormalizeKernel (QGamma γ)) := by
  let M : SubcriticalSample → State :=
    fun s => safeNormalize ((QGamma γ, rawShiftState γ s.1), s.2)
  have hM : Measurable M := (measurable_safeNormalize hP).comp
    ((measurable_const.prodMk ((measurable_rawShiftState γ).comp measurable_fst)).prodMk
      measurable_snd)
  rw [← (hD γ hγ).2.2.2.2]
  calc
    (S33.endSamples γ).map (subcriticalState γ) = (S33.endSamples γ).map M :=
      Measure.map_congr (endSamples_normalize hD hγ hs)
    _ = (ordinarySphere γ).bind (fun h =>
        (originalArea γ h).map (fun x => M (h, S33.endMarks x))) := by
      rw [S33.endSamples, map_bind_measurable _ (hD γ hγ).1 hM]
      congr 1
      funext h
      rw [Measure.map_map hM (measurable_const.prodMk continuous_endMarks.measurable)]
      rfl
    _ = _ := by
      rw [bind_map_measurable _ (measurable_rawShiftState γ)
        (measurable_endNormalizeKernel hP _)]
      apply Measure.bind_congr_right
      filter_upwards [hs.raw_area_one] with h hh
      rw [endNormalizeKernel_eq]
      change _ = (probabilityVersion (originalArea γ h) : Measure Sphere).map _
      rw [probabilityVersion_exact _ ⟨hh⟩]

theorem subcriticalLaw_ends_tilted_eventually (hD : S33.EndsAreSamples) (h : S01.P2_6)
    (h23 : S01.L2_3) (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    ∀ᶠ γ in 𝓝[<] (2 : ℝ), (subcriticalLaw γ : Measure State) =
      (tiltedShapeLaw γ).bind (endShapeKernel γ) := by
  have hroot : Real.sqrt 2 < (2 : ℝ) := by norm_num
  filter_upwards [NearTwo.eventually h23, NearTwo.eventually hS.2.2.1,
    Ioo_mem_nhdsLT hroot] with γ hγ hSγ hγsub
  have hs := h.1 γ hγsub
  rw [subcriticalLaw_endNormalize hD hγsub hs hP,
    rawShiftState_law γ hs hγ.2.2.2.1 hγ.2.2.2.2 (hSγ.2.mono fun _ hx => hx.1),
    bind_map_measurable _ (measurable_subcriticalCylinderState γ)
      (measurable_endNormalizeKernel hP _)]
  rfl

end CriticalFK.P49
