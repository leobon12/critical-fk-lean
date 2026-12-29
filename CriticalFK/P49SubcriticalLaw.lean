import CriticalFK.P49ShiftLaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P49
open ST2 S01

theorem subcriticalState_normalize (γ : ℝ) (hs : SubcriticalSetup γ)
    (hq : QGamma γ ≠ 0) :
    ∀ᵐ s ∂subcriticalSamples γ, subcriticalState γ s =
      safeNormalize ((QGamma γ, rawShiftState γ s.1), s.2) := by
  have hfst : (subcriticalSamples γ).map Prod.fst = ordinarySphere γ :=
    P11.sampling_fst γ hs.raw_area_one
  have hraw := hs.raw_regular.and hs.raw_area_one
  rw [← hfst] at hraw
  have hraw' := ae_of_ae_map measurable_fst.aemeasurable hraw
  filter_upwards [hraw', hs.fresh_marks_distinct, hs.measure_identity,
    hs.exact_area] with s hraw hp harea hex
  rw [safeNormalize_eq ⟨hq, hp⟩]
  apply Prod.ext
  · exact scalarize_shift_recoordinate (QGamma γ) hraw.1 (cGamma γ)
      (normalizingMap s.2) (normalizingMap_spec hp).1
  · apply Subtype.ext
    change ((subcriticalState γ s).2 : Measure Sphere) =
      (reembeddedArea (normalizingMap s.2) (rawShiftState γ s.1).2 : Measure Sphere)
    rw [hex, reembeddedArea_exact, harea.2]
    change _ = (probabilityVersion (originalArea γ s.1) : Measure Sphere).map _
    rw [probabilityVersion_exact _ ⟨hraw.2⟩]

theorem subcriticalLaw_normalize (γ : ℝ) (hs : SubcriticalSetup γ)
    (hP : S01.U2_4_Pullback) (hq : QGamma γ ≠ 0) :
    (subcriticalLaw γ : Measure State) =
      ((ordinarySphere γ).map (rawShiftState γ)).bind (normalizeKernel (QGamma γ)) := by
  let M : SubcriticalSample → State :=
    fun s => safeNormalize ((QGamma γ, rawShiftState γ s.1), s.2)
  have hM : Measurable M := (measurable_safeNormalize hP).comp
    ((measurable_const.prodMk ((measurable_rawShiftState γ).comp measurable_fst)).prodMk
      measurable_snd)
  rw [hs.exact_law]
  calc
    (subcriticalSamples γ).map (subcriticalState γ) = (subcriticalSamples γ).map M :=
      Measure.map_congr (subcriticalState_normalize γ hs hq)
    _ = (ordinarySphere γ).bind (fun h =>
        (threeAreaMarks (originalArea γ h)).map (fun p => M (h, p))) := by
      rw [subcriticalSamples, map_bind_measurable _ hs.mark_kernel_measurable hM]
      congr 1
      funext h
      rw [Measure.map_map hM measurable_prodMk_left]
      rfl
    _ = _ := by
      rw [bind_map_measurable _ (measurable_rawShiftState γ) (measurable_normalizeKernel hP _)]
      apply Measure.bind_congr_right
      filter_upwards [hs.raw_area_one] with h hh
      rw [normalizeKernel_eq hP]
      change _ = (threeAreaMarks
        (probabilityVersion (originalArea γ h) : Measure Sphere)).map _
      rw [probabilityVersion_exact _ ⟨hh⟩]

theorem subcriticalLaw_tilted_eventually (h : ST2.SubcriticalSetupAll)
    (h23 : S01.L2_3) (hS : S01.U2_4_Scalar) (hP : S01.U2_4_Pullback) :
    ∀ᶠ γ in 𝓝[<] (2 : ℝ), (subcriticalLaw γ : Measure State) =
      (tiltedShapeLaw γ).bind (normalizedShapeKernel γ) := by
  have hroot : Real.sqrt 2 < (2 : ℝ) := by norm_num
  filter_upwards [NearTwo.eventually h23, NearTwo.eventually hS.2.2.1,
    Ioo_mem_nhdsLT hroot] with γ hγ hSγ hγsub
  have hs := h γ hγsub
  have hgpos : 0 < γ := (Real.sqrt_nonneg _).trans_lt hγsub.1
  have hq : QGamma γ ≠ 0 := ne_of_gt (add_pos (div_pos (by norm_num) hgpos)
    (div_pos hgpos (by norm_num)))
  rw [subcriticalLaw_normalize γ hs hP hq,
    rawShiftState_law γ hs hγ.2.2.2.1 hγ.2.2.2.2 (hSγ.2.mono fun _ hx => hx.1),
    bind_map_measurable _ (measurable_subcriticalCylinderState γ)
      (measurable_normalizeKernel hP _)]
  rfl

end CriticalFK.P49
