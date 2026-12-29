import CriticalFK.P39S08

noncomputable section
open Set Topology MeasureTheory Metric TopologicalSpace
namespace CriticalFK.P39
open ST3 InteractingSLE.WangWu

theorem window_bounded_measurable :
    MeasurableSet {U : IGBlueprint.Window | Bornology.IsBounded (IGBlueprint.points U)} := by
  let e := denseSeq ℂ
  have he : DenseRange e := denseRange_denseSeq ℂ
  have hb (U : IGBlueprint.Window) : Bornology.IsBounded (IGBlueprint.points U) ↔
      ∃ N : ℕ, ∀ n, e n ∈ IGBlueprint.points U → ‖e n‖ ≤ N := by
    constructor
    · intro h
      obtain ⟨R, hR⟩ := h.exists_norm_le
      obtain ⟨N, hN⟩ := exists_nat_ge R
      exact ⟨N, fun n hn => (hR _ hn).trans hN⟩
    · rintro ⟨N, hN⟩
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨N, fun z hz => ?_⟩
      by_contra hn
      have ho : IsOpen (IGBlueprint.points U ∩ {z : ℂ | (N : ℝ) < ‖z‖}) :=
        U.isOpen.inter (isOpen_lt continuous_const continuous_norm)
      obtain ⟨n, hnu, hnn⟩ := he.exists_mem_open ho ⟨z, hz, lt_of_not_ge hn⟩
      exact (not_lt_of_ge (hN n hnu)) hnn
  have hset : {U : IGBlueprint.Window | Bornology.IsBounded (IGBlueprint.points U)} =
      ⋃ N : ℕ, ⋂ n : ℕ, ({U | e n ∈ IGBlueprint.points U}ᶜ ∪
        {U : IGBlueprint.Window | ‖e n‖ ≤ (N : ℝ)}) := by
    ext U
    simp only [mem_setOf_eq, hb U, mem_iUnion, mem_iInter, mem_union, mem_compl_iff]
    simp only [← imp_iff_not_or]
  rw [hset]
  exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
    ((measurable_id.prodMk measurable_const) MoT.S05M2.meas_mem).compl.union
      (MeasurableSet.const _)

theorem plane_inside_membership_measurable :
    MeasurableSet {p : Loop × ℂ | p.2 ∈ jordanIn (planeTrace p.1)} := by
  exact (((measurable_fst.prodMk (OnePoint.continuous_coe.measurable.comp measurable_snd))
    trace_membership_measurable).compl).inter
      (component_measurable window_bounded_measurable)

theorem s08_surroundsZero_measurable {Ω : Type*} [MeasurableSpace Ω] {L : Ω → Loop}
    (hL : Measurable L) (hsimple : ∀ ω, (L ω).IsSimple)
    (hinfty : ∀ ω, OnePoint.infty ∉ (L ω).trace) :
    MeasurableSet {ω | S08.surroundsZero (L ω)} := by
  have he : {ω | S08.surroundsZero (L ω)} =
      (fun ω => (L ω, (0 : ℂ))) ⁻¹' {p : Loop × ℂ | p.2 ∈ jordanIn (planeTrace p.1)} := by
    ext ω
    change OnePoint.some (0 : ℂ) ∈ loopInterior (L ω) ↔ _
    rw [← inside_eq_loopInterior (hsimple ω) (hinfty ω)]
    exact OnePoint.coe_injective.mem_set_image
  rw [he]
  exact (hL.prodMk measurable_const) plane_inside_membership_measurable

theorem s08_interiorMap_zero {a : Loop} (hz : ¬ S08.surroundsZero a) :
    S08.interiorMap a = 0 := by
  have hn : ¬ ∃ f, S08.RiemannMapAtZero a f := by
    rintro ⟨f, hf⟩
    apply hz
    change OnePoint.some (0 : ℂ) ∈ loopInterior a
    rw [← hf.2.2.1, ← hf.2.2.2.1]
    exact ⟨_, ⟨⟨0, by simp⟩, by simp [S08.openExtension]⟩, rfl⟩
  exact dif_neg hn

theorem s08_maps_measurable_on_simple {Ω : Type*} [MeasurableSpace Ω] {L : Ω → Loop}
    (hL : Measurable L) (hsimple : ∀ ω, (L ω).IsSimple)
    (hinfty : ∀ ω, OnePoint.infty ∉ (L ω).trace) :
    Measurable (S08.interiorMap ∘ L) ∧ Measurable (S08.conformalRadius ∘ L) ∧
      Measurable (S08.logRadius ∘ L) ∧ Measurable (S08.normalizedMap ∘ L) := by
  classical
  have hz := s08_surroundsZero_measurable hL hsimple hinfty
  have hm : Measurable (S08.interiorMap ∘ L) := by
    have hmap := interiorMap_measurable.comp
      (hL.prodMk (measurable_const (a := (0 : ℂ))))
    change Measurable (fun ω => interiorMap (L ω) 0) at hmap
    have he : S08.interiorMap ∘ L = fun ω =>
        if S08.surroundsZero (L ω) then interiorMap (L ω) 0 else 0 := by
      funext ω
      by_cases h : S08.surroundsZero (L ω)
      · simp [h, s08_interiorMap_eq (hsimple ω) (hinfty ω) h]
      · simp [h, s08_interiorMap_zero h]
    rw [he]
    exact Measurable.ite hz hmap measurable_const
  have hr : Measurable (S08.conformalRadius ∘ L) := by
    have hrad := conformalRadius_measurable.comp
      (hL.prodMk (measurable_const (a := (0 : ℂ))))
    change Measurable (fun ω => conformalRadius (L ω) 0) at hrad
    have he : S08.conformalRadius ∘ L = fun ω =>
        if S08.surroundsZero (L ω) then conformalRadius (L ω) 0 else 0 := by
      funext ω
      by_cases h : S08.surroundsZero (L ω)
      · simp [h, s08_conformalRadius_eq (hsimple ω) (hinfty ω) h]
      · have hf : S08.openExtension (0 : S08.InteriorMap) = 0 := by
          funext z; simp [S08.openExtension]
        simp [h, S08.conformalRadius, s08_interiorMap_zero h, hf]
    rw [he]
    exact Measurable.ite hz hrad measurable_const
  refine ⟨hm, hr, hr.log, ?_⟩
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact hr.inv.smul (ContinuousMap.measurable_iff_eval.mp hm w)

end CriticalFK.P39
