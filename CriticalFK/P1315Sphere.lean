import CriticalFK.P1315Sim
import CriticalFK.P515Metric

/-! P1315: a continuous injective map of an open part of the sphere which is, off a countable set, locally
holomorphic or antiholomorphic, is a chart in the sense of P30. The sphere carries the great-circle metric
of the statements of I01. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1315
open CriticalFK.S15

/-- The plane as a chart of the sphere with the great-circle metric. -/
def sphG : P30.ConfChart (volume : Measure ℂ) roundArea univ ({pole}ᶜ : Set ST2.Sphere) where
  g := pt
  h := P30.val
  lam := fun z => ((P30.rho z).toNNReal : ℝ≥0∞)
  hg := P30.measurable_pt
  hh := P30.measurable_val
  hlam := (P30.rho_cont.measurable.real_toNNReal).coe_nnreal_ennreal
  hS := MeasurableSet.univ
  hT := isClosed_singleton.measurableSet.compl
  gmem := fun z _ => OnePoint.coe_ne_infty z
  hmem := fun _ _ => mem_univ _
  hgx := fun _ _ => rfl
  ghy := fun _ hy => P30.pt_val hy
  pos := fun z _ => by simpa using P30.rho_pos z
  fin := fun _ _ => ENNReal.coe_ne_top
  len := fun F hF => by
    rw [P515.hausdorff_metric]
    exact @P30.ConfChart.len ℂ ST2.Sphere _ _ _ IGBlueprint.Lib.CurveBorel.sphMetric _ _ _ _ _ _ P30.sphChart F hF
  area := @P30.ConfChart.area ℂ ST2.Sphere _ _ _ IGBlueprint.Lib.CurveBorel.sphMetric _ _ _ _ _ _ P30.sphChart

theorem sim_pt : Sim volume roundArea (pt : ℂ → ST2.Sphere) univ sphG.lam := Sim.of_chart sphG

theorem sim_val : Sim roundArea volume P30.val ({pole}ᶜ : Set ST2.Sphere) sphG.symm.lam :=
  Sim.of_chart sphG.symm

theorem sim_conj : Sim (volume : Measure ℂ) (volume : Measure ℂ) (starRingEnd ℂ) univ fun _ => 1 := by
  have hi : ∀ E : Set ℂ, starRingEnd ℂ '' E = Complex.conjLIE.toIsometryEquiv '' E := fun _ => rfl
  refine ⟨measurable_const, fun _ _ => one_ne_zero, fun _ _ => ENNReal.one_ne_top, fun E _ hE => ?_,
    fun E _ _ => ?_, fun E _ _ => ?_⟩
  · exact (Complex.conjLIE.toHomeomorph.toMeasurableEquiv.measurableSet_image).2 hE
  · rw [hi, Complex.conjLIE.toIsometryEquiv.hausdorffMeasure_image]; simp
  · have := Complex.conjLIE.measurePreserving.measure_preimage_equiv
      (f := Complex.conjLIE.toHomeomorph.toMeasurableEquiv) (starRingEnd ℂ '' E)
    have h2 : (Complex.conjLIE.toHomeomorph.toMeasurableEquiv : ℂ → ℂ) ⁻¹' (starRingEnd ℂ '' E) = E :=
      preimage_image_eq E Complex.conjLIE.injective
    rw [h2] at this
    rw [← this]; simp

theorem roundArea_point (x : ST2.Sphere) : roundArea {x} = 0 := by
  rw [roundArea, Measure.map_apply P30.measurable_pt (measurableSet_singleton x)]
  have h : (pt ⁻¹' {x} : Set ℂ).Subsingleton := fun a ha b hb =>
    P30.isOpenEmbedding_pt.injective ((show pt a = x from ha).trans (show pt b = x from hb).symm)
  exact cnt_null (fun z => by simp [withDensity_apply _ (measurableSet_singleton z)]) h.countable

theorem val_injOn : InjOn P30.val ({pole}ᶜ : Set ST2.Sphere) := fun x hx y hy h => by
  rw [← P30.pt_val hx, h, P30.pt_val hy]

/-- A holomorphic map in the plane, seen on the sphere. -/
theorem sim_holo {g : ST2.Sphere → ST2.Sphere} {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hi : InjOn f V) (hg : ∀ z ∈ V, g (pt z) = pt (f z)) :
    ∃ l, Sim roundArea roundArea g (pt '' V) l := by
  have h1 : Sim roundArea volume P30.val (pt '' V) _ := sim_val.mono (by
    rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z)
  have e1 : P30.val '' (pt '' V) = V := by rw [← image_comp]; exact image_id V
  let c := P30.holoChart hV hf hi
  have h2 : Sim volume volume c.g (P30.val '' (pt '' V)) c.lam := by rw [e1]; exact Sim.of_chart c
  have h3 := (h1.comp h2 P30.measurable_val).comp (sim_pt.mono (subset_univ _)) (c.hg.comp P30.measurable_val)
  refine ⟨_, h3.congr ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hg z hz]
  exact congrArg pt (P30.holoChart_g hV hf hi hz)

theorem sim_anti {g : ST2.Sphere → ST2.Sphere} {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f V) (hi : InjOn f V)
    (hg : ∀ z ∈ V, g (pt z) = pt (starRingEnd ℂ (f z))) :
    ∃ l, Sim roundArea roundArea g (pt '' V) l := by
  have h1 : Sim roundArea volume P30.val (pt '' V) _ := sim_val.mono (by
    rintro _ ⟨z, -, rfl⟩; exact OnePoint.coe_ne_infty z)
  have e1 : P30.val '' (pt '' V) = V := by rw [← image_comp]; exact image_id V
  let c := P30.holoChart hV hf hi
  have h2 : Sim volume volume c.g (P30.val '' (pt '' V)) c.lam := by rw [e1]; exact Sim.of_chart c
  have h3 := (h1.comp h2 P30.measurable_val).comp (sim_conj.mono (subset_univ _))
    (c.hg.comp P30.measurable_val)
  have h4 := h3.comp (sim_pt.mono (subset_univ _))
    (Complex.continuous_conj.measurable.comp (c.hg.comp P30.measurable_val))
  refine ⟨_, h4.congr ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [hg z hz]
  exact congrArg (fun w => pt (starRingEnd ℂ w)) (P30.holoChart_g hV hf hi hz)

/-- **The chart of a map which is locally conformal or anticonformal off a countable set.** -/
theorem conf_chart {S : Set ST2.Sphere} (hS : IsOpen S) {g : ST2.Sphere → ST2.Sphere}
    (hg : ContinuousOn g S) (hi : InjOn g S) {D : Set ST2.Sphere} (hD : D.Countable)
    (h : ∀ z : ℂ, pt z ∈ S → pt z ∉ D → g (pt z) ≠ pole → ∃ V : Set ℂ, IsOpen V ∧ z ∈ V ∧
      (DifferentiableOn ℂ (fun w => P30.val (g (pt w))) V ∨
        DifferentiableOn ℂ (fun w => starRingEnd ℂ (P30.val (g (pt w)))) V)) :
    ∃ c : P30.ConfChart roundArea roundArea S (g '' S), ∀ x ∈ S, c.g x = g x := by
  have hP : ({x | x ∈ S ∧ g x = pole} : Set ST2.Sphere).Countable :=
    Set.Subsingleton.countable fun a ha b hb => hi ha.1 hb.1 (ha.2.trans hb.2.symm)
  obtain ⟨l, hl⟩ : ∃ l, Sim roundArea roundArea g S l := by
    refine Sim.of_local (D := D ∪ ({pole} ∪ {x | x ∈ S ∧ g x = pole}))
      (hD.union ((countable_singleton _).union hP)) roundArea_point roundArea_point hi ?_
    rintro x ⟨hx, hxD⟩
    simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, not_or, not_and] at hxD
    obtain ⟨h1, h2, h3⟩ := hxD
    obtain ⟨z, rfl⟩ : ∃ z, pt z = x := ⟨_, P30.pt_val h2⟩
    obtain ⟨V, hV, hz, hd⟩ := h z hx h1 (h3 hx)
    have hc : ContinuousOn (fun w => g (pt w)) (pt ⁻¹' S) :=
      hg.comp P30.isOpenEmbedding_pt.continuous.continuousOn fun _ h => h
    let W : Set ℂ := V ∩ (pt ⁻¹' S ∩ (fun w => g (pt w)) ⁻¹' {pole}ᶜ)
    have hW : IsOpen W := hV.inter (hc.isOpen_inter_preimage
      (hS.preimage P30.isOpenEmbedding_pt.continuous) isOpen_compl_singleton)
    have hWi : InjOn (fun w => P30.val (g (pt w))) W := fun a ha b hb e =>
      P30.isOpenEmbedding_pt.injective (hi ha.2.1 hb.2.1 (val_injOn ha.2.2 hb.2.2 e))
    refine ⟨pt '' W, P30.isOpenEmbedding_pt.isOpenMap W hW, ⟨z, ⟨hz, hx, h3 hx⟩, rfl⟩, ?_⟩
    have key : ∃ l, Sim roundArea roundArea g (pt '' W) l := by
      rcases hd with hd | hd
      · exact sim_holo hW (hd.mono inter_subset_left) hWi fun w hw => (P30.pt_val hw.2.2).symm
      · refine sim_anti hW (hd.mono inter_subset_left)
          (fun a ha b hb e => hWi ha hb ((starRingEnd ℂ).injective e)) fun w hw => ?_
        rw [Complex.conj_conj]; exact (P30.pt_val hw.2.2).symm
    obtain ⟨l, hl⟩ := key
    exact ⟨l, hl.mono inter_subset_right⟩
  have : Nonempty ST2.Sphere := ⟨pole⟩
  exact hl.chart hS.measurableSet hi hg

end CriticalFK.P1315
