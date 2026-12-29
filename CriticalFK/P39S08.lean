import CriticalFK.P39Inside
import CriticalFK.P39Maps
import CriticalFK.S08DefsChain

noncomputable section
open Set Topology MeasureTheory Metric
open scoped ComplexOrder
namespace CriticalFK.P39
open ST3 InteractingSLE.WangWu

theorem openExtension_interiorMap (a : Loop) (z : ℂ) :
    S08.openExtension (interiorMap a z) = MoT.S05M2.rmap (complementWindow a) z := by
  classical
  funext w
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · simp [S08.openExtension, interiorMap, hw]
    rfl
  · by_cases hd : MoT.S05M2.Disky (complementWindow a) z <;>
      simp [S08.openExtension, hw, MoT.S05M2.rmap, hd]

theorem s08_map_spec {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) (hz : S08.surroundsZero a) :
    S08.RiemannMapAtZero a (interiorMap a 0) := by
  have hJ := planeTrace_jordan ha hinfty
  have hi := inside_eq_loopInterior ha hinfty
  have hz' : (0 : ℂ) ∈ jordanIn (planeTrace a) := by
    change OnePoint.some (0 : ℂ) ∈ loopInterior a at hz
    rw [← hi] at hz
    exact OnePoint.coe_injective.mem_set_image.mp hz
  obtain ⟨hf, hf0, hfd⟩ := interiorMap_spec hJ hz'
  have hr : range (interiorMap a 0) = jordanIn (planeTrace a) := by
    rw [← hf.2.image_eq]
    ext w
    simp only [mem_range, mem_image, interiorMap]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.property, hx⟩,
      fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, he⟩⟩
  unfold S08.RiemannMapAtZero
  rw [openExtension_interiorMap]
  refine ⟨hf.1, ?_, by rw [hr, hi], hf0, (Complex.pos_iff.mp hfd).2.symm,
    (Complex.pos_iff.mp hfd).1⟩
  intro x y h
  exact Subtype.ext (hf.2.injOn x.property y.property h)

theorem s08_map_unique {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) (hz : S08.surroundsZero a)
    {f : S08.InteriorMap} (hf : S08.RiemannMapAtZero a f) :
    f = interiorMap a 0 := by
  have hJ := planeTrace_jordan ha hinfty
  have hi := inside_eq_loopInterior ha hinfty
  have hz' : (0 : ℂ) ∈ jordanIn (planeTrace a) := by
    change OnePoint.some (0 : ℂ) ∈ loopInterior a at hz
    rw [← hi] at hz
    exact OnePoint.coe_injective.mem_set_image.mp hz
  obtain ⟨hfdiff, hfinj, hfrange, hf0, hdim, hdre⟩ := hf
  have hr : range f = jordanIn (planeTrace a) :=
    OnePoint.coe_injective.image_injective (hfrange.trans hi.symm)
  have he (w : OpenDisk) : S08.openExtension f w = f w := by
    dsimp only [S08.openExtension]
    rw [dite_eq_left w.property]
  have hconf : SupercriticalConformalCovariance.IsConformalBijection
      (S08.openExtension f) (ball 0 1) (jordanIn (planeTrace a)) := by
    refine ⟨hfdiff, ?_, ?_, ?_⟩
    · intro w hw
      rw [← hr]
      exact ⟨⟨w, hw⟩, (he ⟨w, hw⟩).symm⟩
    · intro x hx y hy h
      have h' : f ⟨x, hx⟩ = f ⟨y, hy⟩ := by
        rw [← he ⟨x, hx⟩, ← he ⟨y, hy⟩]; exact h
      exact congrArg Subtype.val (hfinj h')
    · intro w hw
      rw [← hr] at hw
      obtain ⟨v, rfl⟩ := hw
      exact ⟨v, v.property, he v⟩
  have hu := interiorMap_unique hJ hz' hconf hf0 (Complex.pos_iff.mpr ⟨hdre, hdim.symm⟩)
  ext w
  exact (he w).symm.trans (hu w.property)

theorem s08_interiorMap_eq {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) (hz : S08.surroundsZero a) :
    S08.interiorMap a = interiorMap a 0 := by
  have hex : ∃ f, S08.RiemannMapAtZero a f := ⟨_, s08_map_spec ha hinfty hz⟩
  rw [S08.interiorMap, dite_eq_left hex]
  exact s08_map_unique ha hinfty hz hex.choose_spec

theorem s08_conformalRadius_eq {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) (hz : S08.surroundsZero a) :
    S08.conformalRadius a = conformalRadius a 0 := by
  unfold S08.conformalRadius
  rw [s08_interiorMap_eq ha hinfty hz, openExtension_interiorMap]
  rfl

/-- These hypotheses describe the random loops; no measurable simple-locus
quotient or arbitrary measurable choice of a parametrization is assumed. -/
theorem s08_maps_measurable {Ω : Type*} [MeasurableSpace Ω] {L : Ω → Loop}
    (hL : Measurable L) (hsimple : ∀ ω, (L ω).IsSimple)
    (hinfty : ∀ ω, OnePoint.infty ∉ (L ω).trace)
    (hzero : ∀ ω, S08.surroundsZero (L ω)) :
    Measurable (S08.interiorMap ∘ L) ∧ Measurable (S08.conformalRadius ∘ L) ∧
      Measurable (S08.logRadius ∘ L) ∧ Measurable (S08.normalizedMap ∘ L) := by
  have hm : Measurable (S08.interiorMap ∘ L) := by
    have hmap := interiorMap_measurable.comp
      (hL.prodMk (measurable_const (a := (0 : ℂ))))
    change Measurable (fun ω => interiorMap (L ω) 0) at hmap
    have he : S08.interiorMap ∘ L = fun ω => interiorMap (L ω) 0 :=
      funext fun ω => s08_interiorMap_eq (hsimple ω) (hinfty ω) (hzero ω)
    rw [he]
    exact hmap
  have hr : Measurable (S08.conformalRadius ∘ L) := by
    have hrad := conformalRadius_measurable.comp
      (hL.prodMk (measurable_const (a := (0 : ℂ))))
    change Measurable (fun ω => conformalRadius (L ω) 0) at hrad
    have he : S08.conformalRadius ∘ L = fun ω => conformalRadius (L ω) 0 :=
      funext fun ω => s08_conformalRadius_eq (hsimple ω) (hinfty ω) (hzero ω)
    rw [he]
    exact hrad
  refine ⟨hm, hr, hr.log, ?_⟩
  apply ContinuousMap.measurable_iff_eval.mpr
  intro w
  exact hr.inv.smul (ContinuousMap.measurable_iff_eval.mp hm w)

end CriticalFK.P39
