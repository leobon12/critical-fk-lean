import CriticalFK.P39Definitions
import InteractingSLE.WangWu.ChamberJordan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
open Set Topology Metric
open scoped ComplexOrder
namespace CriticalFK.P39
open ST3 InteractingSLE.WangWu

private def circleEquiv : LoopCircle ≃ₜ sphere (0 : ℂ) 1 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    (Homeomorph.setCongr rfl)

theorem planeTrace_jordan {a : Loop} (ha : a.IsSimple)
    (hinfty : OnePoint.infty ∉ a.trace) :
    LQGMetric.JordanMap.IsJordanCurve (planeTrace a) := by
  classical
  obtain ⟨η, rfl, hi⟩ := ha
  rw [trace_loopOf] at hinfty
  let v : Sphere → ℂ := fun x => x.elim 0 id
  have hv (t : LoopCircle) : OnePoint.some (v (η t)) = η t := by
    have hn : η t ≠ OnePoint.infty := fun h => hinfty ⟨t, h⟩
    cases h : η t using OnePoint.rec with
    | infty => exact (hn h).elim
    | coe z => rfl
  have hc : Continuous (v ∘ η) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hv' : ContinuousAt v (η t) := by
      rw [← hv t]
      exact OnePoint.continuousAt_coe.mpr continuousAt_id
    exact hv'.comp η.continuous.continuousAt
  let f : sphere (0 : ℂ) 1 → ℂ := v ∘ η ∘ circleEquiv.symm
  have hfc : Continuous f := hc.comp circleEquiv.symm.continuous
  have hfi : Function.Injective f := by
    intro x y h
    apply circleEquiv.symm.injective
    apply hi
    simpa only [f, Function.comp_apply, hv] using congrArg OnePoint.some h
  let γ : ℂ → ℂ := fun z => if hz : z ∈ sphere (0 : ℂ) 1 then f ⟨z, hz⟩ else 0
  have hγ (z : sphere (0 : ℂ) 1) : γ z = f z := by
    dsimp only [γ]
    rw [dite_eq_left z.property]
  refine ⟨γ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hfc.congr fun z => (hγ z).symm
  · intro x hx y hy h
    have hh : γ (⟨x, hx⟩ : sphere (0 : ℂ) 1) = γ (⟨y, hy⟩ : sphere (0 : ℂ) 1) := h
    rw [hγ, hγ] at hh
    exact congrArg Subtype.val (hfi hh)
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change OnePoint.some (γ x) ∈ (loopOf η).trace
      rw [trace_loopOf]
      refine ⟨circleEquiv.symm ⟨x, hx⟩, ?_⟩
      change η (circleEquiv.symm ⟨x, hx⟩) = OnePoint.some (γ (⟨x, hx⟩ : sphere (0 : ℂ) 1))
      rw [hγ]
      exact (hv (circleEquiv.symm ⟨x, hx⟩)).symm
    · intro hz
      change OnePoint.some z ∈ (loopOf η).trace at hz
      rw [trace_loopOf] at hz
      obtain ⟨t, ht⟩ := hz
      refine ⟨circleEquiv t, (circleEquiv t).property, ?_⟩
      rw [hγ]
      simp only [f, Function.comp_apply, Homeomorph.symm_apply_apply, ht]
      rfl

theorem component_eq_inside {a : Loop}
    (ha : LQGMetric.JordanMap.IsJordanCurve (planeTrace a))
    {z : ℂ} (hz : z ∈ jordanIn (planeTrace a)) :
    IGBlueprint.points (componentWindow a z) = jordanIn (planeTrace a) := by
  change connectedComponentIn (planeTrace a)ᶜ z = _
  apply subset_antisymm
  · exact IsPreconnected.subset_jordanIn ha isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun _ hx => connectedComponentIn_subset _ _ hx)
      ⟨z, mem_connectedComponentIn hz.1, hz⟩
  · exact (isPreconnected_jordanIn ha).subset_connectedComponentIn hz
      (jordanIn_subset_compl _)

theorem component_eq_outside {a : Loop}
    (ha : LQGMetric.JordanMap.IsJordanCurve (planeTrace a))
    {z : ℂ} (hz : z ∈ jordanOut (planeTrace a)) :
    IGBlueprint.points (componentWindow a z) = jordanOut (planeTrace a) := by
  change connectedComponentIn (planeTrace a)ᶜ z = _
  apply subset_antisymm
  · exact IsPreconnected.subset_jordanOut ha isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun _ hx => connectedComponentIn_subset _ _ hx)
      ⟨z, mem_connectedComponentIn hz.1, hz⟩
  · exact (isPreconnected_jordanOut ha).subset_connectedComponentIn hz
      (jordanOut_subset_compl _)

theorem jordan_disky {a : Loop}
    (ha : LQGMetric.JordanMap.IsJordanCurve (planeTrace a))
    {z : ℂ} (hz : z ∈ jordanIn (planeTrace a)) :
    MoT.S05M2.Disky (complementWindow a) z := by
  refine ⟨hz.1, ?_, ?_⟩
  · change IsSimplyConnected (IGBlueprint.points (componentWindow a z))
    rw [component_eq_inside ha hz]
    obtain ⟨h, -, hb⟩ := exists_homeomorph_jordanIn ha
    rw [← hb, h.isSimplyConnected_image]
    exact InteractingSLE.isSimplyConnected_ball 0 zero_lt_one
  · change IGBlueprint.points (componentWindow a z) ≠ univ
    rw [component_eq_inside ha hz]
    intro he
    obtain ⟨γ, -, -, hγ⟩ := ha
    have hb : γ 1 ∈ planeTrace a := hγ ▸ ⟨1, by simp, rfl⟩
    have hi : γ 1 ∈ jordanIn (planeTrace a) := he.symm ▸ mem_univ _
    exact hi.1 hb

theorem interiorMap_spec {a : Loop}
    (ha : LQGMetric.JordanMap.IsJordanCurve (planeTrace a))
    {z : ℂ} (hz : z ∈ jordanIn (planeTrace a)) :
    SupercriticalConformalCovariance.IsConformalBijection
      (MoT.S05M2.rmap (complementWindow a) z) (Metric.ball 0 1)
      (jordanIn (planeTrace a)) ∧
    MoT.S05M2.rmap (complementWindow a) z 0 = z ∧
    0 < deriv (MoT.S05M2.rmap (complementWindow a) z) 0 := by
  have h := MoT.S05M2.rmap_isNorm (jordan_disky ha hz)
  change _ ∧ _ ∧ _ at h
  rwa [show IGBlueprint.points (MoT.S05M2.cpt (complementWindow a) z) =
    jordanIn (planeTrace a) from component_eq_inside ha hz] at h

theorem interiorMap_unique {a : Loop}
    (ha : LQGMetric.JordanMap.IsJordanCurve (planeTrace a))
    {z : ℂ} (hz : z ∈ jordanIn (planeTrace a)) {f : ℂ → ℂ}
    (hf : SupercriticalConformalCovariance.IsConformalBijection f
      (Metric.ball 0 1) (jordanIn (planeTrace a)))
    (hf0 : f 0 = z) (hfd : 0 < deriv f 0) :
    EqOn f (MoT.S05M2.rmap (complementWindow a) z) (Metric.ball 0 1) := by
  apply MoT.S05M2.rmap_unique (jordan_disky ha hz)
  refine ⟨?_, hf0, hfd⟩
  simpa only [show IGBlueprint.points (MoT.S05M2.cpt (complementWindow a) z) =
    jordanIn (planeTrace a) from component_eq_inside ha hz] using hf

end CriticalFK.P39
