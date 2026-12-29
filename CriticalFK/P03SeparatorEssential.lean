import CriticalFK.P03EssentialSimple
import CriticalFK.P03LocalLoops
import IGBlueprint.Lib.N28_1FinTopo
import SupercriticalLQGUniqueness.B2.DG20Conc.LaneCSeparatorFiber

/-! A rectifiable separating trace contains a rectifiable essential loop.
Only local planar coordinates are needed. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal Classical
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem pathLength_subpath_le {X : Type*} [PseudoEMetricSpace X]
    {x y : X} (c : Path x y) (s t : I) : pathLength (c.subpath s t) ≤ pathLength c := by
  rw [PositiveQMetric.pathLength_eq_variation_univ,
    PositiveQMetric.pathLength_eq_variation_univ]
  change eVariationOn (c ∘ Icc.convexComb s t) univ ≤ eVariationOn c univ
  rcases le_total s t with hst | hts
  · apply eVariationOn.comp_le_of_monotoneOn _ _ _ (fun _ _ => mem_univ _)
    intro a _ b _ hab
    change (1 - (a : ℝ)) * s + a * t ≤ (1 - (b : ℝ)) * s + b * t
    have hs : (s : ℝ) ≤ t := hst
    have ha : (a : ℝ) ≤ b := hab
    nlinarith
  · apply eVariationOn.comp_le_of_antitoneOn _ _ _ (fun _ _ => mem_univ _)
    intro a _ b _ hab
    change (1 - (b : ℝ)) * s + b * t ≤ (1 - (a : ℝ)) * s + a * t
    have hs : (t : ℝ) ≤ s := hts
    have ha : (a : ℝ) ≤ b := hab
    nlinarith

theorem essential_subloop_of_no_log {X : Type*} [MetricSpace X]
    (f : C(X, ℂ)) (hf : Function.Injective f) {x : X} (c : Path x x)
    (hc0 : ∀ t, f (c t) ≠ 0)
    (hnolog : ¬ HasLogOn id (range (f ∘ c))) :
    ∃ q : C(I, X), EssentialLoop (range c) f q ∧
      eVariationOn q univ ≤ pathLength c := by
  obtain ⟨L, hL⟩ := exists_lift_exp (f.comp c.toContinuousMap) hc0
  let ρ : ℝ → ℂ := f ∘ c.extend
  let L' : ℝ → ℂ := fun t => L (projIcc 0 1 zero_le_one t)
  have hρ : ContinuousOn ρ (Icc 0 1) := (f.continuous.comp c.continuous_extend).continuousOn
  have hL' : ContinuousOn L' (Icc 0 1) := (L.continuous.comp continuous_projIcc).continuousOn
  have hρrange : ρ '' Icc 0 1 = range (f ∘ c) := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, congrArg f (Path.extend_apply c ht).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, t.2, congrArg f (Path.extend_apply c t.2)⟩
  obtain ⟨s, hs, t, ht, he, hne⟩ :=
    SupercriticalLQGUniqueness.B2.DG20Conc.laneC_exists_fiber_lift_disagreement
      hρ hL' (g := id) (fun t ht => by
        simpa [ρ, L', projIcc_of_mem zero_le_one ht, Path.extend_apply c ht]
          using hL ⟨t, ht⟩) (hρrange.symm ▸ hnolog)
  let s' : I := ⟨s, hs⟩
  let t' : I := ⟨t, ht⟩
  have hct : c s' = c t' := hf (by
    simpa only [ρ, Function.comp_apply, Path.extend_apply c hs,
      Path.extend_apply c ht] using he)
  let q := c.subpath s' t'
  let Q : C(I, ℂ) := ⟨fun u => L (Icc.convexComb s' t' u), by fun_prop⟩
  refine ⟨q.toContinuousMap, essentialLoop_of_log_jump f _ ?_
    (q.source.trans (hct.trans q.target.symm)) Q (fun u => hL _) ?_, ?_⟩
  · change range (c.subpath s' t') ⊆ range c
    rw [Path.range_subpath]
    exact image_subset_range _ _
  · change Q 1 ≠ Q 0
    simp only [Q, ContinuousMap.coe_mk, Icc.convexComb_one, Icc.convexComb_zero]
    simpa only [L', projIcc_of_mem zero_le_one hs,
      projIcc_of_mem zero_le_one ht] using Ne.symm hne
  · change eVariationOn q univ ≤ pathLength c
    rw [← PositiveQMetric.pathLength_eq_variation_univ]
    exact pathLength_subpath_le c s' t'

theorem separating_trace_has_no_log {X : Type*} [MetricSpace X]
    (f : C(X, ℂ)) (hf : IsOpenEmbedding f) (p : X) (hp : f p = 0)
    {R : ℝ} (hR : 0 < R) (hball : Metric.closedBall (0 : ℂ) R ⊆ range f)
    {x : X} (c : Path x x)
    (hc : range c ⊆ f ⁻¹' Metric.ball (0 : ℂ) R \ {p})
    (hsep : ∀ y ∉ f ⁻¹' Metric.ball (0 : ℂ) R, ∀ γ : Path y p,
      ∃ t, γ t ∈ range c) :
    ¬ HasLogOn id (range (f ∘ c)) := by
  let J := range (f ∘ c)
  have hJ : IsCompact J := isCompact_range (f.continuous.comp c.continuous)
  have h0 : (0 : ℂ) ∉ J := by
    rintro ⟨t, ht⟩
    exact (hc (mem_range_self t)).2 (hf.injective (ht.trans hp.symm))
  have hfar : ∀ z ∈ J, ‖z‖ < ‖(R : ℂ)‖ := by
    rintro _ ⟨t, rfl⟩
    simpa [Complex.norm_real, abs_of_pos hR] using (hc (mem_range_self t)).1
  rintro ⟨L, hL, he⟩
  have hcomp := IGBlueprint.Lib.N28_1Fin.unsep_of_log hJ hL he hfar
  have hpc : IsPathConnected (connectedComponentIn Jᶜ 0) :=
    (hJ.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).mp
      (isConnected_connectedComponentIn_iff.mpr h0)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (mem_connectedComponentIn h0) (R : ℂ) hcomp
  have hRn : (R : ℂ) ∉ Metric.ball (0 : ℂ) R := by simp [Complex.norm_real, abs_of_pos hR]
  obtain ⟨z, hzcl, hzn, δ, hδcl, hδγ⟩ := path_to_frontier_in_closure
    (Metric.ball (0 : ℂ) R) Metric.isOpen_ball (Metric.mem_ball_self hR) hRn γ
  have hδ (t : I) : δ t ∈ range f :=
    hball (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
      (hδcl (mem_range_self t)))
  let a : I → X := fun t => Classical.choose (hδ t)
  have ha (t : I) : f (a t) = δ t := Classical.choose_spec (hδ t)
  have hac : Continuous a := hf.isEmbedding.isInducing.continuous_iff.mpr (by
    have hh : f ∘ a = δ := funext ha
    rw [hh]
    exact δ.continuous)
  have ha0 : a 0 = p := hf.injective ((ha 0).trans (δ.source.trans hp.symm))
  let α : Path p (a 1) := ⟨⟨a, hac⟩, ha0, rfl⟩
  have ha1 : a 1 ∉ f ⁻¹' Metric.ball (0 : ℂ) R := by
    simpa only [mem_preimage, ha 1, δ.target] using hzn
  obtain ⟨t, s, hst⟩ := hsep (a 1) ha1 α.symm
  have hdγ : δ (unitInterval.symm t) ∈ range γ := hδγ (mem_range_self _)
  obtain ⟨u, hu⟩ := hdγ
  have hmem : γ u ∈ J := by
    refine ⟨s, ?_⟩
    exact (congrArg f hst).trans ((ha (unitInterval.symm t)).trans hu.symm)
  exact connectedComponentIn_subset _ _ (hγ u) hmem

end CriticalFK.P03
