import CriticalFK.P03PositiveWinding
import CriticalFK.P03SeparatorEssential
import CriticalFK.P03CodeLoops
import CriticalFK.P03RegularMetric
import CriticalFK.S02DefsSphere

/-! Short separating loops give winding-one detours in a planar metric chart.
The extraction preserves the original trace and does not increase length. -/
noncomputable section
open Set Filter Topology unitInterval IGBlueprint
open scoped ENNReal Classical
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

theorem short_positive_loop_of_separating {X : Type*} [MetricSpace X]
    (f : C(X, ℂ)) (hf : IsOpenEmbedding f) (p : X) (hp : f p = 0)
    (hl : HasShortSeparatingLoops p) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ x : X, ∃ d : Path x x, (∀ t, f (d t) ≠ 0) ∧
      (∀ t, ‖f (d t)‖ < ε) ∧ pathLength d < ENNReal.ofReal η ∧
      ∃ θ : C(I, ℝ), θ 1 - θ 0 = 2 * Real.pi ∧
        ∀ t, f (d t) = (‖f (d t)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  obtain ⟨a, ha, hab⟩ := Metric.isOpen_iff.mp hf.isOpen_range 0 ⟨p, hp⟩
  let R := min (ε / 2) (a / 2)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hRε : R < ε := (min_le_left _ _).trans_lt (by linarith)
  have hRa : R < a := (min_le_right _ _).trans_lt (by linarith)
  have hball : Metric.closedBall (0 : ℂ) R ⊆ range f := by
    intro z hz
    exact hab (hz.trans_lt hRa)
  have hN : f ⁻¹' Metric.ball (0 : ℂ) R ∈ 𝓝 p :=
    f.continuous.continuousAt.preimage_mem_nhds (by
      rw [hp]
      exact Metric.ball_mem_nhds _ hR)
  obtain ⟨x, c, hc, hlen, hsep⟩ := hl _ hN η hη
  have hc0 (t : I) : f (c t) ≠ 0 := by
    intro he
    exact (hc (mem_range_self t)).2 (hf.injective (he.trans hp.symm))
  obtain ⟨q, hq, hql⟩ := essential_subloop_of_no_log f hf.injective c hc0
    (separating_trace_has_no_log f hf p hp hR hball c hc hsep)
  obtain ⟨y, d, hdr, hdl, θ, hθ, he⟩ := positive_winding_loop_in_trace
    (isCompact_range c.continuous) f hf.injective
    (fun z hz => by obtain ⟨t, rfl⟩ := hz; exact hc0 t) q hq
    (hql.trans_lt (hlen.trans_le le_top))
  refine ⟨y, d, ?_, ?_, (hdl.trans hql).trans_lt hlen, θ, hθ, he⟩
  · intro t
    obtain ⟨u, hu⟩ := hdr (mem_range_self t)
    exact hu ▸ hc0 u
  · intro t
    have hh := (hc (hdr (mem_range_self t))).1
    exact (show ‖f (d t)‖ < R by simpa using hh).trans hRε

theorem code_pathLength {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞)
    {x y : U} (c : Path x y) :
    P02.curveLength d c.toContinuousMap =
      @pathLength U (finiteLocalMetric d hd hf).toPseudoEMetricSpace x y c := by
  rw [P02.curveLength_eq_library d hd]
  rfl

theorem finite_code_winding_detours {U : Window} (d : P02.Distance U)
    (hd : P02.IsLocalLengthMetric d) (hf : ∀ x y : U, d (x, y) < ∞)
    (hl : CodeShortLoops d) (p : U) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ γ : C(I, U), S02.WindsOne γ p ∧
      (∀ t, ‖(γ t : ℂ) - p‖ < ε) ∧ P02.curveLength d γ < ENNReal.ofReal η := by
  letI := finiteLocalMetric d hd hf
  let f : C(U, ℂ) := ⟨fun z => (z : ℂ) - p, by fun_prop⟩
  have hfo : IsOpenEmbedding f := by
    exact (Homeomorph.subRight (p : ℂ)).isOpenEmbedding.comp
      U.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨x, c, hc0, hcr, hcl, θ, hθ, he⟩ :=
    short_positive_loop_of_separating f hfo p (sub_self _) (hl hd p) hε hη
  refine ⟨c.toContinuousMap, ⟨c.source.trans c.target.symm, ?_, θ, hθ, he⟩,
    hcr, ?_⟩
  · intro t ht
    exact hc0 t (sub_eq_zero.mpr ht)
  · rwa [code_pathLength d hd hf]

end CriticalFK.P03
