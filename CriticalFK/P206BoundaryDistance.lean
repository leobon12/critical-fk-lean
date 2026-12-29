import CriticalFK.P206BoundaryCode
import CriticalFK.P206SleeveLocal
import Mathlib.Topology.MetricSpace.Thickening

/-! Boundary convergence expressed without a choice of conformal chart. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P206
open S10 P205

theorem isOpen_loop_trace_hit {O : Region} (hO : IsOpen O) :
    IsOpen {η : ST3.Loop | (η.trace ∩ O).Nonempty} := by
  open ST3 in
  have hq : IsOpen (loopOf ⁻¹' {η : Loop | (η.trace ∩ O).Nonempty}) := by
    have he : loopOf ⁻¹' {η : Loop | (η.trace ∩ O).Nonempty} =
        ⋃ t : LoopCircle, {f : ParametrizedLoop | f t ∈ O} := by
      ext f
      simp only [mem_preimage, mem_setOf_eq, trace_loopOf, mem_iUnion]
      constructor
      · rintro ⟨y, ⟨t, rfl⟩, hy⟩; exact ⟨t, hy⟩
      · rintro ⟨t, ht⟩; exact ⟨f t, ⟨t, rfl⟩, ht⟩
    rw [he]
    exact isOpen_iUnion fun t => hO.preimage (continuous_eval_const t)
  open ST3 in
  rw [Metric.isOpen_iff]
  intro η hη
  have hη' : (Quot.out η : ParametrizedLoop) ∈ loopOf ⁻¹'
      {η : Loop | (η.trace ∩ O).Nonempty} := by
    change ((loopOf (Quot.out η)).trace ∩ O).Nonempty
    rwa [show loopOf (Quot.out η) = η from Quot.out_eq η]
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hq _ hη'
  refine ⟨ε, hε, fun ζ hζ => ?_⟩
  have hd : rawLoopDist (Quot.out η) (Quot.out ζ) < ε := by
    rw [Metric.mem_ball, dist_comm] at hζ
    exact hζ
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := exists_lt_of_csInf_lt (range_nonempty _) hd
  have hm := hb (show (Quot.out ζ : ParametrizedLoop).comp ⟨h, h.continuous⟩ ∈
      Metric.ball _ ε by rwa [Metric.mem_ball, dist_comm])
  change ((loopOf _).trace ∩ O).Nonempty at hm
  rw [trace_loopOf] at hm
  have he : range ((Quot.out ζ : ParametrizedLoop).comp ⟨h, h.continuous⟩) = ζ.trace := by
    change range ((Quot.out ζ : ParametrizedLoop) ∘ h) = _
    rw [h.surjective.range_comp]
    rfl
  rwa [he] at hm

theorem measurableSet_loop_trace_subset {C : Region} (hC : IsClosed C) :
    MeasurableSet {η : ST3.Loop | η.trace ⊆ C} := by
  convert (isOpen_loop_trace_hit hC.isOpen_compl).measurableSet.compl using 1
  ext η
  simp only [mem_compl_iff, mem_setOf_eq, Set.Nonempty, mem_inter_iff, mem_compl_iff,
    subset_def]
  constructor
  · intro h ⟨x, hx, hn⟩; exact hn (h x hx)
  · intro h x hx
    by_contra hn
    exact h ⟨x, hx, hn⟩

local instance : MetricSpace Sph := Lib.CurveBorel.sphMetric

def boundaryDistance (K : Region) (z : ℂ) : ℝ := infDist (pt z) K

theorem continuous_boundaryDistance (K : Region) : Continuous (boundaryDistance K) :=
  (continuous_infDist_pt K).comp OnePoint.continuous_coe

theorem boundaryZero_of_chart_limit {f : SphereMap} {V K : Region}
    (hf : Extended f disc V) (hK : IsCompact K) (hne : K.Nonempty)
    (hKV : Disjoint K V) {O : Set ℂ} {u : ℂ → ℝ}
    (hlim : ∀ ε > 0, ∃ r < 1, ∀ z ∈ O,
      r < ‖inv f (pt z)‖ → |u z| < ε)
    (hOV : O ⊆ flat V) : BoundaryZero O (boundaryDistance K) u := by
  intro ε hε
  obtain ⟨r, hr, hb⟩ := hlim ε hε
  obtain ⟨hc, hsub⟩ := inner_compact hf hr
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hc.isClosed.isOpen_compl
    (show K ⊆ ((fun z => f (pt z)) '' closedBall 0 r)ᶜ from
      fun x hx hy => disjoint_left.mp hKV hx (hsub hy))
  refine ⟨δ, hδ, fun z hz hdz => hb z hz ?_⟩
  by_contra hn
  have hi := hth ((mem_thickening_iff_infDist_lt hne).mpr hdz)
  exact hi ⟨inv f (pt z), mem_closedBall_zero_iff.mpr (le_of_not_gt hn),
    (inv_spec hf (hOV hz)).2⟩

theorem chart_limit_of_boundaryZero {f : SphereMap} {V K : Region}
    (hf : Extended f disc V) (hVK : frontier V ⊆ K)
    {O : Set ℂ} {u : ℂ → ℝ} (hOV : O ⊆ flat V)
    (hlim : BoundaryZero O (boundaryDistance K) u) :
    ∀ ε > 0, ∃ r < 1, ∀ z ∈ O,
      r < ‖inv f (pt z)‖ → |u z| < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := hlim ε hε
  have ho : IsOpen {x : Sph | infDist x K < δ} :=
    isOpen_lt (continuous_infDist_pt K) continuous_const
  obtain ⟨r, -, hr, hc⟩ := boundary_collar hf ho
    (fun x hx => by change infDist x K < δ; rw [infDist_zero_of_mem (hVK hx)]; exact hδ)
  refine ⟨r, hr, fun z hz hzr => hb z hz ?_⟩
  have hs := inv_spec hf (hOV hz)
  have h := hc (inv f (pt z)) hzr hs.1
  rwa [hs.2] at h

theorem boundaryZero_iff_chart_limit {f : SphereMap} {V K : Region}
    (hf : Extended f disc V) (hK : IsCompact K) (hne : K.Nonempty)
    (hKV : Disjoint K V) (hVK : frontier V ⊆ K)
    {O : Set ℂ} {u : ℂ → ℝ} (hOV : O ⊆ flat V) :
    BoundaryZero O (boundaryDistance K) u ↔
      ∀ ε > 0, ∃ r < 1, ∀ z ∈ O, r < ‖inv f (pt z)‖ → |u z| < ε :=
  ⟨chart_limit_of_boundaryZero hf hVK hOV,
    fun h => boundaryZero_of_chart_limit hf hK hne hKV h hOV⟩

theorem measurable_boundaryDistance {X : Type} [MeasurableSpace X]
    {K : X → Region} (hne : ∀ x, (K x).Nonempty)
    (hK : ∀ C : Region, IsClosed C → MeasurableSet {x | K x ⊆ C}) (z : ℂ) :
    Measurable (fun x => boundaryDistance (K x) z) := by
  apply measurable_of_Iio
  intro r
  have hc : IsClosed {y : Sph | r ≤ dist (pt z) y} :=
    isClosed_le continuous_const (continuous_const.dist continuous_id)
  convert (hK _ hc).compl using 1
  ext x
  simp only [mem_preimage, mem_Iio, mem_compl_iff, mem_setOf_eq, boundaryDistance,
    infDist_lt_iff (hne x), subset_def]
  push Not
  rfl

theorem measurable_arc_boundaryDistance (z : ℂ) :
    Measurable (fun a : ArcData => boundaryDistance a.arc.trace z) := by
  apply measurable_boundaryDistance (fun a : ArcData =>
    show a.arc.trace.Nonempty from ⟨a.arc.start, ⟨0, by norm_num, rfl⟩⟩)
  intro C hC
  exact measurable_arcCode.fst (Lib.N79_1Graphs.measurableSet_trace_subset hC)

theorem measurable_wall_boundaryDistance (z : ℂ) :
    Measurable (fun W : S10.Wall => boundaryDistance W.loop.trace z) := by
  apply measurable_boundaryDistance (K := fun W : S10.Wall => W.loop.trace)
    (fun W => P170.trace_nonempty W.loop)
  intro C hC
  exact measurable_wallCode.fst (measurableSet_loop_trace_subset hC)

end CriticalFK.P206
