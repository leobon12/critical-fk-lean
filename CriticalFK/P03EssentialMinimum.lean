import CriticalFK.P03LoopMinimum
import Mathlib.Topology.Sequences

/-! A shortest essential loop in a compact trace avoiding the origin. -/
noncomputable section
open Set Filter Topology unitInterval
open scoped ENNReal NNReal
open LQGMetric.MetricGeometry QuantumZipper.CA.Topo
namespace CriticalFK.P03

theorem loopDeg_congr_map {c d : C(I, ℂ)} (hc : ∀ t, c t ≠ 0)
    (hd : ∀ t, d t ≠ 0) (he : c = d) : loopDeg c hc = loopDeg d hd := by
  subst d
  rfl

def EssentialLoop {X : Type*} [TopologicalSpace X] (K : Set X)
    (f : C(X, ℂ)) (c : C(I, X)) : Prop :=
  range c ⊆ K ∧ c 0 = c 1 ∧
    ∃ h : ∀ t, (f.comp c) t ≠ 0, loopDeg (f.comp c) h ≠ 0

theorem interval_clock_surjective (θ : C(I, I)) (h0 : θ 0 = 0) (h1 : θ 1 = 1) :
    Function.Surjective θ := by
  intro t
  have hh := (isPreconnected_univ (α := I)).intermediate_value
    (mem_univ (0 : I)) (mem_univ (1 : I)) θ.continuous.continuousOn
  rw [h0, h1] at hh
  obtain ⟨s, _, hs⟩ := hh (show t ∈ Icc (0 : I) 1 from ⟨bot_le, le_top⟩)
  exact ⟨s, hs⟩

theorem essentialLoop_reparam {X : Type*} [TopologicalSpace X]
    {K : Set X} {f : C(X, ℂ)} {c d : C(I, X)} (θ : C(I, I))
    (h0 : θ 0 = 0) (h1 : θ 1 = 1) (he : ∀ t, d (θ t) = c t)
    (hc : EssentialLoop K f c) : EssentialLoop K f d := by
  have hs := interval_clock_surjective θ h0 h1
  have hdc : d 0 = d 1 := by
    rw [← h0, he, ← h1, he, hc.2.1]
  have hd0 : ∀ t, (f.comp d) t ≠ 0 := by
    intro t
    obtain ⟨s, rfl⟩ := hs t
    simpa only [ContinuousMap.comp_apply, he] using hc.2.2.choose s
  refine ⟨?_, hdc, hd0, ?_⟩
  · rintro _ ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := hs t
    rw [he]
    exact hc.1 (mem_range_self s)
  · have heq : (f.comp d).comp θ = f.comp c := by ext t; simp only [ContinuousMap.comp_apply, he]
    have hdeg := loopDeg_comp_clock (f.comp d) hd0 (congrArg f hdc) θ h0 h1
    have heq' := loopDeg_congr_map (fun t => hd0 (θ t)) hc.2.2.choose heq
    exact (hdeg.symm.trans heq').symm ▸ hc.2.2.choose_spec

theorem essentialLoop_length_pos {X : Type*} [MetricSpace X]
    {K : Set X} {f : C(X, ℂ)} {c : C(I, X)} (hc : EssentialLoop K f c) :
    0 < eVariationOn c univ := by
  by_contra hn
  have hz : eVariationOn c univ = 0 := le_antisymm (le_of_not_gt hn) bot_le
  have hconst : f.comp c = ContinuousMap.const I (f (c 0)) := by
    ext t
    exact congrArg f (edist_eq_zero.mp ((eVariationOn.eq_zero_iff c).mp hz t
      (mem_univ t) 0 (mem_univ 0)))
  obtain ⟨h, hh⟩ := hc.2.2
  have hn0 : f (c 0) ≠ 0 := h 0
  exact hh ((loopDeg_congr_map h (fun _ => hn0) hconst).trans (loopDeg_const _ hn0))

theorem isClosed_essentialLoop {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (f : C(X, ℂ))
    (hzero : ∀ x ∈ K, f x ≠ 0) : IsClosed {c | EssentialLoop K f c} := by
  apply IsSeqClosed.isClosed
  intro c d hc hcd
  have hdK : range d ⊆ K := by
    rintro _ ⟨t, rfl⟩
    exact hK.isClosed.mem_of_tendsto
      ((continuous_eval_const t).tendsto d |>.comp hcd)
      (Eventually.of_forall fun n => (hc n).1 (mem_range_self t))
  have hd01 : d 0 = d 1 := isClosed_eq (continuous_eval_const (0 : I))
    (continuous_eval_const (1 : I)) |>.mem_of_tendsto hcd
      (Eventually.of_forall fun n => (hc n).2.1)
  have hd0 : ∀ t, (f.comp d) t ≠ 0 := fun t => hzero _ (hdK (mem_range_self t))
  refine ⟨hdK, hd01, hd0, ?_⟩
  obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ (X := I)).exists_isMinOn univ_nonempty
    (f.comp d).continuous.norm.continuousOn
  have hr : 0 < ‖(f.comp d) t₀‖ := norm_pos_iff.mpr (hd0 t₀)
  have ht : Tendsto (fun n => f.comp (c n)) atTop (𝓝 (f.comp d)) :=
    (ContinuousMap.continuous_postcomp f).tendsto d |>.comp hcd
  have he := ht.eventually (Metric.ball_mem_nhds _ hr)
  obtain ⟨n, hn⟩ := he.exists
  have hclose : ∀ t, ‖(f.comp (c n)) t - (f.comp d) t‖ < ‖(f.comp d) t‖ := by
    intro t
    exact (show ‖(f.comp (c n)) t - (f.comp d) t‖ < ‖(f.comp d) t₀‖ from
      by simpa only [dist_eq_norm] using (ContinuousMap.dist_lt_iff hr).mp hn t).trans_le
        (ht₀ (mem_univ t))
  have heq := loopDeg_eq_of_norm_sub_lt (f.comp (c n)) (f.comp d)
    (hc n).2.2.choose hd0 (congrArg f (hc n).2.1) (congrArg f hd01) hclose
  exact heq ▸ (hc n).2.2.choose_spec

theorem exists_shortest_essential_loop {X : Type*} [MetricSpace X]
    {K : Set X} (hK : IsCompact K) (f : C(X, ℂ))
    (hzero : ∀ x ∈ K, f x ≠ 0) (c : C(I, X)) (hc : EssentialLoop K f c)
    (hcfin : eVariationOn c univ < ∞) :
    ∃ d : C(I, X), EssentialLoop K f d ∧
      eVariationOn d univ ≤ eVariationOn c univ ∧
      ∀ q : C(I, X), EssentialLoop K f q →
        eVariationOn d univ ≤ eVariationOn q univ := by
  obtain ⟨d, hd, _, hdc, hmin⟩ := exists_length_minimizer_in_compact_class hK
    {c | EssentialLoop K f c} (isClosed_essentialLoop hK f hzero)
    (fun _ hc => essentialLoop_length_pos hc)
    (fun _ _ θ h0 h1 he hc => essentialLoop_reparam θ h0 h1 he hc) c hc hc.1 hcfin
  exact ⟨d, hd, hdc, fun q hq => hmin q hq hq.1⟩

end CriticalFK.P03
