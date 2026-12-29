import CriticalFK.P1925Defs
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! P1925. From a neighbourhood of each typical scale to one open set of full measure: the limit law of the scales is unique, balls with null
boundaries may be cut out of each other, and on disjoint open sets the local limits form one continuous function. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1925
open I01 P1402
open P1893 (Generic)
open H22 (hiddenSum markCell)

/-- Open sets W_n which are disjoint, lie in given neighbourhoods of points of G, and cover all but a null set. -/
theorem disjoint_cover {X : Type} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsFiniteMeasure ν] {G : Set X} (hG : ν Gᶜ = 0) (hne : G.Nonempty)
    (V : X → Set X) (hV : ∀ s ∈ G, IsOpen (V s) ∧ s ∈ V s) :
    ∃ (t : ℕ → X) (W : ℕ → Set X), (∀ n, t n ∈ G ∧ IsOpen (W n) ∧ W n ⊆ V (t n)) ∧ Pairwise (Function.onFun Disjoint W) ∧
      ν (⋃ n, W n)ᶜ = 0 := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have h1 : ∀ s : G, ∃ B : Set X, IsOpen B ∧ s.1 ∈ B ∧ B ⊆ V s ∧ ν (frontier B) = 0 := by
    intro s
    obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 (hV s s.2).1 s (hV s s.2).2
    obtain ⟨r', h2, h3⟩ := exists_null_frontier_thickening ν {s.1} hr
    rw [Metric.thickening_singleton] at h3
    exact ⟨Metric.ball s r', Metric.isOpen_ball, Metric.mem_ball_self h2.1, (Metric.ball_subset_ball h2.2.le).trans hrV, h3⟩
  choose B b1 b2 b3 b4 using h1
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable B b1
  have hTne : T.Nonempty := by
    obtain ⟨g, hg⟩ := hne
    have : g ∈ ⋃ s, B s := mem_iUnion.2 ⟨⟨g, hg⟩, b2 _⟩
    rw [← hTU] at this
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi⟩
  obtain ⟨t, ht⟩ := hT.exists_eq_range hTne
  refine ⟨fun n => (t n).1, fun n => B (t n) \ ⋃ i ∈ Finset.range n, closure (B (t i)), fun n => ⟨(t n).2, ?_, sdiff_subset.trans (b3 _)⟩, ?_, ?_⟩
  · exact (b1 _).sdiff (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun i _ => isClosed_closure)
  · intro i j hij
    wlog h : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)).symm
    refine Set.disjoint_left.2 fun x hx hx' => hx'.2 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 h, subset_closure hx.1⟩)
  · refine measure_mono_null (t := Gᶜ ∪ ⋃ n, frontier (B (t n))) (fun x hx => ?_)
      (measure_union_null hG (measure_iUnion_null fun n => b4 _))
    by_contra hno
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_iUnion, not_exists] at hno
    obtain ⟨hxG, hf⟩ := hno
    have hex : ∃ n, x ∈ closure (B (t n)) := by
      have : x ∈ ⋃ s, B s := mem_iUnion.2 ⟨⟨x, hxG⟩, b2 _⟩
      rw [← hTU] at this
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 this
      rw [ht] at hi
      obtain ⟨n, rfl⟩ := hi
      exact ⟨n, subset_closure hxi⟩
    refine hx (mem_iUnion.2 ⟨Nat.find hex, ?_, ?_⟩)
    · by_contra h
      exact hf (Nat.find hex) ⟨Nat.find_spec hex, by rwa [(b1 _).interior_eq]⟩
    · intro h
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
      exact Nat.find_min hex (Finset.mem_range.1 hi) hxi

theorem limit_unique {X : Type} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] {μ : ℕ → Measure X}
    {ν ν' : Measure X} (h : S03.WeakLimit μ ν) (h' : S03.WeakLimit μ ν') : ν = ν' := by
  have := h.2.1
  have := h'.2.1
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => tendsto_nhds_unique (h.2.2 f) (h'.2.2 f)

/-- **Gluing.** -/
theorem glue (hL : LocalSum) (hT : P1893.Typical) : CriticalFK.H22.Gap7 := by
  intro c hc bound P hP hlim
  obtain ⟨ok, h1, h2⟩ := hL c hc bound P hP hlim
  by_cases hR : ∃ R₀ : Measure ChartScales, S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀
  swap
  · exact ⟨ok, fun _ => 0, ∅, h1, ⟨isOpen_empty, fun R₀ h => (hR ⟨R₀, h⟩).elim⟩, continuousOn_const, fun s hs => hs.elim, fun s hs => hs.elim⟩
  obtain ⟨R₀, hR⟩ := hR
  have := hR.2.1
  have hG : R₀ {s | Generic c s}ᶜ = 0 := hT c hc bound P hP hlim R₀ hR
  by_cases hne : {s | Generic c s}.Nonempty
  swap
  · refine ⟨ok, fun _ => 0, ∅, h1, ⟨isOpen_empty, fun R₁ h => ?_⟩, continuousOn_const, fun s hs => hs.elim, fun s hs => hs.elim⟩
    rw [← limit_unique hR h, ← not_nonempty_iff_eq_empty.1 hne]
    exact hG
  choose! V F v1 v2 v3 v4 v5 using h2
  obtain ⟨t, W, w1, w2, w3⟩ := disjoint_cover R₀ hG hne V fun s hs => ⟨v1 s hs, v2 s hs⟩
  let φ : ChartScales → ℝ := fun s => if h : ∃ n, s ∈ W n then F (t h.choose) s else 0
  have hφ : ∀ n, ∀ s ∈ W n, φ s = F (t n) s := by
    intro n s hs
    have hex : ∃ n, s ∈ W n := ⟨n, hs⟩
    have e : hex.choose = n := by
      by_contra hne
      exact Set.disjoint_left.1 (w2 hne) hex.choose_spec hs
    simp only [φ, dite_eq_left hex, e]
  refine ⟨ok, φ, ⋃ n, W n, h1, ⟨isOpen_iUnion fun n => (w1 n).2.1, fun R₁ h => by rw [← limit_unique hR h]; exact w3⟩, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    have h3 := (v3 (t n) (w1 n).1).continuousAt ((v1 _ (w1 n).1).mem_nhds ((w1 n).2.2 hn))
    refine (h3.congr ?_).continuousWithinAt
    filter_upwards [(w1 n).2.1.mem_nhds hn] with s' hs'
    exact (hφ n s' hs').symm
  · intro s hs
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    rw [hφ n s hn]
    exact v4 _ (w1 n).1 s ((w1 n).2.2 hn)
  · intro s hs K _ δ hδ
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    obtain ⟨V', o, hs', n₀, h4⟩ := v5 _ (w1 n).1 s ((w1 n).2.2 hn) δ hδ
    refine ⟨V' ∩ W n, o.inter (w1 n).2.1, ⟨hs', hn⟩, (eventually_ge_atTop n₀).mono fun j hj k hk hkV _ m hm => ?_⟩
    have h5 := h4 j hj k hk.1 hk.2 hkV.1 m hm
    refine ⟨h5.1, ?_⟩
    have h6 : φ (keyScales c (P j) k) = F (t n) (keyScales c (P j) k) := hφ n _ hkV.2
    change |_ - φ (keyScales c (P j) k)| ≤ δ
    rw [h6]
    exact h5.2

end CriticalFK.P1925
#print axioms CriticalFK.P1925.glue
