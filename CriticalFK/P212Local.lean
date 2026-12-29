import CriticalFK.P212Tours
import CriticalFK.P211Good
import IGBlueprint.Lib.N28_2P5Loop
import InteractingSLE.Foundations.Topology.Schoenflies.Plane

/-! P212: the outside of a Jordan curve is connected near each of its points; loops of the exploration
are Jordan curves. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal
namespace CriticalFK.P212

/-- Near a point of a Jordan curve the outside lies in one connected set. -/
theorem outside_near {Γ F : Set ℂ} (h : ℂ ≃ₜ ℂ) (hS : h '' sphere 0 1 = Γ) (hB : h '' ball 0 1 = F) {q : ℂ}
    (hq : q ∈ Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ O ∈ 𝓝 q, ∃ E : Set ℂ, IsPreconnected E ∧ E ⊆ ball q ε ∧ Disjoint E (F ∪ Γ) ∧ O \ (F ∪ Γ) ⊆ E ∧ O ∩ Γ ⊆ closure E := by
  rw [← hS] at hq
  obtain ⟨u, hu, rfl⟩ := hq
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨w₀, rfl⟩ : ∃ w, Complex.exp w = u := ⟨Complex.log u, Complex.exp_log hu0⟩
  have hw₀ : w₀.re = 0 := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp] at hu
    exact Real.exp_eq_one_iff _ |>.1 hu
  have hG : Continuous fun w => h (Complex.exp w) := h.continuous.comp Complex.continuous_exp
  obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 ((isOpen_ball : IsOpen (ball (h (Complex.exp w₀)) ε)).preimage hG) w₀
    (mem_ball_self hε)
  have hopen : IsOpenMap fun w => h (Complex.exp w) := h.isOpenMap.comp Complex.isOpenMap_exp
  have hin : ∀ w : ℂ, h (Complex.exp w) ∈ F ∪ Γ ↔ w.re ≤ 0 := by
    intro w
    rw [← hB, ← hS, ← image_union, h.injective.mem_set_image, mem_union, mem_ball_zero_iff, mem_sphere_zero_iff_norm,
      ← le_iff_lt_or_eq, Complex.norm_exp, Real.exp_le_one_iff]
  have hon : ∀ w : ℂ, h (Complex.exp w) ∈ Γ → w.re = 0 := by
    intro w hw
    rw [← hS, h.injective.mem_set_image, mem_sphere_zero_iff_norm, Complex.norm_exp] at hw
    exact (Real.exp_eq_one_iff _).1 hw
  refine ⟨(fun w => h (Complex.exp w)) '' ball w₀ η, (hopen _ isOpen_ball).mem_nhds ⟨w₀, mem_ball_self hη, rfl⟩,
    (fun w => h (Complex.exp w)) '' (ball w₀ η ∩ {w | 0 < w.re}), ?_, ?_, ?_, ?_, ?_⟩
  · exact (((convex_ball w₀ η).inter (convex_halfSpace_gt Complex.reLm.isLinear 0)).isPreconnected).image _ hG.continuousOn
  · rintro _ ⟨w, hw, rfl⟩; exact hb hw.1
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, hw, rfl⟩ hw'
    exact absurd ((hin w).1 hw') (not_le.2 hw.2)
  · rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    exact ⟨w, ⟨hw, not_le.1 fun k => hw' ((hin w).2 k)⟩, rfl⟩
  · rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    have h0 := hon w hw'
    refine image_closure_subset_closure_image hG (mem_image_of_mem _ ?_)
    have ht : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝[>] 0) (𝓝 w) := by
      have : Continuous fun t : ℝ => w + (t : ℂ) := by fun_prop
      have h1 := this.tendsto 0
      simp only [Complex.ofReal_zero, add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds hw), self_mem_nhdsWithin] with t h1 h2
    refine ⟨h1, ?_⟩
    show 0 < (w + (t : ℂ)).re
    rw [Complex.add_re, h0, Complex.ofReal_re, zero_add]; exact h2

/-- A loop tour is a Jordan curve. -/
theorem tour_jordan {β : ℝ≥0 → ℂ} (hc : Continuous β) {a b : ℝ≥0} (h : S05.IsLoopTour β a b) :
    LQGMetric.JordanMap.IsJordanCurve (β '' Icc a b) := by
  have h1 := IGBlueprint.Lib.N28_2P5.loop_jordan (p := fun t : ℝ => β t.toNNReal) (u := (a : ℝ)) (t := (b : ℝ))
    (NNReal.coe_lt_coe.2 h.1) (hc.comp continuous_real_toNNReal).continuousOn ?_ (by simpa using h.2.1)
  · convert h1 using 1
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩, by simp⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.toNNReal, ⟨NNReal.le_toNNReal_of_coe_le ht.1, Real.toNNReal_le_iff_le_coe.2 ht.2⟩, rfl⟩
  · intro s hs t ht e
    have hs0 : (0 : ℝ) ≤ s := a.2.trans hs.1
    have ht0 : (0 : ℝ) ≤ t := a.2.trans ht.1
    have h2 := h.2.2 (x₁ := s.toNNReal) (x₂ := t.toNNReal)
      ⟨NNReal.le_toNNReal_of_coe_le hs.1, (Real.toNNReal_lt_iff_lt_coe hs0).2 hs.2⟩
      ⟨NNReal.le_toNNReal_of_coe_le ht.1, (Real.toNNReal_lt_iff_lt_coe ht0).2 ht.2⟩ e
    rw [← Real.coe_toNNReal s hs0, ← Real.coe_toNNReal t ht0, h2]

/-- Schoenflies for a connected open set whose frontier is a Jordan curve. -/
theorem jordan_homeo {F : Set ℂ} (hF : IsOpen F) (hc : IsPreconnected F) (hn : F.Nonempty)
    (hb : Bornology.IsBounded F) (hJ : LQGMetric.JordanMap.IsJordanCurve (frontier F)) :
    ∃ h : ℂ ≃ₜ ℂ, h '' sphere 0 1 = frontier F ∧ h '' ball 0 1 = F := by
  obtain ⟨p, hp⟩ := hn
  have hpf : p ∈ (frontier F)ᶜ := fun h => h.2 (by rwa [hF.interior_eq])
  have he : connectedComponentIn (frontier F)ᶜ p = F := by
    refine Subset.antisymm (fun z hz => ?_) (hc.subset_connectedComponentIn hp fun z hz h => h.2 (by rwa [hF.interior_eq]))
    by_contra hzF
    obtain ⟨w, hw, hw'⟩ := P211.meets_frontier (isPreconnected_connectedComponentIn (F := (frontier F)ᶜ) (x := p)) hF
      ⟨p, mem_connectedComponentIn hpf, hp⟩ ⟨z, hz, hzF⟩
    exact connectedComponentIn_subset _ _ hw hw'
  obtain ⟨h, h1, h2, -, -⟩ := InteractingSLE.schoenflies_plane hJ hpf (by rw [he]; exact hb)
  exact ⟨h, h1, h2.trans he⟩

end CriticalFK.P212
