import CriticalFK.S45Defs

/-!
# P292, part 1: topology of arcs (`S45.ArcsReach`)

A family of arcs which is closed in `Ω`: near a point it is the closed embedded image of the line, so a compact part of the
line is seen in a small closed disk.
-/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology

namespace CriticalFK.P292

open CriticalFK.S45

variable {Ω c : Set ℂ}

/-- The part of the curve in a compact subset of `Ω` is compact. -/
theorem compact_part (hc : IsOpen (Ω \ c)) {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) : IsCompact (c ∩ K) := by
  have h : c ∩ K = K ∩ (Ω \ c)ᶜ := by
    ext x
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
    exact ⟨fun h => ⟨h.2, fun _ => h.1⟩, fun h => ⟨h.2 (hKΩ h.1), h.1⟩⟩
  rw [h]
  exact hK.inter_right hc.isClosed_compl

/-- The times at which the arc is in a closed set `F ⊆ U` form a compact set. -/
theorem compact_times (hc : IsOpen (Ω \ c)) {U : Set ℂ} (hU : U ⊆ Ω) {g : ℝ → ℂ} (hg : IsEmbedding g)
    (hr : range g = c ∩ U) {F : Set ℂ} (hF : IsCompact F) (hFU : F ⊆ U) : IsCompact (g ⁻¹' F) := by
  have h1 : IsCompact (c ∩ F) := compact_part hc hF (hFU.trans hU)
  have h2 : g ⁻¹' F = g ⁻¹' (c ∩ F) := by
    ext t
    have : g t ∈ c ∩ U := hr ▸ mem_range_self t
    exact ⟨fun h => ⟨this.1, h⟩, fun h => h.2⟩
  rw [h2]
  refine (hg.isInducing.isCompact_preimage_iff ?_).2 h1
  rw [hr]
  exact inter_subset_inter_right _ hFU

/-- The ends of an excursion inside a chart. -/
theorem ends_le_two (hc : IsOpen (Ω \ c)) {U : Set ℂ} (hU : U ⊆ Ω) {g : ℝ → ℂ} (hg : IsEmbedding g)
    (hr : range g = c ∩ U) {z : ℂ} {R : ℝ} (hF : closedBall z R ⊆ U) {p : ℂ} (hp : p ∈ c ∩ ball z R) :
    (closure (piece c z R p) ∩ sphere z R).encard ≤ 2 := by
  have hsub : piece c z R p ⊆ c ∩ ball z R := connectedComponentIn_subset _ _
  have hrg : piece c z R p ⊆ range g := by
    rw [hr]
    exact fun x hx => ⟨(hsub hx).1, hF (ball_subset_closedBall (hsub hx).2)⟩
  set J := g ⁻¹' piece c z R p with hJ
  have himg : g '' J = piece c z R p := image_preimage_eq_of_subset hrg
  have hJc : IsPreconnected J := by
    rw [← hg.isInducing.isPreconnected_image, himg]
    exact isPreconnected_connectedComponentIn
  have hJn : J.Nonempty := by
    obtain ⟨t, ht⟩ := hrg (mem_connectedComponentIn hp)
    exact ⟨t, by rw [hJ, mem_preimage, ht]; exact mem_connectedComponentIn hp⟩
  have hT := compact_times hc hU hg hr (isCompact_closedBall z R) hF
  have hJT : J ⊆ g ⁻¹' closedBall z R := fun t ht => ball_subset_closedBall (hsub ht).2
  have hcl : IsCompact (closure J) := hT.of_isClosed_subset isClosed_closure (closure_minimal hJT hT.isClosed)
  have h1 : closure (piece c z R p) ⊆ g '' closure J := by
    refine closure_minimal ?_ (hcl.image hg.continuous).isClosed
    rw [← himg]
    exact image_mono subset_closure
  have hb : BddBelow J := hT.bddBelow.mono hJT
  have ha : BddAbove J := hT.bddAbove.mono hJT
  have h2 : closure (piece c z R p) ∩ sphere z R ⊆ {g (sInf J), g (sSup J)} := by
    rintro x ⟨hx, hxs⟩
    obtain ⟨t, ht, rfl⟩ := h1 hx
    have hnJ : t ∉ J := fun h => (mem_ball.1 (hsub h).2).ne hxs
    have h3 : t ∈ Icc (sInf J) (sSup J) := closure_minimal (subset_Icc_csInf_csSup hb ha) isClosed_Icc ht
    have h4 : t ∉ Ioo (sInf J) (sSup J) := fun h => hnJ (IsConnected.Ioo_csInf_csSup_subset ⟨hJn, hJc⟩ hb ha h)
    rcases h3.1.eq_or_lt with h5 | h5
    · exact Or.inl (by rw [h5])
    · rcases h3.2.eq_or_lt with h6 | h6
      · exact Or.inr (by rw [mem_singleton_iff, h6])
      · exact absurd ⟨h5, h6⟩ h4
  exact (encard_le_encard h2).trans (Set.encard_insert_le _ _ |>.trans (by rw [Set.encard_singleton]; norm_num))

/-- Step 0. The first half. -/
theorem reach (h : Arcs Ω c) {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ r > (0 : ℝ), ∀ x ∈ c ∩ K, ¬ connectedComponentIn (c ∩ Ω) x ⊆ ball x r := by
  refine (compact_part h.closed hK hKΩ).induction_on
    (p := fun T => ∃ r > (0 : ℝ), ∀ x ∈ T, ¬ connectedComponentIn (c ∩ Ω) x ⊆ ball x r)
    ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r, hr, h1⟩
    exact ⟨r, hr, fun x hx => h1 x (hst hx)⟩
  · rintro s t ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
    refine ⟨min r r', lt_min hr hr', fun x hx hs => ?_⟩
    rcases hx with hx | hx
    · exact h1 x hx (hs.trans (ball_subset_ball (min_le_left _ _)))
    · exact h2 x hx (hs.trans (ball_subset_ball (min_le_right _ _)))
  · rintro x₀ ⟨hx₀, hxK⟩
    obtain ⟨U, hUΩ, hUo, hxU, g, hg, hr⟩ := h.arc x₀ ⟨hx₀, hKΩ hxK⟩
    obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hxU)
    refine ⟨(c ∩ K) ∩ ball x₀ (s / 2), inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds _ (by positivity))), s / 2, by positivity, fun x hx hsub => ?_⟩
    have hxs : dist x x₀ < s / 2 := hx.2
    have hxU' : x ∈ range g := by
      rw [hr]
      exact ⟨hx.1.1, hsU (mem_closedBall.2 (by linarith))⟩
    have h1 : range g ⊆ connectedComponentIn (c ∩ Ω) x := by
      refine (isPreconnected_range hg.continuous).subset_connectedComponentIn hxU' ?_
      rw [hr]
      exact inter_subset_inter_right _ hUΩ
    have h2 : g ⁻¹' closedBall x₀ s = univ := by
      refine eq_univ_of_forall fun t => ?_
      have h3 : dist (g t) x < s / 2 := hsub (h1 (mem_range_self t))
      exact mem_closedBall.2 (by linarith [dist_triangle (g t) x x₀])
    have h3 := compact_times h.closed hUΩ hg hr (isCompact_closedBall x₀ s) hsU
    rw [h2] at h3
    exact noncompact_univ ℝ h3

/-- Step 0. The second half. -/
theorem ends (h : Arcs Ω c) {K : Set ℂ} (hKΩ : K ⊆ Ω) (hK : IsCompact K) :
    ∃ R₀ > (0 : ℝ), ∀ z ∈ K, ∀ R ∈ Ioo 0 R₀, ∀ p ∈ c ∩ ball z R,
      (closure (piece c z R p) ∩ sphere z R).encard ≤ 2 := by
  refine hK.induction_on (p := fun T => ∃ R₀ > (0 : ℝ), ∀ z ∈ T, ∀ R ∈ Ioo 0 R₀, ∀ p ∈ c ∩ ball z R,
      (closure (piece c z R p) ∩ sphere z R).encard ≤ 2)
    ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨r, hr, h1⟩
    exact ⟨r, hr, fun x hx => h1 x (hst hx)⟩
  · rintro s t ⟨r, hr, h1⟩ ⟨r', hr', h2⟩
    refine ⟨min r r', lt_min hr hr', fun x hx R hR => ?_⟩
    rcases hx with hx | hx
    · exact h1 x hx R ⟨hR.1, hR.2.trans_le (min_le_left _ _)⟩
    · exact h2 x hx R ⟨hR.1, hR.2.trans_le (min_le_right _ _)⟩
  · intro x₀ hxK
    by_cases hx₀ : x₀ ∈ c
    · obtain ⟨U, hUΩ, hUo, hxU, g, hg, hr⟩ := h.arc x₀ ⟨hx₀, hKΩ hxK⟩
      obtain ⟨s, hs, hsU⟩ := nhds_basis_closedBall.mem_iff.1 (hUo.mem_nhds hxU)
      refine ⟨ball x₀ (s / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), s / 2, by positivity,
        fun z hz R hR p hp => ends_le_two h.closed hUΩ hg hr (fun w hw => hsU ?_) hp⟩
      have h1 : dist z x₀ < s / 2 := hz
      have h2 : dist w z ≤ R := hw
      exact mem_closedBall.2 (by linarith [dist_triangle w z x₀, hR.2])
    · obtain ⟨s, hs, hsU⟩ := Metric.isOpen_iff.1 h.closed x₀ ⟨hKΩ hxK, hx₀⟩
      refine ⟨ball x₀ (s / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (by positivity)), s / 2, by positivity,
        fun z hz R hR p hp => absurd hp.1 (hsU ?_).2⟩
      have h1 : dist z x₀ < s / 2 := hz
      have h2 : dist p z < R := hp.2
      exact mem_ball.2 (by linarith [dist_triangle p z x₀, hR.2])

/-- An excursion is not a point. -/
theorem piece_nontrivial (h : Arcs Ω c) {z : ℂ} {R : ℝ} {p : ℂ} (hp : p ∈ c ∩ ball z R) (hpΩ : p ∈ Ω) :
    ∃ q ∈ piece c z R p, q ≠ p := by
  obtain ⟨U, -, -, hpU, g, hg, hr⟩ := h.arc p ⟨hp.1, hpΩ⟩
  obtain ⟨t, ht⟩ : p ∈ range g := hr ▸ ⟨hp.1, hpU⟩
  have h1 : g ⁻¹' ball z R ∈ 𝓝 t := (isOpen_ball.preimage hg.continuous).mem_nhds (by rw [mem_preimage, ht]; exact hp.2)
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhds_iff.1 h1
  have h3 : g '' ball t δ ⊆ piece c z R p := by
    refine ((convex_ball t δ).isPreconnected.image _ hg.continuous.continuousOn).subset_connectedComponentIn
      ⟨t, mem_ball_self hδ, ht⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(hr ▸ mem_range_self s : g s ∈ c ∩ U).1, h2 hs⟩
  refine ⟨g (t + δ / 2), h3 ⟨_, ?_, rfl⟩, fun he => ?_⟩
  · rw [mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  · have := hg.injective (he.trans ht.symm)
    linarith

end CriticalFK.P292
