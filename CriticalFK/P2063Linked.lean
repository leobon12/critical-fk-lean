import CriticalFK.P2063Rim
import CriticalFK.P1491Disc

/-! P2063: an embedded disk with small flags, whose rim follows a simple closed curve, is uniformly locally connected in the chart (`Linked`);
with the limit of the cells this gives `P1491.Disc`; change of the chart (`Disc.transport`). -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace CriticalFK.P2063
open I01 S03 P1491

section Star
variable {n : ℕ+} {M : ST1.Decorated n}

abbrev flagRange (M : ST1.Decorated n) (t : ST1.Flag n) : Set (ST1.FlagSphere M.1.val) := range (ST1.flagInclusion M.1.val t)

theorem flagRange_connected (t : ST1.Flag n) : IsPreconnected (flagRange M t) := isPreconnected_range (P84.inclusion_continuous _ t)

/-- **From a point of the cell through the inner flags along a connected set**: one reaches every point of this set in the cell, or the rim. -/
theorem star {E : EmbeddedDisk M} (hE : P506.DiskGeometry E) {B : Set (ST1.FlagSphere M.1.val)} (hB : IsPreconnected B) {p}
    (hp : p ∈ E.cell) (hpB : p ∈ B) : ∃ S ⊆ E.cell, IsPreconnected S ∧ p ∈ S ∧
      (∀ a ∈ S, a = p ∨ ∃ t, a ∈ flagRange M t ∧ (flagRange M t ∩ B).Nonempty) ∧ ((S ∩ P1487.rim E).Nonempty ∨ B ⊆ S) := by
  set U : Set (ST1.FlagSphere M.1.val) := {p} ∪ ⋃ t ∈ {t | P874.Has E t ∧ (flagRange M t ∩ B).Nonempty}, flagRange M t with hU
  have hpU : p ∈ U := .inl rfl
  have hSU := connectedComponentIn_subset U p
  have hin : ∀ t, P874.Has E t → flagRange M t ⊆ E.cell := fun t ht => P1487.flag_cell (((P1487.good hE).flags_iff t).2 ht)
  refine ⟨connectedComponentIn U p, ?_, isPreconnected_connectedComponentIn, mem_connectedComponentIn hpU, ?_, ?_⟩
  · intro a ha
    rcases hSU ha with h | h
    · rw [h]; exact hp
    · obtain ⟨t, ht, ha⟩ := mem_iUnion₂.1 h; exact hin t ht.1 ha
  · intro a ha
    rcases hSU ha with h | h
    · exact .inl h
    · obtain ⟨t, ht, ha⟩ := mem_iUnion₂.1 h; exact .inr ⟨t, ha, ht.2⟩
  by_contra hcon
  rw [not_or, not_nonempty_iff_eq_empty] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hrim : ∀ a ∈ connectedComponentIn U p, a ∉ P1487.rim E := fun a ha hr => (h1 ▸ (⟨ha, hr⟩ : a ∈ connectedComponentIn U p ∩ P1487.rim E) : a ∈ (∅ : Set _))
  -- a flag of the star which meets the component lies in it
  have hsub : ∀ t, P874.Has E t → (flagRange M t ∩ B).Nonempty → ∀ a ∈ flagRange M t, a ∈ connectedComponentIn U p →
      flagRange M t ⊆ connectedComponentIn U p := fun t ht htB a ha haS => by
    rw [connectedComponentIn_eq haS]
    exact (flagRange_connected t).subset_connectedComponentIn ha fun z hz => .inr (mem_iUnion₂.2 ⟨t, ⟨ht, htB⟩, hz⟩)
  set A : Set (ST1.Flag n) := {t | P874.Has E t ∧ flagRange M t ⊆ connectedComponentIn U p}
  have hcl : ∀ A : Set (ST1.Flag n), IsClosed (⋃ t ∈ A, flagRange M t) := fun A =>
    (toFinite A).isClosed_biUnion fun t _ => range_closed t
  have hcov : ∀ b : ST1.FlagSphere M.1.val, ∃ t, b ∈ flagRange M t := fun b => by
    obtain ⟨⟨t, r⟩, rfl⟩ := Quotient.exists_rep b; exact ⟨t, r, rfl⟩
  obtain ⟨u, hu, hpu⟩ := (P1487.cell_cases hE hp).resolve_left (hrim p (mem_connectedComponentIn hpU))
  have huA : u ∈ A := ⟨hu, hsub u hu ⟨p, hpu, hpB⟩ p hpu (mem_connectedComponentIn hpU)⟩
  by_cases h3 : ∃ b ∈ B, b ∈ ⋃ t ∈ Aᶜ, flagRange M t
  · obtain ⟨b, hb, h4, h5⟩ := isPreconnected_closed_iff.1 hB _ _ (hcl A) (hcl Aᶜ) (fun b _ => by
      obtain ⟨t, ht⟩ := hcov b
      by_cases h : t ∈ A
      · exact .inl (mem_iUnion₂.2 ⟨t, h, ht⟩)
      · exact .inr (mem_iUnion₂.2 ⟨t, h, ht⟩)) ⟨p, hpB, mem_iUnion₂.2 ⟨u, huA, hpu⟩⟩ h3
    obtain ⟨t, ht, hbt⟩ := mem_iUnion₂.1 h4
    obtain ⟨s, hs, hbs⟩ := mem_iUnion₂.1 h5
    have hbS := ht.2 hbt
    by_cases hsE : P874.Has E s
    · exact hs ⟨hsE, hsub s hsE ⟨b, hbs, hb⟩ b hbs hbS⟩
    · exact hrim b hbS (P1487.rim_of_flag hE hsE ⟨hbs, hin t ht.1 hbt⟩)
  · refine h2 fun b hb => ?_
    obtain ⟨t, ht⟩ := hcov b
    by_cases h : t ∈ A
    · exact h.2 ht
    · exact absurd ⟨b, hb, mem_iUnion₂.2 ⟨t, h, ht⟩⟩ h3
end Star

/-- Close points of the sphere lie in a small connected set. -/
theorem sphere_linked {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u v : ST1.Sphere, dist u v < δ → ∃ S : Set ST1.Sphere, IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧
    ∀ a ∈ S, dist a u < ε := by
  have h1 : ∀ x : ST1.Sphere, ∃ V, IsOpen V ∧ x ∈ V ∧ IsPreconnected V ∧ V ⊆ ball x (ε/2) := fun x => by
    obtain ⟨V, hV, ho, hx, hc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x (ball x (ε/2)) (ball_mem_nhds x (half_pos hε))
    exact ⟨V, ho, hx, hc.isPreconnected, hV⟩
  choose V ho hx hc hV using h1
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := ST1.Sphere)) (c := V) ho fun x _ => mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨δ, hδ, fun u v huv => ?_⟩
  obtain ⟨x, hxu⟩ := H u trivial
  have hu := hxu (mem_ball_self hδ)
  refine ⟨V x, hc x, hu, hxu (by rwa [mem_ball, dist_comm]), fun a ha => ?_⟩
  have h2 : dist a x < ε/2 := hV x ha
  have h3 : dist u x < ε/2 := hV x hu
  linarith [dist_triangle_right a u x]

section Limit
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {K : ∀ n, EmbeddedDisk (M n)} {g : ∀ n, ST1.FlagSphere (M n).1.val ≃ₜ ST1.Sphere}
  {γ : ℝ → ST1.Sphere}

/-- **Uniform local connectivity of the cells.** -/
theorem cell_linked (hK : ∀ᶠ n in atTop, P506.DiskGeometry (K n)) (H : Follows K (fun n => g n) γ) (h01 : γ 0 = γ 1)
    (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ∀ a ∈ flagRange (M n) t, ∀ b ∈ flagRange (M n) t, dist (g n a) (g n b) < ε) :
    Linked (fun n => (K n).cell) fun n => g n := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := rim_linked hK H h01 (ε := ε/8) (by positivity)
  set ε' := min (ε/16) (δ₁/8) with hε'
  have he0 : 0 < ε' := by positivity
  have he1 : ε' ≤ ε/16 := min_le_left _ _
  have he2 : ε' ≤ δ₁/8 := min_le_right _ _
  obtain ⟨δ, hδ, h2⟩ := sphere_linked he0
  refine ⟨min δ ε', by positivity, ?_⟩
  filter_upwards [hK, h1, hm ε' he0] with n hE h3 h4 p hp q hq hd
  obtain ⟨S, hS, hpS, hqS, hSs⟩ := h2 _ _ (hd.trans_le (min_le_left _ _))
  have hB : IsPreconnected (g n ⁻¹' S) := (g n).isPreconnected_preimage.2 hS
  -- the star of the set is small
  have hst : ∀ {o}, ∀ {S' : Set _}, dist (g n o) (g n p) < ε' → (∀ a ∈ S', a = o ∨ ∃ t, a ∈ flagRange (M n) t ∧ (flagRange (M n) t ∩ g n ⁻¹' S).Nonempty) →
      ∀ a ∈ S', dist (g n a) (g n p) < 2*ε' := fun {o S'} ho hS' a ha => by
    rcases hS' a ha with rfl | ⟨t, hat, b, hbt, hb⟩
    · linarith
    · linarith [hSs _ hb, h4 t a hat b hbt, dist_triangle (g n a) (g n b) (g n p)]
  obtain ⟨P, a1, a2, a3, a4, a5⟩ := star hE hB hp hpS
  obtain ⟨Q, b1, b2, b3, b4, b5⟩ := star hE hB hq hqS
  have hP := hst (by rw [dist_self]; exact he0) a4
  have hQ := hst (by rw [dist_comm]; exact hd.trans_le (min_le_right _ _)) b4
  have fin : ∀ S' : Set (ST1.FlagSphere (M n).1.val), (∀ a ∈ S', dist (g n a) (g n p) < ε/2) → ∀ a ∈ S', ∀ b ∈ S', dist (g n a) (g n b) < ε :=
    fun S' h a ha b hb => by linarith [h a ha, h b hb, dist_triangle_right (g n a) (g n b) (g n p)]
  rcases a5 with ⟨r, hr, hr'⟩ | a5
  swap
  · exact ⟨P, a1, a2, a3, a5 hqS, fin P fun a ha => by linarith [hP a ha]⟩
  rcases b5 with ⟨s, hs, hs'⟩ | b5
  swap
  · exact ⟨Q, b1, b2, b5 hpS, b3, fin Q fun a ha => by linarith [hQ a ha]⟩
  obtain ⟨R, c1, c2, c3, c4, c5⟩ := h3 r hr' s hs' (by linarith [hP r hr, hQ s hs, dist_triangle_right (g n r) (g n s) (g n p)])
  refine ⟨P ∪ R ∪ Q, union_subset (union_subset a1 (c1.trans (rim_cell _))) b1, (a2.union r hr c3 c2).union s (.inr c4) hs b2, .inl (.inl a3), .inr b3, fin _ ?_⟩
  rintro a ((ha | ha) | ha)
  · linarith [hP a ha]
  · linarith [c5 a ha, hP r hr, dist_triangle (g n a) (g n r) (g n p)]
  · linarith [hQ a ha]

/-- **The cells tend to a closed disc.** -/
theorem cell_disc {ψ : ℂ → ST1.Sphere} (hc : ContinuousOn ψ (closedBall 0 1)) (hi : InjOn ψ (closedBall 0 1))
    (hK : ∀ᶠ n in atTop, P506.DiskGeometry (K n)) (H : Follows K (fun n => g n) γ) (h01 : γ 0 = γ 1)
    (hm : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t, ∀ a ∈ flagRange (M n) t, ∀ b ∈ flagRange (M n) t, dist (g n a) (g n b) < ε)
    (hin : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ (K n).cell, ∃ u ∈ closedBall (0:ℂ) 1, dist (g n p) (ψ u) < ε)
    (hfar : ∀ r < 1, ∃ δ > 0, ∀ᶠ n in atTop, ∀ p, p ∉ (K n).cell → ∀ u ∈ closedBall (0:ℂ) r, δ ≤ dist (g n p) (ψ u)) :
    Disc (fun n => (K n).cell) (fun n => g n) ψ := by
  refine ⟨hc, hi, hin, ?_, cell_linked hK H h01 hm⟩
  rintro _ ⟨u, hu, rfl⟩ ε hε
  obtain ⟨u', hu', hd⟩ : ∃ u' ∈ ball (0:ℂ) 1, dist (ψ u') (ψ u) < ε := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.1 hc u hu ε hε
    have : u ∈ closure (ball (0:ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    obtain ⟨v, hv, hv'⟩ := Metric.mem_closure_iff.1 this δ hδ
    exact ⟨v, hv, h v (ball_subset_closedBall hv) (by rwa [dist_comm])⟩
  obtain ⟨δ, hδ, h⟩ := hfar ‖u'‖ (by simpa using hu')
  filter_upwards [h] with n hn
  refine ⟨(g n).symm (ψ u'), ?_, by rw [Homeomorph.apply_symm_apply]; exact hd⟩
  by_contra hp
  have := hn _ hp u' (by simp)
  rw [Homeomorph.apply_symm_apply, dist_self] at this
  linarith

/-- **Change of the chart.** The chart `h` of other cells `C`, with the image of the cells `K` under placements which are uniformly near. -/
theorem Disc.transport {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {C : ∀ n, Set (X n)} {h : ∀ n, X n → ST1.Sphere} {ψ : ℂ → ST1.Sphere}
    {W : ∀ n, ST1.FlagSphere (M n).1.val ≃ₜ ST1.Sphere} (hD : Disc (fun n => (K n).cell) (fun n => g n) ψ)
    (hW : ∀ ε > 0, ∀ᶠ n in atTop, ∀ p, dist (W n p) (g n p) < ε) (hC : ∀ᶠ n in atTop, IsCompact (C n)) (hh : ∀ᶠ n in atTop, ContinuousOn (h n) (C n))
    (hi : ∀ᶠ n in atTop, InjOn (h n) (C n)) (he : ∀ᶠ n in atTop, h n '' C n = W n '' (K n).cell) : Disc C h ψ := by
  refine ⟨hD.cont, hD.inj, fun ε hε => ?_, fun u hu ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [he, hW (ε/2) (half_pos hε), hD.into (ε/2) (half_pos hε)] with n h1 h2 h3 p hp
    obtain ⟨q, hq, hpq⟩ : h n p ∈ W n '' (K n).cell := h1 ▸ mem_image_of_mem _ hp
    obtain ⟨u, hu, h4⟩ := h3 q hq
    exact ⟨u, hu, by rw [← hpq]; linarith [h2 q, dist_triangle (W n q) (g n q) (ψ u)]⟩
  · filter_upwards [he, hW (ε/2) (half_pos hε), hD.dense u hu (ε/2) (half_pos hε)] with n h1 h2 ⟨q, hq, h3⟩
    obtain ⟨p, hp, hpq⟩ : W n q ∈ h n '' C n := h1 ▸ mem_image_of_mem _ hq
    exact ⟨p, hp, by rw [hpq]; linarith [h2 q, dist_triangle (W n q) (g n q) u]⟩
  · obtain ⟨δ, hδ, h1⟩ := hD.linked (ε/3) (by positivity)
    refine ⟨δ/3, by positivity, ?_⟩
    filter_upwards [h1, hW (δ/3) (by positivity), hW (ε/3) (by positivity), hC, hh, hi, he] with n h1 h2 h3 h4 h5 h6 h7 p hp q hq hd
    obtain ⟨p', hp', e1⟩ : h n p ∈ W n '' (K n).cell := h7 ▸ mem_image_of_mem _ hp
    obtain ⟨q', hq', e2⟩ : h n q ∈ W n '' (K n).cell := h7 ▸ mem_image_of_mem _ hq
    obtain ⟨S, s1, s2, s3, s4, s5⟩ := h1 p' hp' q' hq' (by
      rw [← e1, ← e2] at hd
      have a1 := h2 p'; have a2 := h2 q'
      rw [dist_comm] at a1
      linarith [dist_triangle4 (g n p') (W n p') (W n q') (g n q')])
    refine ⟨C n ∩ h n ⁻¹' (W n '' S), inter_subset_left, ?_, ⟨hp, p', s3, e1⟩, ⟨hq, q', s4, e2⟩, ?_⟩
    · have : CompactSpace (C n) := isCompact_iff_compactSpace.1 h4
      have hemb : IsClosedEmbedding ((C n).domRestrict (h n)) :=
        (continuousOn_iff_continuous_domRestrict.1 h5).isClosedEmbedding (injOn_iff_injective.1 h6)
      have e3 : C n ∩ h n ⁻¹' (W n '' S) = Subtype.val '' ((C n).domRestrict (h n) ⁻¹' (W n '' S)) := by
        ext a; constructor
        · rintro ⟨ha, hb⟩; exact ⟨⟨a, ha⟩, hb, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
      rw [e3]
      refine IsPreconnected.image ?_ _ continuous_subtype_val.continuousOn
      rw [← hemb.isInducing.isPreconnected_image, image_preimage_eq_of_subset]
      · exact s2.image _ (W n).continuous.continuousOn
      · rw [range_domRestrict, h7]; exact image_mono s1
    · rintro a ⟨-, a', ha', e3⟩ b ⟨-, b', hb', e4⟩
      rw [← e3, ← e4]
      have a1 := h3 a'; have a2 := h3 b'
      rw [dist_comm] at a2
      linarith [dist_triangle4 (W n a') (g n a') (g n b') (W n b'), s5 a' ha' b' hb']
end Limit

end CriticalFK.P2063
#print axioms CriticalFK.P2063.cell_disc
#print axioms CriticalFK.P2063.Disc.transport
