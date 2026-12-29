import CriticalFK.P223Loops

/-! P1320: topology for the capacity lemma. The complement of disjoint open sets with connected frontiers
is connected in the sphere; boundary bumping in the sphere; a connected set meets the circles which separate it. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint
namespace CriticalFK.P1320

theorem meets_frontier {X : Type} [TopologicalSpace X] {C D : Set X} (hC : IsPreconnected C)
    (hD : IsOpen D) (h1 : (C ∩ D).Nonempty) (h2 : (C ∩ Dᶜ).Nonempty) : (C ∩ frontier D).Nonempty := by
  by_contra hne
  have h : ∀ x ∈ C, x ∉ frontier D := fun x hx hx' => hne ⟨x, hx, hx'⟩
  rw [hD.frontier_eq] at h
  have h3 : ∀ x ∈ C, x ∉ D → x ∉ closure D := fun x hx h4 h5 => h x hx ⟨h5, h4⟩
  obtain ⟨x, -, hx, hx'⟩ := hC D (closure D)ᶜ hD isClosed_closure.isOpen_compl
    (fun x hx => or_iff_not_imp_left.2 (h3 x hx)) h1 (h2.mono fun x hx => ⟨hx.1, h3 x hx.1 hx.2⟩)
  exact hx' (subset_closure hx)

/-- The part `Q` together with the cells whose frontier is in `Q`. -/
def fill (𝒟 : Set (Set Sph)) (Q : Set Sph) : Set Sph := Q ∪ ⋃₀ {D | D ∈ 𝒟 ∧ frontier D ⊆ Q}

theorem fill_open {𝒟 : Set (Set Sph)} (hO : ∀ D ∈ 𝒟, IsOpen D)
    {Q Q' : Set Sph} (hQ' : IsClosed Q') (hd : Disjoint Q Q')
    (hu : Q ∪ Q' = (⋃₀ 𝒟)ᶜ) (hf : ∀ D ∈ 𝒟, frontier D ⊆ Q ∨ frontier D ⊆ Q') :
    IsOpen (fill 𝒟 Q) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  rcases hz with hz | ⟨D, ⟨hD, hDQ⟩, hz⟩
  · obtain ⟨n, hn, hs⟩ := P223.cb_exists hQ'.isOpen_compl (disjoint_left.1 hd hz : z ∈ Q'ᶜ)
    refine mem_of_superset ((P223.cb_open n).mem_nhds hn) fun w hw => ?_
    by_cases hw' : w ∈ ⋃₀ 𝒟
    · obtain ⟨D, hD, hwD⟩ := hw'
      refine Or.inr ⟨D, ⟨hD, (hf D hD).resolve_right fun h => ?_⟩, hwD⟩
      have hzD : z ∉ D := fun h' => (hu ▸ Or.inl hz : z ∈ (⋃₀ 𝒟)ᶜ) ⟨D, hD, h'⟩
      obtain ⟨x, hx, hx'⟩ := meets_frontier (P223.cb_conn n) (hO D hD) ⟨w, hw, hwD⟩ ⟨z, hn, hzD⟩
      exact hs hx (h hx')
    · exact Or.inl ((hu ▸ hw' : w ∈ Q ∪ Q').resolve_right (hs hw))
  · exact mem_of_superset ((hO D hD).mem_nhds hz) fun w hw => Or.inr ⟨D, ⟨hD, hDQ⟩, hw⟩

/-- **The gasket is connected.** -/
theorem compl_conn {𝒟 : Set (Set Sph)} (hO : ∀ D ∈ 𝒟, IsOpen D)
    (hc : ∀ D ∈ 𝒟, IsConnected (frontier D)) (hp : ∀ D ∈ 𝒟, ∀ E ∈ 𝒟, D = E ∨ Disjoint D E) :
    IsPreconnected (⋃₀ 𝒟)ᶜ := by
  have hcl : IsClosed (⋃₀ 𝒟)ᶜ := (isOpen_sUnion hO).isClosed_compl
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub h1 h2
  by_contra hne
  set Q := (⋃₀ 𝒟)ᶜ ∩ t
  set Q' := (⋃₀ 𝒟)ᶜ ∩ t'
  have hQ : IsClosed Q := hcl.inter ht
  have hQ' : IsClosed Q' := hcl.inter ht'
  have hd : Disjoint Q Q' := disjoint_left.2 fun x hx hx' => hne ⟨x, hx.1, hx.2, hx'.2⟩
  have hu : Q ∪ Q' = (⋃₀ 𝒟)ᶜ := by
    rw [← inter_union_distrib_left]; exact inter_eq_left.2 hsub
  have hfr : ∀ D ∈ 𝒟, frontier D ⊆ (⋃₀ 𝒟)ᶜ := by
    rintro D hD x hx ⟨E, hE, hxE⟩
    rw [(hO D hD).frontier_eq] at hx
    rcases hp D hD E hE with rfl | h
    · exact hx.2 hxE
    · exact (h.closure_left (hO E hE)).le_bot ⟨hx.1, hxE⟩
  have hf : ∀ D ∈ 𝒟, frontier D ⊆ Q ∨ frontier D ⊆ Q' := fun D hD =>
    (isPreconnected_iff_subset_of_disjoint_closed.1 (hc D hD).isPreconnected) Q Q' hQ hQ'
      (hu ▸ hfr D hD) (by rw [hd.inter_eq, inter_empty])
  have o1 := fill_open hO hQ' hd hu hf
  have o2 := fill_open hO hQ hd.symm (union_comm Q Q' ▸ hu) fun D hD => (hf D hD).symm
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ (fill 𝒟 Q) (fill 𝒟 Q') o1 o2 (fun x _ => by
    by_cases h : x ∈ ⋃₀ 𝒟
    · obtain ⟨D, hD, hxD⟩ := h
      exact (hf D hD).imp (fun h => Or.inr ⟨D, ⟨hD, h⟩, hxD⟩) fun h => Or.inr ⟨D, ⟨hD, h⟩, hxD⟩
    · exact (hu ▸ h : x ∈ Q ∪ Q').imp Or.inl Or.inl)
    (h1.mono fun x hx => ⟨trivial, Or.inl hx⟩) (h2.mono fun x hx => ⟨trivial, Or.inl hx⟩)
  rcases hx with hx | ⟨D, ⟨hD, hDQ⟩, hx⟩ <;> rcases hx' with hx' | ⟨E, ⟨hE, hEQ⟩, hx'⟩
  · exact hd.le_bot ⟨hx, hx'⟩
  · exact hx.1 ⟨E, hE, hx'⟩
  · exact hx'.1 ⟨D, hD, hx⟩
  · rcases hp D hD E hE with rfl | h
    · obtain ⟨y, hy⟩ := (hc D hD).nonempty
      exact hd.le_bot ⟨hDQ hy, hEQ hy⟩
    · exact h.le_bot ⟨hx, hx'⟩

/-- **Boundary bumping** in a Hausdorff space (the proof of `LQGMetric.GM.j1b_bumping`). -/
theorem bumping {X : Type} [TopologicalSpace X] [T2Space X] {Γ F : Set X} (hΓc : IsCompact Γ)
    (hΓ : IsPreconnected Γ) (hF : IsClosed F) {x : X} (hx : x ∈ Γ ∩ F) (hout : ¬ Γ ⊆ interior F) :
    (connectedComponentIn (Γ ∩ F) x ∩ frontier F).Nonempty := by
  set G := Γ ∩ F with hG
  have hGc : IsCompact G := hΓc.inter_right hF
  have hGcl : IsClosed G := hGc.isClosed
  have : CompactSpace G := isCompact_iff_compactSpace.1 hGc
  set x' : G := ⟨x, hx⟩
  rw [connectedComponentIn_eq_image hx]
  by_contra hne
  set S : Set G := {p | (p : X) ∈ frontier F} with hS
  have hSc : IsCompact S := (isClosed_frontier.preimage continuous_subtype_val).isCompact
  have hSC : S ∩ ⋂ s : {s : Set G // IsClopen s ∧ x' ∈ s}, s.1 = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen]
    refine eq_empty_iff_forall_notMem.2 fun p ⟨hpS, hpC⟩ => hne ⟨p, ⟨p, hpC, rfl⟩, hpS⟩
  obtain ⟨t, ht⟩ : ∃ t : Finset {s : Set G // IsClopen s ∧ x' ∈ s},
      ¬ (S ∩ ⋂ i ∈ t, i.1).Nonempty := by
    by_contra h
    push Not at h
    have := hSc.inter_iInter_nonempty (fun s : {s : Set G // IsClopen s ∧ x' ∈ s} => s.1)
      (fun s => s.2.1.1) h
    rw [hSC] at this
    exact this.ne_empty rfl
  set W : Set G := ⋂ i ∈ t, i.1 with hW
  have hWcl : IsClopen W := isClopen_biInter_finset fun s _ => s.2.1
  have hxW : x' ∈ W := mem_iInter₂.2 fun s _ => s.2.2
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hWcl.2
  set W' : Set X := (↑) '' W with hW'
  have hW'c : IsClosed W' := hGcl.isClosedEmbedding_subtypeVal.isClosedMap W hWcl.1
  have hW'int : W' ⊆ interior F := by
    rintro _ ⟨p, hp, rfl⟩
    have hpS : p ∉ S := fun h => ht ⟨p, h, hp⟩
    by_contra h
    exact hpS (show (p : X) ∈ frontier F from ⟨subset_closure p.2.2, h⟩)
  obtain ⟨q, hqΓ, hqb⟩ := not_subset.1 hout
  have hcov : Γ ⊆ (O ∩ interior F) ∪ W'ᶜ := by
    intro p hp
    by_cases hpW : p ∈ W'
    · obtain ⟨p', hp', rfl⟩ := hpW
      exact Or.inl ⟨(hOW ▸ hp' : p' ∈ (↑) ⁻¹' O), hW'int ⟨p', hp', rfl⟩⟩
    · exact Or.inr hpW
  have hxO : x ∈ O := (hOW ▸ hxW : x' ∈ (↑) ⁻¹' O)
  have hxint : x ∈ interior F := hW'int ⟨x', hxW, rfl⟩
  obtain ⟨p, hpΓ, ⟨hpO, hpb⟩, hpW⟩ := hΓ (O ∩ interior F) W'ᶜ (hO.inter isOpen_interior)
    hW'c.isOpen_compl hcov ⟨x, hx.1, hxO, hxint⟩ ⟨q, hqΓ, fun h => hqb (hW'int h)⟩
  have hpG : p ∈ G := ⟨hpΓ, interior_subset hpb⟩
  exact hpW ⟨⟨p, hpG⟩, hOW ▸ (show (⟨p, hpG⟩ : G) ∈ (↑) ⁻¹' O from hpO), rfl⟩

/-- A connected set with a point inside a circle and a point outside meets the circle. -/
theorem meets_circle {C : Set Sph} (hC : IsPreconnected C) {c p : ℂ} {r : ℝ} (hp : pt p ∈ C)
    (hpr : ‖p - c‖ < r) {q : Sph} (hq : q ∈ C) (hqr : q ∉ pt '' closedBall c r) :
    ∃ z : ℂ, pt z ∈ C ∧ ‖z - c‖ = r := by
  by_contra hne
  push Not at hne
  have o1 : IsOpen (pt '' ball c r) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  have o2 : IsOpen (pt '' closedBall c r)ᶜ :=
    ((isCompact_closedBall c r).image OnePoint.continuous_coe).isClosed.isOpen_compl
  obtain ⟨x, -, ⟨z, hz, rfl⟩, hx⟩ := hC _ _ o1 o2 (fun x hx => by
    by_cases h : x ∈ pt '' closedBall c r
    · obtain ⟨z, hz, rfl⟩ := h
      refine Or.inl ⟨z, ?_, rfl⟩
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [mem_ball, dist_eq_norm]
      exact lt_of_le_of_ne hz (hne z hx)
    · exact Or.inr h) ⟨pt p, hp, p, by rwa [mem_ball, dist_eq_norm], rfl⟩ ⟨q, hq, hqr⟩
  exact hx ⟨z, ball_subset_closedBall hz, rfl⟩

end CriticalFK.P1320
