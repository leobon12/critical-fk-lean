import CriticalFK.P939Field
import CriticalFK.P939Loop

/-! P939, 10: the loops of the outsides converge. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P939
open S49 P616 P613
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- A loop which leaves a disk around `ℓ` is outside `ℓ`. -/
theorem far_side {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint) (i₀ i : Occurrence Γ) {R : ℝ} (hR : 0 < R)
    (h0 : (occurrenceLoop i₀).trace ⊆ S43.disk R) (hi : ¬ (occurrenceLoop i).trace ⊆ S43.disk R) :
    (occurrenceLoop i).trace ⊆ outer (occurrenceLoop i₀) := by
  rcases loop_side hs i₀ i with h | h | h
  · exact h
  · exact absurd (h ▸ h0) hi
  · exact absurd (h.trans (interior_sub_disk hR h0)) hi

theorem outer_far {ℓ : Loop} {R : ℝ} (h : S43.disk R ⊆ loopInterior ℓ) {z : ℂ} (hz : pt z ∈ outer ℓ) : R ≤ ‖z‖ := by
  by_contra hcon
  exact disjoint_left.1 (P170.disjoint_inner_outer ℓ) (h (mem_disk.2 (not_le.1 hcon))) hz

section
variable {L M : Loop} {c p : ℂ} {a a' : ℂ → ℂ} {r K : ℝ}

/-- The seen part of the two rings. -/
def seenIn (r T : ℝ) (a : ℂ → ℂ) : Set Sph := pt '' {u | u ∈ ring r ∧ ‖a u‖ < T}

theorem seen_image (h : Pair L M c p a a' r) (hK : ‖c‖ * Real.exp K < 1) :
    turn c '' (atInfinity a '' seenIn 0 (Real.exp K) a) = atInfinity a' '' seenIn r (‖c‖ * Real.exp K) a' := by
  have c0 := norm_pos_iff.2 h.c0
  rw [seenIn, seenIn, atInfinity_image_pt, atInfinity_image_pt, turn_image_pt]
  refine congrArg (image pt) ?_
  ext z
  constructor
  · rintro ⟨_, ⟨v, ⟨hv, hv'⟩, rfl⟩, rfl⟩
    have h1 : ‖c * a v‖ < ‖c‖ * Real.exp K := by rw [norm_mul]; exact mul_lt_mul_of_pos_left hv' c0
    obtain ⟨u, -, e, -, h2, -⟩ := h.lift (Or.inl hv) (h1.trans hK)
    exact ⟨u, ⟨h2 hv, by rw [e]; exact h1⟩, e⟩
  · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
    have h1 := h.in_ring hu
    refine ⟨_, ⟨_, ⟨h1.1, ?_⟩, rfl⟩, h1.2.symm⟩
    rw [h1.2, norm_mul] at hu'
    exact lt_of_mul_lt_mul_left hu' c0.le

/-- The seen loops of the two outsides correspond by the change of charts. -/
theorem rims_match {y : Ball} {x : Core} (h : Pair L M c p a a' r) (S : Seen K c x y) {Δ Δ' : LoopCollection}
    (hl : LoopsThrough a (ring 0) (pt '' outside deletedPlane L) y.2 Δ)
    (hl' : LoopsThrough a' (ring r) (pt '' outside pWin M) x.2 Δ') :
    LoopMatching Δ' Δ (seenIn r (‖c‖ * Real.exp K) a') (seenIn 0 (Real.exp K) a) (atInfinity (change a a' c)) := by
  have ia : InjOn (atInfinity a) (pt '' ring 0) := P612.atInfinity_injOn (h.ha.inj.mono subset_union_left)
  have hs1 : seenIn 0 (Real.exp K) a ⊆ pt '' ring 0 := image_mono fun u hu => hu.1
  have h1 := matching_restrict_chart hl ia (by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨a u, h.ha.image ▸ mem_image_of_mem a hu, rfl⟩) hs1
  have h2 := matching_restrict_chart hl' (P612.atInfinity_injOn (h.hb.inj.mono subset_union_left)) (by
    rintro _ ⟨u, hu, rfl⟩; exact ⟨a' u, h.hb.image ▸ mem_image_of_mem a' hu, rfl⟩)
    (show seenIn r (‖c‖ * Real.exp K) a' ⊆ pt '' ring r from image_mono fun u hu => hu.1)
  have h3 := loops_same S (V := atInfinity a '' seenIn 0 (Real.exp K) a) (by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact mem_disk.2 hu.2)
  rw [seen_image h S.scale.2] at h3
  have h4 := matching_inverse h3 (G := turn c⁻¹) (by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact congrArg pt (inv_mul_cancel_left₀ h.c0 (a u)))
  have h5 := matching_inverse h1 (G := Function.invFunOn (atInfinity a) (pt '' ring 0)) fun z hz => ia.leftInvOn_invFunOn (hs1 hz)
  refine matching_congr (matching_comp h2 (matching_comp h4 h5)) ?_
  rintro _ ⟨u, hu, rfl⟩
  have h6 := h.in_ring hu.1
  have e : turn c⁻¹ (atInfinity a' (pt u)) = atInfinity a (pt (change a a' c u)) := by
    show pt (c⁻¹ * a' u) = pt (a (change a a' c u))
    rw [h6.2, inv_mul_cancel_left₀ h.c0]
  show Function.invFunOn (atInfinity a) (pt '' ring 0) (turn c⁻¹ (atInfinity a' (pt u))) = pt (change a a' c u)
  rw [e]
  exact ia.leftInvOn_invFunOn (mem_image_of_mem pt h6.1)

/-- One disk: a matching with small tolerance. -/
theorem rims_close {y : Ball} {x : Core} (h : Pair L M c p a a' r) (S : Seen K c x y) {Δ Δ' : LoopCollection}
    (hl : LoopsThrough a (ring 0) (pt '' outside deletedPlane L) y.2 Δ)
    (hl' : LoopsThrough a' (ring r) (pt '' outside pWin M) x.2 Δ') (hs : y.2.IsSimpleDisjoint) (hs' : x.2.IsSimpleDisjoint)
    {δ R : ℝ} (hδ : 0 < δ) (hR : ∀ v ∈ P615.cring δ, ‖a v‖ ≤ R) (i₀ : Occurrence y.2) (hi : S43.disk (R + 1) ⊆ loopInterior (occurrenceLoop i₀))
    (hi' : (occurrenceLoop i₀).trace ⊆ S43.disk (Real.exp K)) (hd : ∀ u ∈ rim r, ‖change a a' c u - u‖ < δ) :
    ST3.EpsilonMatching (16 * δ) Δ' Δ := by
  have hsmall : ∀ v ∈ ring 0, pt (a v) ∈ outer (occurrenceLoop i₀) → ‖v‖ < δ := fun v hv ho => by
    by_contra hcon
    linarith [outer_far hi ho, hR v ⟨not_lt.1 hcon, hv.2.le⟩]
  obtain ⟨e, he⟩ := rims_match h S hl hl'
  refine ⟨⟨{i | (occurrenceLoop i).trace ⊆ seenIn r (‖c‖ * Real.exp K) a'}, {i | (occurrenceLoop i).trace ⊆ seenIn 0 (Real.exp K) a}, e⟩,
    fun i => ?_, fun i hi1 => ?_, fun i hi1 => ?_⟩
  · obtain ⟨f, hf⟩ := hl
    obtain ⟨f', hf'⟩ := hl'
    have := dLoop_near (P := change a a' c) (D := rim r) (hf' i.1).1 (hf (e i).1).1
      ((hf' i.1).2.1.trans (image_mono subset_union_left)) h.edge.cont h.edge.inj (he i) (fun u hu => (hd u hu).le) hδ.le
    exact this.trans (by linarith)
  · -- a loop of the disk which is not seen
    obtain ⟨f', hf'⟩ := hl'
    obtain ⟨-, h2, h3⟩ := hf' i
    obtain ⟨b, hb⟩ := S.loops
    have hb0 := hb ⟨i₀, hi'⟩
    have hfar := far_side hs' (b ⟨i₀, hi'⟩).1 (f' i).1 (mul_pos (norm_pos_iff.2 h.c0) (Real.exp_pos K)) (b ⟨i₀, hi'⟩).2 (fun hcon => hi1 fun z hz => by
      obtain ⟨u, hu, rfl⟩ := h2 hz
      exact ⟨u, ⟨hu, mem_disk.1 (hcon (h3 ▸ mem_image_of_mem (atInfinity a') hz))⟩, rfl⟩)
    rw [outer_turn h.c0 hb0] at hfar
    refine (diameter_small (δ := 2 * δ) (by linarith) fun z hz => ?_).trans (by linarith)
    obtain ⟨u, hu, rfl⟩ := h2 hz
    refine ⟨u, rfl, ?_⟩
    have h4 := h.in_ring hu
    have h5 : pt (a' u) ∈ turn c '' outer (occurrenceLoop i₀) := hfar (h3 ▸ mem_image_of_mem (atInfinity a') hz)
    rw [h4.2, ← turn_pt, (turn_inj h.c0).mem_set_image] at h5
    have h6 := hsmall _ h4.1 h5
    have h7 := hd u (Or.inl hu)
    have h8 := norm_sub_norm_le u (change a a' c u)
    rw [norm_sub_rev] at h8
    linarith
  · -- a loop of the sphere which is not seen
    obtain ⟨f, hf⟩ := hl
    obtain ⟨-, h2, h3⟩ := hf i
    have hfar := far_side hs i₀ (f i).1 (Real.exp_pos K) hi' (fun hcon => hi1 fun z hz => by
      obtain ⟨u, hu, rfl⟩ := h2 hz
      exact ⟨u, ⟨hu, mem_disk.1 (hcon (h3 ▸ mem_image_of_mem (atInfinity a) hz))⟩, rfl⟩)
    refine (diameter_small (δ := δ) hδ.le fun z hz => ?_).trans (by linarith)
    obtain ⟨u, hu, rfl⟩ := h2 hz
    exact ⟨u, rfl, (hsmall u hu (hfar (h3 ▸ mem_image_of_mem (atInfinity a) hz))).le⟩
end

theorem loops_tend {y : Ball} {L : Loop} {p : ℂ} {a : ℂ → ℂ} {K : ℕ → ℝ} {c : ℕ → ℂ} {x : ℕ → Core} {M : ℕ → Loop} {a' : ℕ → ℂ → ℂ}
    {r : ℕ → ℝ} {Δ : LoopCollection} {Δ' : ℕ → LoopCollection} (S : ∀ j, Seen (K j) (c j) (x j) y) (hK : Tendsto K atTop atTop)
    (hP : ∀ j, Pair L (M j) (c j) p a (a' j) (r j)) (hU : Unbounded y.2) (hs : y.2.IsSimpleDisjoint) (hs' : ∀ j, (x j).2.IsSimpleDisjoint)
    (hl : LoopsThrough a (ring 0) (pt '' outside deletedPlane L) y.2 Δ)
    (hl' : ∀ j, LoopsThrough (a' j) (ring (r j)) (pt '' outside pWin (M j)) (x j).2 (Δ' j)) : Tendsto Δ' atTop (𝓝 Δ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 32 := by linarith
  obtain ⟨R, -, hR⟩ := chart_bound (hP 0).ha hδ
  obtain ⟨i₀, hi, hp⟩ := hU (R + 1)
  obtain ⟨R', -, hR'⟩ := loop_bounded hp
  filter_upwards [change_tends S hK hP hδ, exp_large hK R'] with j h1 h2
  have := P12.epsilon_dist_le _ (by linarith) _ _
    (rims_close (hP j) (S j) hl (hl' j) hs (hs' j) hδ hR i₀ hi (hR'.trans (disk_mono h2.le)) h1)
  exact lt_of_le_of_lt this (by linarith)

end CriticalFK.P939
