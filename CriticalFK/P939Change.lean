import CriticalFK.P939Plane
import CriticalFK.P939Limit
import CriticalFK.P613Exterior

/-! P939, 7: the change of the outer charts, `a⁻¹ ∘ c⁻¹ ∘ a'`, is an injective map of the ring into the punctured disk which keeps the circle and 1;
the ring of the disk grows. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
namespace CriticalFK.P939
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- The half open ring. -/
abbrev rim (r : ℝ) : Set ℂ := ring r ∪ S04.boundaryCircle

theorem points_deleted : points deletedPlane = {0}ᶜ := isOpen_compl_singleton.interior_eq

theorem mem_outside_sphere {L : Loop} {w : ℂ} : w ∈ outside deletedPlane L ↔ w ≠ 0 ∧ pt w ∈ outer L := by
  rw [outside, points_deleted]; rfl

/-- The outer charts `a` of `L` on the sphere and `a'` of `c L` in the disk. -/
structure Pair (L M : Loop) (c p : ℂ) (a a' : ℂ → ℂ) (r : ℝ) : Prop where
  c0 : c ≠ 0
  trace : M.trace = turn c '' L.trace
  sub : flat M.trace ⊆ ring 0
  ha : RingChart 0 (outside deletedPlane L) (flat L.trace) p a
  hai : ContinuousOn (Function.invFunOn a (rim 0)) (a '' rim 0)
  hb : RingChart r (outside pWin M) (flat M.trace) (c * p) a'
  hbi : ContinuousOn (Function.invFunOn a' (rim r)) (a' '' rim r)

def change (a a' : ℂ → ℂ) (c u : ℂ) : ℂ := Function.invFunOn a (rim 0) (c⁻¹ * a' u)

namespace Pair
variable {L M : Loop} {c p : ℂ} {a a' : ℂ → ℂ} {r : ℝ}

theorem mem_trace (h : Pair L M c p a a' r) {w : ℂ} : c * w ∈ flat M.trace ↔ w ∈ flat L.trace := by
  show pt (c * w) ∈ M.trace ↔ pt w ∈ L.trace
  rw [h.trace, ← turn_pt, (turn_inj h.c0).mem_set_image]

theorem mem_outside (h : Pair L M c p a a' r) {w : ℂ} : c * w ∈ outside pWin M ↔ w ∈ outside deletedPlane L ∧ ‖c * w‖ < 1 := by
  rw [mem_outside_sphere, outside, P615.points_ringWin]
  have : c * w ∈ flat (outer M) ↔ pt w ∈ outer L := by
    show pt (c * w) ∈ outer M ↔ _
    rw [outer_turn h.c0 h.trace, ← turn_pt, (turn_inj h.c0).mem_set_image]
  rw [mem_inter_iff, this]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨right_ne_zero_of_mul (norm_pos_iff.1 h1), h3⟩, h2⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩; exact ⟨⟨norm_pos_iff.2 (mul_ne_zero h.c0 h1), h2⟩, h3⟩

theorem in_ring (h : Pair L M c p a a' r) {u : ℂ} (hu : u ∈ ring r) :
    change a a' c u ∈ ring 0 ∧ a' u = c * a (change a a' c u) := by
  have h1 : a' u ∈ outside pWin M := h.hb.image ▸ mem_image_of_mem a' hu
  have e : a' u = c * (c⁻¹ * a' u) := (mul_inv_cancel_left₀ h.c0 _).symm
  rw [e, h.mem_outside, ← h.ha.image] at h1
  obtain ⟨⟨v, hv, hav⟩, -⟩ := h1
  have : change a a' c u = v := by rw [change, ← hav]; exact h.ha.inj.leftInvOn_invFunOn (Or.inl hv)
  rw [this, hav]; exact ⟨hv, e⟩

theorem in_circle (h : Pair L M c p a a' r) {u : ℂ} (hu : u ∈ S04.boundaryCircle) :
    change a a' c u ∈ S04.boundaryCircle ∧ a' u = c * a (change a a' c u) := by
  have h1 : a' u ∈ flat M.trace := h.hb.edge ▸ mem_image_of_mem a' hu
  have e : a' u = c * (c⁻¹ * a' u) := (mul_inv_cancel_left₀ h.c0 _).symm
  rw [e, h.mem_trace, ← h.ha.edge] at h1
  obtain ⟨v, hv, hav⟩ := h1
  have : change a a' c u = v := by rw [change, ← hav]; exact h.ha.inj.leftInvOn_invFunOn (Or.inr hv)
  rw [this, hav]; exact ⟨hv, e⟩

theorem mem_rim (h : Pair L M c p a a' r) {u : ℂ} (hu : u ∈ rim r) : change a a' c u ∈ rim 0 :=
  hu.imp (fun hu => (h.in_ring hu).1) fun hu => (h.in_circle hu).1

theorem eq (h : Pair L M c p a a' r) {u : ℂ} (hu : u ∈ rim r) : a' u = c * a (change a a' c u) :=
  hu.elim (fun hu => (h.in_ring hu).2) fun hu => (h.in_circle hu).2

/-- What is seen in the disk is covered. -/
theorem lift (h : Pair L M c p a a' r) {v : ℂ} (hv : v ∈ rim 0) (hs : ‖c * a v‖ < 1) :
    ∃ u ∈ rim r, a' u = c * a v ∧ change a a' c u = v ∧ (v ∈ ring 0 → u ∈ ring r) ∧ (v ∈ S04.boundaryCircle → u ∈ S04.boundaryCircle) := by
  have fin : ∀ u, a' u = c * a v → change a a' c u = v := fun u hu => by
    rw [change, hu, inv_mul_cancel_left₀ h.c0]; exact h.ha.inj.leftInvOn_invFunOn hv
  have disj : ∀ w : ℂ, w ∈ ring 0 → w ∈ S04.boundaryCircle → False := fun w h1 h2 => h1.2.ne h2
  rcases hv with hv | hv
  · have h1 : c * a v ∈ outside pWin M := h.mem_outside.2 ⟨h.ha.image ▸ mem_image_of_mem a hv, hs⟩
    rw [← h.hb.image] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, Or.inl hu, e, fin u e, fun _ => hu, fun h => (disj v hv h).elim⟩
  · have h1 : c * a v ∈ flat M.trace := h.mem_trace.2 (h.ha.edge ▸ mem_image_of_mem a hv)
    rw [← h.hb.edge] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, Or.inr hu, e, fin u e, fun h => (disj v h hv).elim, fun _ => hu⟩

theorem edge (h : Pair L M c p a a' r) : Edge r (change a a' c) where
  rad := h.hb.radius
  hol := by
    have h1 : DifferentiableOn ℂ (Function.invFunOn a (rim 0)) (a '' ring 0) :=
      P613.inverse_hol (P615.isOpen_ring 0) subset_union_left h.ha.hol h.ha.inj
    refine h1.comp (h.hb.hol.const_mul c⁻¹) fun u hu => ?_
    have := h.in_ring hu
    exact ⟨_, this.1, by rw [this.2, inv_mul_cancel_left₀ h.c0]⟩
  cont := by
    refine h.hai.comp (h.hb.cont.const_mul c⁻¹) fun u hu => ?_
    exact ⟨_, h.mem_rim hu, by show _ = c⁻¹ * a' u; rw [h.eq hu, inv_mul_cancel_left₀ h.c0]⟩
  inj := fun u hu v hv e => h.hb.inj hu hv (by rw [h.eq hu, h.eq hv, e])
  maps := fun u hu => (h.in_ring hu).1
  edge := by
    refine Subset.antisymm (image_subset_iff.2 fun u hu => (h.in_circle hu).1) fun v hv => ?_
    have h1 : c * a v ∈ flat M.trace := h.mem_trace.2 (h.ha.edge ▸ mem_image_of_mem a hv)
    obtain ⟨u, -, -, e, -, h2⟩ := h.lift (Or.inr hv) (h.sub h1).2
    exact ⟨u, h2 hv, e⟩
  root := by
    have h1 : (1 : ℂ) ∈ S04.boundaryCircle := by show ‖(1 : ℂ)‖ = 1; simp
    refine h.ha.inj (h.mem_rim (Or.inr h1)) (Or.inr h1) (mul_left_cancel₀ h.c0 ?_)
    rw [← h.eq (Or.inr h1), h.hb.root, h.ha.root]

/-- The ring of the disk contains the part which is seen. -/
theorem rad_le (h : Pair L M c p a a' r) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hs : ∀ v ∈ P615.cring ρ, ‖c * a v‖ < 1) : r ≤ ρ := by
  rcases h.hb.radius.1.eq_or_lt with e | r0
  · rw [← e]; exact h0.le
  have hsub : rim ρ ⊆ rim 0 := union_subset_union_left _ fun z hz => ⟨h0.trans hz.1, hz.2⟩
  have hcr : rim ρ ⊆ P615.cring ρ := P615.edge_sub h1
  set k : ℂ → ℂ := fun v => Function.invFunOn a' (rim r) (c * a v) with hk
  have key : ∀ v ∈ rim ρ, k v ∈ rim r ∧ a' (k v) = c * a v ∧ (v ∈ ring 0 → k v ∈ ring r) ∧ (v ∈ S04.boundaryCircle → k v ∈ S04.boundaryCircle) :=
    fun v hv => by
    obtain ⟨u, hu, e, -, h2, h3⟩ := h.lift (hsub hv) (hs v (hcr hv))
    have : k v = u := by rw [hk]; show Function.invFunOn a' (rim r) (c * a v) = u; rw [← e]; exact h.hb.inj.leftInvOn_invFunOn hu
    rw [this]; exact ⟨hu, e, h2, h3⟩
  have hin : ring ρ ⊆ ring 0 := fun z hz => ⟨h0.trans hz.1, hz.2⟩
  have km : MapsTo k (ring ρ) (ring r) := fun v hv => (key v (Or.inl hv)).2.2.1 (hin hv)
  have kd : DifferentiableOn ℂ k (ring ρ) :=
    (P613.inverse_hol (P615.isOpen_ring r) subset_union_left h.hb.hol h.hb.inj).comp ((h.ha.hol.mono hin).const_mul c)
      fun v hv => ⟨k v, km hv, (key v (Or.inl hv)).2.1⟩
  have kc : ContinuousOn k (rim ρ) := h.hbi.comp ((h.ha.cont.mono hsub).const_mul c) fun v hv => ⟨k v, (key v hv).1, (key v hv).2.1⟩
  exact (P615.grow_pos h0 h1 r0 kd km (P615.out_of_edge h1 kc (fun z hz => (key z (Or.inr hz)).2.2.2 hz) km)).1

end Pair

/-- The charts of the two holes. -/
theorem pair_of {y : Ball} {x : Core} {L M : Loop} {c p : ℂ} {O O' : Rim} {I I' : Core} (H : LoopHole deletedPlane pole y.1 y.2 L p O I)
    (H' : LoopHole pWin (pt 1) x.1 x.2 M (c * p) O' I') (hc : c ≠ 0) (hM : M.trace = turn c '' L.trace) {a a' : ℂ → ℂ}
    (ha : RingChart ‖O.1‖ (outside deletedPlane L) (flat L.trace) p a) (hb : RingChart ‖O'.1‖ (outside pWin M) (flat M.trace) (c * p) a') :
    O.1 = 0 ∧ Pair L M c p a a' ‖O'.1‖ := by
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  have h0 := P613.inverse_edge_sphere H.simple hp H.around ha
  rw [h0.1] at ha
  refine ⟨norm_eq_zero.1 h0.1, hc, hM, fun z hz => ?_, ha, ?_, hb, P613.inverse_edge_outer (Or.inl rfl) H'.simple H'.sub H'.around hb⟩
  · obtain ⟨w, hw, he⟩ := H'.sub hz
    rw [P615.points_ringWin] at hw
    exact OnePoint.coe_injective he ▸ hw
  · have := h0.2
    rwa [h0.1] at this

end CriticalFK.P939
