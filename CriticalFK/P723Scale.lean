import CriticalFK.P626InverseGeometry
import CriticalFK.P38Dilation
import CriticalFK.P603Disk

/-! P723 (4): multiplication by a constant: sides and charts of a loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P723
open S49 ST3 P626

/-- Multiplication by `c` on the sphere. -/
def mulS (c : ℂ) (hc : c ≠ 0) : Sphere ≃ₜ Sphere := P38.affineSphere c 0 hc

variable {c : ℂ} {hc : c ≠ 0} {L : Loop}

theorem mulS_pt (z : ℂ) : mulS c hc (pt z) = pt (c * z) := by
  change P38.affineSphere c 0 hc (OnePoint.some z) = _
  rw [P38.affineSphere_some, add_zero]; rfl

theorem mulS_pole : mulS c hc pole = pole := rfl

theorem flat_mul (A : Set Sph) : flat (mulS c hc '' A) = (fun z => c * z) '' flat A := by
  ext z
  constructor
  · rintro ⟨x, hx, he⟩
    induction x using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty z he.symm).elim
    | coe w => exact ⟨w, hx, OnePoint.coe_injective ((mulS_pt (hc := hc) w).symm.trans he)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨pt w, hw, mulS_pt w⟩

theorem mul_trace : (L.map (mulS c hc)).trace = mulS c hc '' L.trace := P38.loop_map_trace _ _

theorem mul_pole (hp : pole ∉ L.trace) : pole ∉ (L.map (mulS c hc)).trace := by
  rw [mul_trace]
  rintro ⟨x, hx, he⟩
  exact hp ((mulS c hc).injective (he.trans mulS_pole.symm) ▸ hx)

theorem mul_sides (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    outer (L.map (mulS c hc)) = mulS c hc '' outer L ∧
      loopInterior (L.map (mulS c hc)) = mulS c hc '' loopInterior L := by
  have H := (P612.twoSides_loop hs hp).image (mulS c hc)
  have hz : pole ∈ mulS c hc '' outer L := ⟨pole, mem_connectedComponentIn hp, mulS_pole⟩
  have he : outer (L.map (mulS c hc)) = mulS c hc '' outer L := by
    rw [outer, mul_trace]
    exact H.symm.compA hz
  refine ⟨he, ?_⟩
  ext z
  change z ∉ (L.map (mulS c hc)).trace ∪ outer (L.map (mulS c hc)) ↔ z ∈ mulS c hc '' loopInterior L
  rw [mul_trace, he, mem_union, not_or]
  constructor
  · rintro ⟨ht, hi⟩
    exact (show z ∈ mulS c hc '' loopInterior L ∪ mulS c hc '' outer L from
      H.union ▸ ht).resolve_right hi
  · intro ho
    exact ⟨fun ht => (show z ∈ (mulS c hc '' L.trace)ᶜ from H.union ▸ Or.inl ho) ht,
      fun hi => H.disj.le_bot ⟨ho, hi⟩⟩

theorem mul_around (hs : L.IsSimple) (hp : pole ∉ L.trace) (h0 : S08.surroundsZero L) :
    S08.surroundsZero (L.map (mulS c hc)) := by
  change pt 0 ∈ loopInterior (L.map (mulS c hc))
  rw [(mul_sides hs hp).2]
  exact ⟨pt 0, h0, by rw [mulS_pt, mul_zero]⟩

theorem mul_simple (hs : L.IsSimple) : (L.map (mulS c hc)).IsSimple := P38.loop_map_simple _ hs

theorem mul_inside (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    inside (L.map (mulS c hc)) = (fun z => c * z) '' inside L := by
  rw [inside, (mul_sides hs hp).2, flat_mul, inside, image_sdiff (mul_right_injective₀ hc)]
  simp

theorem mul_outside_plane (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    outside deletedPlane (L.map (mulS c hc)) = (fun z => c * z) '' outside deletedPlane L := by
  rw [outside, (mul_sides hs hp).1, flat_mul, outside, image_inter (mul_right_injective₀ hc)]
  congr 1
  rw [points_deleted]
  ext z
  constructor
  · exact fun hz => ⟨c⁻¹ * z, mul_ne_zero (inv_ne_zero hc) hz, mul_inv_cancel_left₀ hc z⟩
  · rintro ⟨w, hw, rfl⟩
    exact mul_ne_zero hc hw

theorem mul_points (h1 : ‖c‖ = 1) (hc : c ≠ 0) : (fun z => c * z) '' points pWin = points pWin := by
  ext z
  simp only [P603.mem_p]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [norm_mul, h1, one_mul] using P603.mem_p.1 hw
  · intro hz
    refine ⟨c⁻¹ * z, P603.mem_p.2 ?_, mul_inv_cancel_left₀ hc z⟩
    simpa only [norm_mul, norm_inv, h1, inv_one, one_mul] using hz

theorem mul_outside_disk (h1 : ‖c‖ = 1) (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    outside pWin (L.map (mulS c hc)) = (fun z => c * z) '' outside pWin L := by
  rw [outside, (mul_sides hs hp).1, flat_mul, outside, image_inter (mul_right_injective₀ hc),
    mul_points h1 hc]

theorem mul_sub_iff {A : Set ℂ} :
    (L.map (mulS c hc)).trace ⊆ pt '' ((fun z => c * z) '' A) ↔ L.trace ⊆ pt '' A := by
  rw [mul_trace, image_subset_iff]
  have he : mulS c hc ⁻¹' (pt '' ((fun z => c * z) '' A)) = pt '' A := by
    ext x
    induction x using OnePoint.rec with
    | infty =>
      constructor
      · rintro ⟨z, -, hz⟩; exact (OnePoint.coe_ne_infty z hz).elim
      · rintro ⟨z, -, hz⟩; exact (OnePoint.coe_ne_infty z hz).elim
    | coe w =>
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, he⟩
        refine ⟨z, hz, congrArg pt (mul_right_injective₀ hc ?_)⟩
        exact OnePoint.coe_injective (he.trans (mulS_pt (hc := hc) w))
      · rintro ⟨z, hz, he⟩
        obtain rfl : z = w := OnePoint.coe_injective he
        exact ⟨c * z, ⟨z, hz, rfl⟩, (mulS_pt (hc := hc) z).symm⟩
  rw [he]

theorem ringChart_mul {r : ℝ} {U K : Set ℂ} {p : ℂ} {a : ℂ → ℂ} (ha : RingChart r U K p a)
    (hc : c ≠ 0) :
    RingChart r ((fun z => c * z) '' U) ((fun z => c * z) '' K) (c * p) (fun z => c * a z) where
  radius := ha.radius
  hol := ha.hol.const_mul c
  cont := continuousOn_const.mul ha.cont
  inj := fun _ hz _ hw he => ha.inj hz hw (mul_right_injective₀ hc he)
  image := by rw [← ha.image, image_image]
  edge := by rw [← ha.edge, image_image]
  root := by rw [ha.root]

theorem conf_mul (hc : c ≠ 0) {U V : Window} (hm : MapsTo (fun z => c * z) (points V) (points U)) :
    Conf (fun z => c * z) V U :=
  ⟨(differentiable_id.const_mul c).differentiableOn, (mul_right_injective₀ hc).injOn, hm⟩

theorem pole_of_sub {A : Set ℂ} (hsub : L.trace ⊆ pt '' A) : pole ∉ L.trace := fun h => by
  obtain ⟨z, -, hz⟩ := hsub h
  exact OnePoint.coe_ne_infty z hz

end CriticalFK.P723
