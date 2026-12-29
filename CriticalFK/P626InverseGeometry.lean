import CriticalFK.P626Inversion
import CriticalFK.P626Charts
import CriticalFK.P612Hole
import CriticalFK.P613Exterior

/-! Inversion exchanges the actual inside and outside domains of a loop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P626
open S49 ST3 Lib.SphereTopology

def inverseLoop (L : Loop) : Loop := L.map invertHomeo

theorem inverseLoop_simple {L : Loop} (hs : L.IsSimple) :
    (inverseLoop L).IsSimple := P38.loop_map_simple _ hs

theorem inverseLoop_trace (L : Loop) :
    (inverseLoop L).trace = invertHomeo '' L.trace := P38.loop_map_trace _ _

theorem mem_invert_image (A : Set Sph) (x : Sph) :
    x ∈ invertHomeo '' A ↔ invertHomeo x ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [show ∀ x, invertHomeo (invertHomeo x) = x from invert_invert] using hy
  · intro hx
    exact ⟨invertHomeo x, hx, invert_invert x⟩

theorem zero_not_trace {L : Loop} (h0 : S08.surroundsZero L) : pt 0 ∉ L.trace :=
  fun h => h0 (Or.inl h)

theorem inverseLoop_pole {L : Loop} (h0 : S08.surroundsZero L) :
    pole ∉ (inverseLoop L).trace := by
  rw [inverseLoop_trace, mem_invert_image]
  exact zero_not_trace h0

theorem inverseLoop_flat {L : Loop} (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    flat (inverseLoop L).trace = (fun z : ℂ => z⁻¹) ⁻¹' flat L.trace := by
  ext z
  change pt z ∈ (inverseLoop L).trace ↔ pt z⁻¹ ∈ L.trace
  rw [inverseLoop_trace, mem_invert_image]
  by_cases hz : z = 0
  · subst z
    simpa only [show invertHomeo (pt 0) = pole from invert_pt_zero, inv_zero,
      hp, zero_not_trace h0]
  · rw [show invertHomeo (pt z) = pt z⁻¹ from invert_pt_of_ne hz]

theorem inverseLoop_sides {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    outer (inverseLoop L) = invertHomeo '' loopInterior L ∧
      loopInterior (inverseLoop L) = invertHomeo '' outer L := by
  have H := (P612.twoSides_loop hs hp).image invertHomeo
  have hz : pole ∈ invertHomeo '' loopInterior L := ⟨pt 0, h0, invert_pt_zero⟩
  have he : outer (inverseLoop L) = invertHomeo '' loopInterior L := by
    rw [outer, inverseLoop_trace]
    exact H.compA hz
  refine ⟨he, ?_⟩
  ext z
  change z ∉ (inverseLoop L).trace ∪ outer (inverseLoop L) ↔
    z ∈ invertHomeo '' outer L
  rw [inverseLoop_trace, he, mem_union, not_or]
  constructor
  · rintro ⟨ht, hi⟩
    exact (show z ∈ invertHomeo '' loopInterior L ∪ invertHomeo '' outer L from
      H.union ▸ ht).resolve_left hi
  · intro ho
    exact ⟨fun ht => H.symm.disjA.le_bot ⟨ho, ht⟩,
      fun hi => H.disj.le_bot ⟨hi, ho⟩⟩

theorem inverseLoop_around {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) : S08.surroundsZero (inverseLoop L) := by
  change pt 0 ∈ loopInterior (inverseLoop L)
  rw [(inverseLoop_sides hs hp h0).2]
  exact ⟨pole, mem_connectedComponentIn hp, invert_pole⟩

theorem points_deleted : points deletedPlane = ({0}ᶜ : Set ℂ) :=
  isOpen_compl_singleton.interior_eq

theorem inverseLoop_inside {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    inside (inverseLoop L) = (fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane L := by
  ext z
  simp only [inside, outside, points_deleted, mem_diff, mem_inter_iff,
    mem_preimage, mem_compl_iff, mem_singleton_iff, inv_eq_zero]
  change (pt z ∈ loopInterior (inverseLoop L) ∧ z ≠ 0) ↔
    z ≠ 0 ∧ pt z⁻¹ ∈ outer L
  rw [(inverseLoop_sides hs hp h0).2, mem_invert_image]
  by_cases hz : z = 0
  · simp [hz]
  · rw [show invertHomeo (pt z) = pt z⁻¹ from invert_pt_of_ne hz]
    exact and_comm

theorem inverseLoop_outside {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) :
    outside deletedPlane (inverseLoop L) = (fun z : ℂ => z⁻¹) ⁻¹' inside L := by
  ext z
  simp only [inside, outside, points_deleted, mem_diff, mem_inter_iff,
    mem_preimage, mem_compl_iff, mem_singleton_iff, inv_eq_zero]
  change (z ≠ 0 ∧ pt z ∈ outer (inverseLoop L)) ↔
    pt z⁻¹ ∈ loopInterior L ∧ z ≠ 0
  rw [(inverseLoop_sides hs hp h0).1, mem_invert_image]
  by_cases hz : z = 0
  · simp [hz]
  · rw [show invertHomeo (pt z) = pt z⁻¹ from invert_pt_of_ne hz]
    exact and_comm

theorem inverse_outer_chart {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {r : ℝ} {a : ℂ → ℂ}
    (ha : RingChart r (outside deletedPlane L) (flat L.trace) p a) :
    RingChart r (inside (inverseLoop L)) (flat (inverseLoop L).trace)
      p⁻¹ (fun z => (a z)⁻¹) := by
  rw [inverseLoop_inside hs hp h0, inverseLoop_flat hp h0]
  apply P613.ringChart_inv ha
  · intro h
    have hz := h.1
    rw [points_deleted] at hz
    exact hz rfl
  · exact zero_not_trace h0

theorem inverse_inner_chart {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace)
    (h0 : S08.surroundsZero L) {p : ℂ} {r : ℝ} {b : ℂ → ℂ}
    (hb : RingChart r (inside L) (flat L.trace) p b) :
    RingChart r (outside deletedPlane (inverseLoop L)) (flat (inverseLoop L).trace)
      p⁻¹ (fun z => (b z)⁻¹) := by
  rw [inverseLoop_outside hs hp h0, inverseLoop_flat hp h0]
  exact P613.ringChart_inv hb (fun h => h.2 rfl) (zero_not_trace h0)

end CriticalFK.P626

#print axioms CriticalFK.P626.inverseLoop_sides
#print axioms CriticalFK.P626.inverse_outer_chart
#print axioms CriticalFK.P626.inverse_inner_chart
