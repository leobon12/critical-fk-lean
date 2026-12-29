import CriticalFK.P1009Geometry

/-! Occurrence injections preserve depth; an exposed boundary increases it. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1009
open S49 ST3 P719 P889

def ancestors (Γ : LoopCollection) (L : Loop) : Set (Occurrence Γ) :=
  {i | S08.surroundsZero (occurrenceLoop i) ∧ L.trace ⊆ loopInterior (occurrenceLoop i)}

theorem ancestor_image_subset {y z : Core} {f : ℂ → ℂ}
    (hf : DiskMap f) (hy : DiskLoops y.2) (hz : DiskLoops z.2)
    {e : Occurrence z.2 ↪ Occurrence y.2} (he : Matches y.2 z.2 f e)
    (j : Occurrence z.2) :
    e '' ancestors z.2 (occurrenceLoop j) ⊆ ancestors y.2 (occurrenceLoop (e j)) := by
  rintro _ ⟨k, hk, rfl⟩
  have hi := full_interior_image hf (hy.1.1 _) (hy.2 _) (hz.1.1 _) (hz.2 _) (he k)
  refine ⟨(surrounds_iff hf (hz.1.1 _) (hz.2 _) hi).mpr hk.1, ?_⟩
  intro x hx
  rw [he j] at hx
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
  have huI : u ∈ flat (loopInterior (occurrenceLoop k)) := hk.2 hu
  change f u ∈ flat (loopInterior (occurrenceLoop (e k)))
  exact hi ▸ mem_image_of_mem f huI

theorem boundary_contains {f : ℂ → ℂ} {L M N : Loop}
    (hb : Boundary f L) (hM : M.trace ⊆ pt '' points pWin)
    (he : N.trace = pt '' (f '' flat M.trace)) : N.trace ⊆ loopInterior L := by
  intro x hx
  rw [he] at hx
  obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
  obtain ⟨v, hv, hev⟩ := hM hu
  have hur : u ∈ ring 0 := by
    rw [P615.points_ringWin] at hv
    exact OnePoint.coe_injective hev ▸ hv
  exact (show f u ∈ inside L from hb.image ▸ mem_image_of_mem f hur).1

theorem disk_depth_ne_top {Γ : LoopCollection} (hΓ : DiskLoops Γ)
    {L : Loop} (h0 : S08.surroundsZero L) (hp : pole ∉ L.trace) :
    depth Γ L ≠ ⊤ := by
  apply P613.depth_ne_top (K := closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _) hΓ.1.1 _ h0 hp
  intro i x hx
  obtain ⟨u, hu, rfl⟩ := hΓ.2 i hx
  exact ⟨u, ball_subset_closedBall hu, rfl⟩

theorem depth_comparison : DepthComparison := by
  intro y z f hf hy hz e he j hj
  let A := ancestors z.2 (occurrenceLoop j)
  let B := ancestors y.2 (occurrenceLoop (e j))
  have hsub : e '' A ⊆ B := ancestor_image_subset hf hy hz he j
  have hcard : (e '' A).encard = A.encard := e.injective.encard_image A
  change A.encard ≤ B.encard ∧
    ((∃ i, Eligible y i ∧ Boundary f (occurrenceLoop i)) → A.encard < B.encard)
  refine ⟨hcard ▸ encard_le_encard hsub, ?_⟩
  rintro ⟨i, hi, hb⟩
  have hjz := (interior_transport y z f hf hy hz e he j hj).1
  have hiB : i ∈ B := ⟨hi.2.2, boundary_contains hb hjz.2.1 (he j)⟩
  have hiA : i ∉ e '' A := by
    rintro ⟨k, hk, hek⟩
    have hh := boundary_contains hb (punctured_trace (hz.2 k) hk.1) (he k)
    rw [hek] at hh
    obtain ⟨x, hx⟩ := P170.trace_nonempty (occurrenceLoop i)
    exact hh hx (Or.inl hx)
  have hfin : B.Finite := encard_ne_top_iff.mp
    (disk_depth_ne_top hy hj.2.2 (disk_pole (hy.2 (e j))))
  rw [← hcard]
  exact (hfin.subset hsub).encard_lt_encard
    ⟨hsub, fun h => hiA (h hiB)⟩

end CriticalFK.P1009

#print axioms CriticalFK.P1009.depth_comparison
