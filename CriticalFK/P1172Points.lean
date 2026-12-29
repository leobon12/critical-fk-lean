import CriticalFK.P1172Caller
import CriticalFK.P872Step
import CriticalFK.P874Split
import CriticalFK.P911Cell
import CriticalFK.P660Plan
import CriticalFK.P914Transfer
import CriticalFK.P491RingVertex
import CriticalFK.P658Near
import CriticalFK.P481Cap

/-! P1172, from the cells of sides to all points: every point which a step takes off lies near the cell of a side which this step takes off; the
same for survivors and slices of rings. So `DartFine` gives `RingFine`, `SweepFine`, `EndFine` (`points`). -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P1172
open S48 I01 S03 S08 P656 P660 P70

/-! ## One frame -/
section frame
variable {D : Filling} (F : Frame D)

theorem interior_exact {J : JoinedDisk D.1 D.2} (h : J.Exact) : P872.Exact J.interior := by
  have key : ∀ a : DiskDart D.2, J.darts (J.interior.dart a) = .inl (.inl a) := fun a => J.darts.apply_symm_apply _
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ?_⟩
  · apply J.darts.injective
    rw [h.2.1, key a]
    exact key _
  · have := h.2.2.2.1 (J.interior.dart a)
    rw [key a] at this
    exact this.symm
  · apply J.darts.injective
    rw [P911.next_inner h (key a) (P491.inner_of_crossed ha)]
    exact key _

variable {F} (hcap : S48.CapSphere)
include hcap

/-- Both flags of a triangle inside of the disk are placed in the closed disc. -/
theorem flag_closed {γ : DiskDart D.2} {u t} (hγ : F.cap.interior.dart γ = .inl u)
    (ht : triangleOf (ST1.representative F.cap.sample.1) t = triangleOf _ u) (p) : F.place (spot F.cap t p) ∈ closedDisc := by
  have h1 : F.cap.darts (.inl u) = .inl (.inl γ) := by rw [← hγ]; exact F.cap.darts.apply_symm_apply _
  obtain ⟨a, ha⟩ := P911.triangle_flags F.exact (P491.identity_embedding D) (a := γ)
    (P491.inner_of_crossed (P911.dart_crossed F.exact h1)) (t := t) (.inl ⟨u, h1, ht⟩)
  exact P492.frame_dart_closed hcap F a ⟨_, P491.flag_cell F.cap ha p, rfl⟩

theorem side_closed {γ : DiskDart D.2} {q} (hγ : F.cap.interior.dart γ = .inr q) {y}
    (hy : y ∈ tutteSideTrace (ST1.representative F.cap.sample.1) (.inr q)) : F.place y ∈ closedDisc :=
  (P492.frame_side hcap F y).2 (P911.trace_side hcap (P492.frame_perimeter_pos F) F.exact hγ hy)

variable {ε : ℝ} (hε : 0 < ε) (hs : FlagsNear ε ∅ F)
include hε hs

omit hcap hε in
theorem flag_small (t p q) (hp : F.place (spot F.cap t p) ∈ closedDisc) (hq : F.place (spot F.cap t q) ∈ closedDisc) :
    dist (F.place (spot F.cap t p)) (F.place (spot F.cap t q)) < ε :=
  (hs t).elim (fun h => h p q hp hq) fun ⟨_, h, _⟩ => h.elim

/-- A point of a triangle inside of the disk is near the flag of its crossed side. -/
theorem near_flag {γ : DiskDart D.2} {u t} (hγ : F.cap.interior.dart γ = .inl u)
    (ht : triangleOf (ST1.representative F.cap.sample.1) t = triangleOf _ u) (p) :
    ∃ q ∈ sideCell (ST1.representative F.cap.sample.1) (.inl u), dist (F.place (spot F.cap t p)) (F.place q) < 2 * ε := by
  have h1 : spot F.cap t (ST1.triangleCorner 1) = spot F.cap u (ST1.triangleCorner 1) := by
    rcases (triangleOf_eq_iff _ u t).1 ht.symm with h | h
    · rw [h]
    · rw [h]; exact P911.corner_seam _ _
  refine ⟨spot F.cap u (ST1.triangleCorner 1), ⟨_, rfl⟩, ?_⟩
  rw [← h1]
  exact (flag_small hs t p _ (flag_closed hcap hγ ht _) (flag_closed hcap hγ ht _)).trans (by linarith)

/-- A point of the edge of a side is near the cell of the side. -/
theorem near_trace {d} (hd : d ∈ range F.cap.interior.dart) {y} (hy : y ∈ tutteSideTrace (ST1.representative F.cap.sample.1) d) :
    ∃ q ∈ sideCell (ST1.representative F.cap.sample.1) d, dist (F.place y) (F.place q) < 2 * ε := by
  obtain ⟨γ, hγ⟩ := hd
  cases d with
  | inl u =>
    obtain ⟨p, -, rfl⟩ := hy
    exact ⟨_, ⟨p, rfl⟩, by rw [dist_self]; positivity⟩
  | inr q =>
    let M := ST1.representative F.cap.sample.1
    refine ⟨_, rfl, ?_⟩
    have ho : F.place (sideOrigin M (.inr q)) ∈ closedDisc := by
      refine P492.frame_dart_closed hcap F γ ⟨_, ?_, rfl⟩
      have h1 : F.cap.darts.symm (.inl (.inl γ)) = .inr q := hγ
      unfold dartCell; rw [h1]; exact mem_singleton _
    have hm := side_closed hcap hγ (P911.corner_trace M q)
    have h3 : spot F.cap (seam M (triangleFlag M q)) (ST1.triangleCorner 1) = spot F.cap (triangleFlag M q) (ST1.triangleCorner 1) :=
      P911.corner_seam _ _
    have h1 := flag_small hs (seam M (triangleFlag M q)) (ST1.triangleCorner 1) (ST1.triangleCorner (if (triangleFlag M q).2 then 2 else 0))
      (by rw [h3]; exact hm) ho
    obtain ⟨t, p, ht, rfl, -⟩ := P911.trace_flags _ q hy
    have hc := side_closed hcap hγ hy
    rcases (triangleOf_eq_iff _ (triangleFlag _ q) t).1 ((triangleOf_triangleFlag M q).trans ht.symm) with h | h
    · subst h
      have h4 := flag_small hs _ p (ST1.triangleCorner 1) hc hm
      rw [h3] at h1
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add h4 h1).trans_eq (by ring))
    · subst h
      exact (flag_small hs _ p _ hc ho).trans (by linarith)

/-- A point of the cell of an embedded disk is near the cell of one of its sides, or the disk is a point. -/
theorem near_cell {C : EmbeddedDisk (ST1.representative F.cap.sample.1)} (hC : P872.Exact C) (hr : range C.dart ⊆ range F.cap.interior.dart)
    {y} (hy : y ∈ C.cell) : (∃ d ∈ range C.dart, ∃ q ∈ sideCell (ST1.representative F.cap.sample.1) d, dist (F.place y) (F.place q) < 2 * ε) ∨
      IsEmpty (DiskDart C.filling.2) ∧ C.filling.1 = 0 ∧ y = C.point := by
  rcases isEmpty_or_nonempty (DiskDart C.filling.2) with h | ⟨⟨a⟩⟩
  · refine .inr ⟨h, ?_⟩
    rcases hy with (hy | hy) | hy
    · obtain ⟨t, ⟨b, -⟩, -⟩ := mem_iUnion₂.1 hy; exact h.elim b
    · obtain ⟨b, -⟩ := mem_iUnion.1 hy; exact h.elim b
    · exact hy
  · left
    rcases P872.cell_cases hC a hy with ⟨b, u, t, hu, -, ht, p, rfl⟩ | ⟨b, hb⟩
    · obtain ⟨γ, hγ⟩ := hr ⟨b, rfl⟩
      obtain ⟨q, hq, h⟩ := near_flag hcap hε hs (hγ.trans hu) ht p
      exact ⟨_, ⟨b, hu⟩, q, hq, h⟩
    · exact ⟨_, ⟨b, rfl⟩, near_trace hcap hε hs (hr ⟨b, rfl⟩) hb⟩
end frame
#print axioms near_cell
end CriticalFK.P1172
