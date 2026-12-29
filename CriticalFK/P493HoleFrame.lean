import CriticalFK.P493FrameSide
import CriticalFK.P493FreshPinches
import CriticalFK.P84Region
import CriticalFK.P70

/-! A filling with vanishing relative pinches can be left wholly unresolved. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S48
variable {D : S08.Filling}

theorem frame_cut (F : Frame D) :
    P84.CutAt F.cap.sample.1 F.cap.anchor (I01.capWord D.1) D.2 S03.pointDisk :=
  ⟨F.cap.darts, ⟨F.exact.2.1, F.exact.2.2.1, F.exact.2.2.2.1⟩,
    F.exact.2.2.2.2⟩

theorem nonseam_trace_side (F : Frame D) (i : S09.SourceLoop (capSample F.cap))
    (hi : i ≠ capLoop F.cap) :
    ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 i ⊆ capSide F.cap := by
  obtain ⟨A, B, bl, -, hB, -, -, hSides, -⟩ :=
    P84.sides_of_cut P70.U3_tutte_of (frame_cut F)
  have hB0 : Nat.card {u // B u} = 0 := hB
  have hempty : IsEmpty {u // B u} := Finite.card_eq_zero_iff.mp hB0
  have hSides := hSides F.exact.1
  obtain ⟨R, S, hR, hS, hRS, hcover, hmem⟩ := P84.regions hSides
  have hredR : redPoint F.cap ∉ R := by
    intro h
    rcases (hmem F.cap.anchor (ST1.triangleCorner 2)).mp h with h | ⟨-, h⟩
    · exact hSides.al _ h rfl
    · unfold P84.BlueP at h
      split_ifs at h <;> norm_num [ST1.triangleCorner] at h
  have hredTrace : redPoint F.cap ∉ ST1.interfaceTrace
      (ST1.representative F.cap.sample.1).1.val
      (ST1.representative F.cap.sample.1).2 (capLoop F.cap) := by
    intro h
    have hm := F.seam ▸ mem_image_of_mem F.place h
    rw [F.outer] at hm
    obtain ⟨z, -, hz⟩ := hm
    exact OnePoint.coe_ne_infty z hz
  have hredS : redPoint F.cap ∈ S := by
    have h : redPoint F.cap ∈ R ∪ S := hcover ▸ hredTrace
    exact h.resolve_left hredR
  have hCS : connectedComponentIn
      (ST1.interfaceTrace (ST1.representative F.cap.sample.1).1.val
        (ST1.representative F.cap.sample.1).2 (capLoop F.cap))ᶜ
        (redPoint F.cap) ⊆ S := by
    apply isPreconnected_connectedComponentIn.subset_left_of_subset_union hS hR hRS.symm
    · rw [union_comm, ← hcover]
      exact connectedComponentIn_subset _ _
    · exact ⟨_, mem_connectedComponentIn hredTrace, hredS⟩
  rintro z ⟨u, hu, s, rfl⟩ hz
  have hA : A u := by
    rcases hSides.cover u with h | h | h
    · exact h
    · exact (hempty.false ⟨u, h⟩).elim
    · exact (hi (hu.symm.trans h)).elim
  exact Set.disjoint_left.mp hRS ((hmem u _).mpr (Or.inl hA)) (hCS hz)

theorem frame_nonseam_loop_subset (hCap : CapSphere) (F : Frame D)
    (i : S09.SourceLoop (capSample F.cap)) (hi : i ≠ capLoop F.cap) :
    range (F.tour i) ⊆ closedDisc := by
  rw [(F.tour_spec i).2, ← frame_side hCap F]
  exact image_mono (nonseam_trace_side F i hi)

theorem inside_unit_disk {ε : ℝ} (hε : 0 < ε) {S : Set ST3.Sphere}
    (hS : S ⊆ closedDisc) : InsideOne ε {Metric.closedBall 0 1} S := by
  refine ⟨Metric.closedBall 0 1, mem_singleton _, ?_⟩
  intro z hz
  obtain ⟨u, hu, rfl⟩ := hS hz
  exact ⟨u, hu, by simpa using hε⟩

theorem spatial_whole_disk (hCap : CapSphere) {ε : ℝ} (hε : 0 < ε)
    (F : Frame D) (y : LoopDisk) (hy : RegularDisk y) (hF : BoundaryNear ε F y) :
    SpatialNear ε {Metric.closedBall 0 1} F y := by
  refine ⟨hF, fun _ => Or.inr (inside_unit_disk hε inter_subset_right), ?_⟩
  refine ⟨∅, ∅, Equiv.equivOfIsEmpty _ _, by simp, fun i => i.2.elim,
    fun i _ hi => Or.inr (inside_unit_disk hε (frame_nonseam_loop_subset hCap F i hi)), ?_⟩
  intro i _
  exact Or.inr (inside_unit_disk hε ((hy.2.2.2.2.2 i).trans
    (image_mono Metric.ball_subset_closedBall)))

theorem unpinched_spatial_eventually (hCap : CapSphere) (hU : UnpinchedFrame)
    (D : ℕ → S08.Filling) (y : LoopDisk) (hy : RegularDisk y)
    (hp : Tendsto (fun n => (D n).1) atTop atTop)
    (hpinch : Tendsto (fun n => relativePinch (D n)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n in atTop,
      ∃ F : Frame (D n), SpatialNear ε {Metric.closedBall 0 1} F y := by
  intro ε hε
  obtain ⟨η, hη, K, hK⟩ := hU y hy ε hε
  filter_upwards [hp.eventually (eventually_ge_atTop (max K 1)),
    hpinch.eventually (gt_mem_nhds hη)] with n hn hpinch
  have hpos : 0 < (D n).1 := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K 1).trans hn)
  obtain ⟨J, hJ⟩ := (hCap (D n) hpos).1
  obtain ⟨F, -, hF⟩ := hK (D n) ((le_max_left K 1).trans hn)
    (no_pinch_of_relativePinch hpos hpinch) J hJ
  exact ⟨F, spatial_whole_disk hCap hε F y hy hF⟩

#print axioms unpinched_spatial_eventually
end CriticalFK.P493
