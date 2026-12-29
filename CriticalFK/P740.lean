import CriticalFK.P740Raw

/-! P740: `P221.Gap7`. Components of the complement of a full-wall ball are raw nodes of a
side of the root, and these are Jordan disks on the sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint
open scoped Classical
namespace CriticalFK.P740
open S10 S11 P221

/-- A component off a closed set containing the wall stays in its side. -/
theorem component_eq {W : S10.Wall} (hW : W.Valid) (s : Side) {B R : Set ℂ}
    (hB : pt ⁻¹' W.loop.trace ⊆ B)
    (hR : R ∩ points (sideWindow W s) = B ∩ points (sideWindow W s))
    {x : ℂ} (hx : x ∈ Bᶜ) (hxU : x ∈ points (sideWindow W s)) :
    connectedComponentIn Bᶜ x = connectedComponentIn (points (sideWindow W s) \ R) x := by
  have hset : points (sideWindow W s) \ R = Bᶜ ∩ points (sideWindow W s) := by
    ext z
    have hz : z ∈ R ∩ points (sideWindow W s) ↔ z ∈ B ∩ points (sideWindow W s) := by rw [hR]
    simp only [mem_inter_iff] at hz
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  rw [hset]
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx)
    refine subset_inter (connectedComponentIn_subset _ _) ?_
    obtain ⟨A, hA⟩ := P205.side_twoSides hW s
    have hxs : pt x ∈ W.side s := by
      rw [P209.points_sideWindow hW s] at hxU; exact hxU
    have hd : Disjoint (pt '' connectedComponentIn Bᶜ x) W.loop.trace := by
      rw [disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hzT
      exact connectedComponentIn_subset _ _ hz (hB hzT)
    have hin : pt x ∈ pt '' connectedComponentIn Bᶜ x :=
      mem_image_of_mem pt (mem_connectedComponentIn hx)
    rcases hA.side_of (isPreconnected_connectedComponentIn.image pt
      OnePoint.continuous_coe.continuousOn) hd with h | h
    · intro z hz
      rw [P209.points_sideWindow hW s]
      exact h (mem_image_of_mem pt hz)
    · exact absurd (h hin) (disjoint_left.mp hA.disj hxs)
  · exact connectedComponentIn_mono x inter_subset_left

theorem charts_of {J : AuxiliaryField} (hball : OrdinarySideBalls J)
    (hgood : ∀ W, Occurs (comparisonWalls J) W → W.Valid ∧ ∀ s : Side,
      IsDirichletDomain (sideWindow W s) ∧ RawDirichletReads (P211.sideNode J W s) ∧
        ∀ a, NodeRim a (P211.sideNode J W s)) : GraphComponentCharts J := by
  intro root W hW hpar n x hx
  obtain ⟨hv, hside⟩ := hgood W ⟨root, hW⟩
  have htr : pt ⁻¹' W.loop.trace ⊆ pt ⁻¹' fullWallBall (comparisonWalls J) root n := by
    have h := fullWallBall_mono (comparisonWalls J) root (Nat.zero_le n)
    have hz : fullWallBall (comparisonWalls J) root 0 = W.loop.trace := by
      simp [fullWallBall, wallTrace, hW]
    exact preimage_mono (hz ▸ h)
  obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ points (sideWindow W s) := by
    have hT := P209.wall_sides hv
    have hxT : pt x ∈ W.left ∪ W.right := by
      rw [hT.union]; exact fun h => hx (htr h)
    rcases hxT with h | h
    · exact ⟨.left, by rw [P209.points_sideWindow hv]; exact h⟩
    · exact ⟨.right, by rw [P209.points_sideWindow hv]; exact h⟩
  obtain ⟨hD, hread, hrim⟩ := hside s
  have hb := hball root W hW hpar s n
  rw [component_eq hv s htr hb hx hs]
  have hxR : x ∈ points (sideWindow W s) \
      rawDrawing (sideWindow W s) (baseMean W s) (baseField J W s) n :=
    ⟨hs, fun h => hx (hb.subset ⟨h, hs⟩).1⟩
  obtain ⟨a, rfl, hxa⟩ := raw_complement_covered _ _ _ n x hxR
  obtain ⟨z, hz, he⟩ := raw_node_is_component (sideWindow W s) (baseMean W s)
    (baseField J W s) (connected_of_dirichlet hD).isPreconnected
    (fun e hne => (hread e hne).2.1.closure) (fun e hne => (hread e hne).2.1.frontier)
    a ⟨x, hxa⟩
  obtain ⟨G, hG, hGp, _⟩ := jordan_of_rimmed (hread a ⟨x, hxa⟩).1 (hrim a ⟨x, hxa⟩)
  refine ⟨G, hG, hGp.trans (he.trans (connectedComponentIn_eq ?_))⟩
  rw [← he]; exact hxa

/-- **P221.Gap7**, from the two named wall-law inputs. -/
theorem Gap7_of (hb : S10.U6_1b) (hh : S10.U6_1h) : CriticalFK.P221.Gap7 := by
  filter_upwards [ae_all_iff.mpr fun p => wall_rims hb hh p,
    ae_all_iff.mpr fun p => wall_rawProperty_new hb hh scalar_dirichlet_meas scalar_dirichlet_ae p,
    ae_all_iff.mpr fun p => wall_rawProperty_new hb hh
      (scalar_frame_meas P201.U6_1a_new.1) (scalar_frame_ae P201.U6_1a_new.1) p,
    ae_all_iff.mpr fun p => wall_rawProperty_new hb hh scalar_reads_meas scalar_reads_ae p,
    ae_all_iff.mpr fun p => (hh p).1.2.2] with J hr hd hf hq hv hball
  apply charts_of hball
  intro W hW
  obtain ⟨p, hp⟩ := (occurs_comparisonWalls_iff J W).mp hW
  have hval := ((hv p).1 W hp).1
  exact ⟨hval, fun s => ⟨P220.sideWindow_dirichlet hval (hr p W hp).1 s,
    fun a ha => ⟨hd p W hp s a ha, hf p W hp s a ha, hq p W hp s a ha⟩, (hr p W hp).2 s⟩⟩

#print axioms Gap7_of
end CriticalFK.P740
