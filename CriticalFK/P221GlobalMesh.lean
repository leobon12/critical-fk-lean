import CriticalFK.P221GraphMesh
import CriticalFK.P221RawNiceLaw
import CriticalFK.P220Large
import CriticalFK.P220Reach
import CriticalFK.P215
import CriticalFK.P209Main

/-! Local mesh of the full wall graph, obtained using a bounded side that
contains the observation ball. The global component itself may be unbounded
before the cutoff. -/
noncomputable section
open Set MeasureTheory Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def GraphLocalMesh (_d : DepthReader) (J : AuxiliaryField) : Prop :=
  ∀ root, (comparisonWalls J root).isSome → ∀ z : ℂ, ∀ r t : ℝ, r < t →
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ x ∈ (pt ⁻¹' fullWallBall (comparisonWalls J) root n)ᶜ ∩ closedBall z r,
        closure (connectedComponentIn
          (pt ⁻¹' fullWallBall (comparisonWalls J) root n)ᶜ x) ⊆ ball z t

theorem graphLocalMesh_of_raw (d : DepthReader) (hd : IsGraphDepth d)
    {J : AuxiliaryField} (C : P211.Ctx J) (N : P220.Nice J)
    (hA : ∀ W, Occurs (walls false J) W → ∀ s : Side,
      ∃ P r b, EnclosingParent (walls true J) (W.side s) P r ∧
        (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
          pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
    (hR : ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → RawNice (P211.sideNode J W s))
    (hm : ∀ W, Occurs (walls false J) W → ∀ s : Side,
      IsJordanWindow (sideWindow W s) → rawProperty PresentCover (P211.sideNode J W s)) :
    GraphLocalMesh d J := by
  intro root hroot z r t hrt
  obtain ⟨W, s, hW, hball⟩ := P220.exists_large N (isCompact_closedBall z t)
  have hWv := P202.valid_of (C.val false) hW.1
  have hs := P220.disk_jordan hWv (N.noPole false W hW.1) hW.2
  obtain ⟨P, u, b, hP, hAP⟩ := hA W hW.1 s
  obtain ⟨base, hbase⟩ := P220.comparisonWalls_occurs J false W hW.1
  have hfin := P220.depth_finite N hd hroot (by rw [hbase]; rfl)
  let R := P211.sideNode J W s
  have hrw := hR W hW.1 s hs
  have hzero : pt '' frontier (points R.domain) = wallTrace (comparisonWalls J) base := by
    rw [wallTrace, hbase]
    exact (P211.trace_of_side hWv hs.2
      (P211.side_eq_onSphere hWv hW.2 (Subset.refl _)).symm).symm
  have hdraw := rawDrawing_subset_fullWallBall (comparisonWalls J)
    (comparisonWalls_null J C.val) base R hrw hs.2 hzero
    (fun a ha => (raw_attached_wall_cover C hW.1 R (P211.sg b)
      (raw_root_state C hW.1 hs hP hAP) hrw hs.2 rfl a ha).mono
      (fun V hV => P220.comparisonWalls_occurs J _ V hV))
  have hstart : wallTrace (comparisonWalls J) base ⊆
      fullWallBall (comparisonWalls J) root ((d (comparisonWalls J) root base).toNat) := by
    rw [fullWallBall_eq_depth hd]
    intro y hy
    refine mem_iUnion₂.mpr ⟨base, ?_, hy⟩
    rw [ENat.natCast_toNat hfin.ne]
  apply graph_components_eventually_internal (comparisonWalls J) root base
    ((d (comparisonWalls J) root base).toNat) R hs.2
    (fun _ he => finite_large_raw_side C N.noPole hW.1 hs hP hAP hrw
      (hm W hW.1 s hs) he) hdraw hstart z r t hrt
  intro y hy
  change y ∈ points (sideWindow W s)
  rw [P209.points_sideWindow hWv s]
  exact hball ⟨y, ball_subset_closedBall hy, rfl⟩

/-- Transfer to the auxiliary-field law. These geometric and Palm inputs
are explicit additional premises of this helper, not hypotheses claimed
for either requested P6.11 theorem. -/
theorem graphLocalMesh_ae_of (h0 : S02.CLE4SphereLaw) (h1 : S10.U6_1a)
    (h2 : S10.P6_1) (hmesh : S10.L6_8) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ d : DepthReader, IsGraphDepth d → GraphLocalMesh d J := by
  filter_upwards [P211.ae_ctx h1 (P201.U6_2a_of h1) (P210.L6_5_of h1) h2,
    P220.ae_nice h0 h1 h2 (P215.L6_9_of_geometry h1 h2 hmesh),
    P209.U6_2b_of h1 h2, wall_rawNice_of h1 h2,
    wall_rawPresentCover h1 h2 hmesh] with J hC hN hA hR hm d hd
  apply graphLocalMesh_of_raw d hd hC hN
  · intro W hW s
    obtain ⟨P, r, hP⟩ := (hA W hW s).1
    obtain ⟨σ, hσ, _, hAP⟩ := (hA W hW s).2 P r hP
    obtain ⟨b, rfl⟩ : ∃ b, P211.sg b = σ := by
      rcases hσ with h | h
      · exact ⟨false, by rw [h]; rfl⟩
      · exact ⟨true, by rw [h]; rfl⟩
    exact ⟨P, r, b, hP, hAP⟩
  · exact hR false
  · exact hm false

end CriticalFK.P221
