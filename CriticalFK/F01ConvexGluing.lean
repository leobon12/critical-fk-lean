import CriticalFK.F01PlaneCells
import CriticalFK.F01DiskGluing

/-! Two peripheral convex cells contained in analytic charts supply a chart on
the interior of the large convex cell. -/
noncomputable section
open Set Metric Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem glue_convex_cells (T : X ≃ₜ Sph) {B : Set ℂ}
    (hB : Convex ℝ B) (hne : (interior B).Nonempty) (hBK : IsCompact B)
    (C : Bool → PlaneCell B) (hcover : B ⊆ ⋃ i, (C i).region)
    (c : Bool → OpenPartialHomeomorph X ℂ) (hc : ∀ i, A.IsHolomorphicChart (c i))
    (hsub : ∀ i, diskParameter T '' (C i).closed ⊆ (c i).source) :
    ∃ b : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart b ∧
      b.source = diskParameter T '' interior B := by
  obtain ⟨E, hEB, hEK, hEF⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hB hne hBK.isBounded
  rw [hBK.isClosed.closure_eq] at hEK
  let T' := T.trans E.onePointCongr
  let D (i : Bool) := (C i).toDisk E hEK hEF
  have hF (i : Bool) := A.exists_convexCellMap T (c i) (hc i)
    (C i).convex (C i).interior_nonempty (C i).compact.isBounded (C i).compact.isClosed
    (diskParameter_continuous T).continuousOn (diskParameter_injective T).injOn (hsub i)
  choose F hF using hF
  have hFD (i : Bool) : A.CellDiskMap (diskParameter T' '' (D i).closed)
      (diskParameter T' '' (ball (0 : ℂ) 1 ∩ (D i).region)) (F i) := by
    have hclosed : diskParameter T' '' (D i).closed = diskParameter T '' (C i).closed :=
      diskParameter_change_image T E (C i).closed
    have hopen : diskParameter T' '' (ball (0 : ℂ) 1 ∩ (D i).region) =
        diskParameter T '' interior (C i).closed := by
      rw [(C i).toDisk_interior E hEB hEK hEF]
      exact diskParameter_change_image T E (interior (C i).closed)
    rw [hclosed, hopen]
    exact hF i
  have hDc : closedBall (0 : ℂ) 1 ⊆ ⋃ i, (D i).region := by
    rw [← hEK]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hz)
    exact mem_iUnion.mpr ⟨i, z, hi, rfl⟩
  obtain ⟨b, hb, hbs⟩ := A.glue_disk_cells T' D hDc F hFD
  refine ⟨b, hb, hbs.trans ?_⟩
  rw [← diskParameter_disk T', ← hEB]
  exact diskParameter_change_image T E (interior B)

end CriticalFK.F01.ComplexAtlas
