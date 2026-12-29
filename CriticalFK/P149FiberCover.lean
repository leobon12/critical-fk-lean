import CriticalFK.P149Skeleton

/-! The countable closed cover for the nonregular portion of the quotient.
Regularity of the physical map on the indicated open pieces is a separate
geometric assertion; the cover itself follows from the source decomposition. -/

noncomputable section
open Set Topology Metric
namespace CriticalFK.P149
open S07

def regularCarrier (v : CornerPath) (A : AuxiliaryModel v) : Set AuxiliarySphere :=
  {OnePoint.infty} ∪ OnePoint.some '' (closedBall (0 : ℂ) 1)ᶜ ∪
    ⋃ n, OnePoint.some '' interior (tangentDisk v A n)

def regularImage (v : CornerPath) (A : AuxiliaryModel v) :
    Set (AuxiliaryQuotient v A) := auxiliaryProjection v A '' regularCarrier v A

def boundaryPiece (v : CornerPath) (A : AuxiliaryModel v) : ℕ → Set ℂ
  | 0 => sphere 0 1
  | 1 => diameterPoint v '' Icc 0 v.1.toNNReal
  | n + 2 => frontier (tangentDisk v A n)

def boundaryImage (v : CornerPath) (A : AuxiliaryModel v) (n : ℕ) :
    Set (AuxiliaryQuotient v A) :=
  auxiliaryProjection v A '' (OnePoint.some '' boundaryPiece v A n)

theorem boundaryPiece_isCompact (v : CornerPath) (A : AuxiliaryModel v) (n : ℕ) :
    IsCompact (boundaryPiece v A n) := by
  rcases n with _ | _ | n
  · exact isCompact_sphere _ _
  · exact diameter_isCompact v
  · exact (tangentDisk_isCompact v A n).of_isClosed_subset isClosed_frontier
      (tangentDisk_isCompact v A n).isClosed.frontier_subset

theorem auxiliaryProjection_continuous (v : CornerPath) (A : AuxiliaryModel v) :
    Continuous (auxiliaryProjection v A) := continuous_quotient_mk'

theorem boundaryImage_isClosed (v : CornerPath) (A : AuxiliaryModel v)
    [T2Space (AuxiliaryQuotient v A)] (n : ℕ) :
    IsClosed (boundaryImage v A n) :=
  (((boundaryPiece_isCompact v A n).image OnePoint.continuous_coe).image
    (auxiliaryProjection_continuous v A)).isClosed

/-- The last Moore clause covers the quotient by the full skeleton. Removing
the exterior and the disk interiors leaves precisely countably many closed
outer-circle, diameter and tangent-circle images. -/
theorem nonregular_covered {v : CornerPath} {A : AuxiliaryModel v}
    (hM : MooreDecomposition v A) :
    (regularImage v A)ᶜ ⊆ ⋃ n, boundaryImage v A n := by
  intro q hq
  have hcover := auxiliarySkeleton_surjects hM
  obtain ⟨x, hx, rfl⟩ : q ∈ auxiliaryProjection v A '' auxiliarySkeleton v A := by
    rw [hcover]
    exact mem_univ q
  have hxR : x ∉ regularCarrier v A := fun h => hq ⟨x, h, rfl⟩
  rcases hx with hx | ⟨z, hz, rfl⟩
  · exact (hxR (Or.inl (Or.inl hx))).elim
  rcases hz with (hzout | hzdiam) | hzD
  · have hzclosed : z ∈ closedBall (0 : ℂ) 1 := by
      by_contra h
      exact hxR (Or.inl (Or.inr ⟨z, h, rfl⟩))
    have hzbdry : z ∈ sphere (0 : ℂ) 1 := by
      exact le_antisymm hzclosed (not_lt.mp hzout)
    exact mem_iUnion.mpr ⟨0, OnePoint.some z, ⟨z, hzbdry, rfl⟩, rfl⟩
  · exact mem_iUnion.mpr ⟨1, OnePoint.some z, ⟨z, hzdiam, rfl⟩, rfl⟩
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hzD
    have hni : z ∉ interior (tangentDisk v A n) := fun h =>
      hxR (Or.inr (mem_iUnion.mpr ⟨n, z, h, rfl⟩))
    have hf : z ∈ frontier (tangentDisk v A n) :=
      ⟨subset_closure hn, hni⟩
    exact mem_iUnion.mpr ⟨n + 2, OnePoint.some z, ⟨z, hf, rfl⟩, rfl⟩

end CriticalFK.P149
