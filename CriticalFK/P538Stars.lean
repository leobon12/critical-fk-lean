import CriticalFK.P538SetLimits

/-! Every raw mosaic cell is made of complete flags, sides, and corners.
Its incidence star therefore contains it, even for a degenerate point disk. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P538
open I01

def CornerCovered {n : ℕ+} (M : ST1.Decorated n)
    (A : Set (ST1.FlagSphere M.1.val)) : Prop :=
  ∀ x ∈ A, ∃ t : ST1.Flag n, x ∈ Set.range (ST1.flagInclusion M.1.val t) ∧
    ∃ i : Fin 3, ST1.flagInclusion M.1.val t (ST1.triangleCorner i) ∈ A

theorem corner_empty {n : ℕ+} (M : ST1.Decorated n) : CornerCovered M ∅ := by
  intro x hx
  exact hx.elim

theorem corner_union {n : ℕ+} {M : ST1.Decorated n} {A B}
    (hA : CornerCovered M A) (hB : CornerCovered M B) : CornerCovered M (A ∪ B) := by
  rintro x (hx | hx)
  · obtain ⟨t, ht, i, hi⟩ := hA x hx
    exact ⟨t, ht, i, Or.inl hi⟩
  · obtain ⟨t, ht, i, hi⟩ := hB x hx
    exact ⟨t, ht, i, Or.inr hi⟩

theorem corner_iUnion {n : ℕ+} {M : ST1.Decorated n} {ι : Sort*}
    {A : ι → Set (ST1.FlagSphere M.1.val)} (h : ∀ i, CornerCovered M (A i)) :
    CornerCovered M (⋃ i, A i) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨t, ht, c, hc⟩ := h i x hi
  exact ⟨t, ht, c, mem_iUnion.mpr ⟨i, hc⟩⟩

theorem corner_flag {n : ℕ+} (M : ST1.Decorated n) (t : ST1.Flag n) :
    CornerCovered M (Set.range (ST1.flagInclusion M.1.val t)) := by
  intro x hx
  exact ⟨t, hx, 0, mem_range_self _⟩

theorem corner_side {n : ℕ+} (M : ST1.Decorated n) (a : S03.TutteSide M) :
    CornerCovered M (tutteSideTrace M a) := by
  have half (t : ST1.Flag n) (i : Fin 3) : CornerCovered M
      (ST1.flagInclusion M.1.val t '' {p | ST1.barycentric p i = 0}) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := hx
    refine ⟨t, mem_range_self _, ?_⟩
    fin_cases i
    · exact ⟨1, ⟨_, by simp [ST1.barycentric, ST1.triangleCorner], rfl⟩⟩
    · exact ⟨0, ⟨_, by simp [ST1.barycentric, ST1.triangleCorner], rfl⟩⟩
    · exact ⟨0, ⟨_, by simp [ST1.barycentric, ST1.triangleCorner], rfl⟩⟩
  cases a with
  | inl t => exact half t 1
  | inr q => exact corner_union (half _ _) (half _ _)

theorem corner_disk {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) :
    CornerCovered M D.cell := by
  apply corner_union
  · exact corner_union (corner_iUnion fun t => corner_iUnion fun _ => corner_flag M t)
      (corner_iUnion fun a => corner_side M (D.dart a))
  · rintro x ⟨hx, rfl⟩
    exact ⟨D.anchor, mem_range_self _, _, hx, rfl⟩

theorem corner_slice {n : ℕ+} {M : ST1.Decorated n} (r : RingPanel M) (lo hi : ℕ) :
    CornerCovered M (r.slice lo hi) :=
  corner_iUnion fun t => corner_iUnion fun _ => corner_flag M t

theorem corner_active {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) :
    CornerCovered M (activeEdgeTrace z) :=
  corner_iUnion fun a => corner_iUnion fun _ => corner_side M (z.disk.dart a)

theorem corner_exposed {k : ℕ} (x : FiniteSample k)
    (z : PeelState (ST1.representative x.1.1))
    (e : PeelEvent (ST1.representative x.1.1)) :
    CornerCovered (ST1.representative x.1.1) (exposedOperation x z e) := by
  unfold exposedOperation
  split
  · exact corner_active z
  · exact corner_union (corner_slice _ _ _) (corner_active z)

theorem corner_option {n : ℕ+} {M : ST1.Decorated n} {α : Type*} (o : Option α)
    (f : α → Set (ST1.FlagSphere M.1.val)) (h : ∀ a, CornerCovered M (f a)) :
    CornerCovered M ((o.map f).getD ∅) := by
  cases o with
  | none => exact corner_empty M
  | some a => exact h a

theorem corner_cell {x : PalmSample} (p : MosaicPiece x) :
    CornerCovered (ST1.representative x.2.1.1.1) p.cell := by
  unfold MosaicPiece.cell
  split
  · exact corner_empty _
  · exact corner_slice _ _ _
  · exact corner_slice _ _ _
  · exact corner_slice _ _ _
  · exact corner_option _ _ fun z => corner_disk z.disk
  · exact corner_iUnion fun i => corner_union (corner_disk _)
      (corner_option _ _ fun z => corner_exposed x.2.1 z _)
  · exact corner_option _ _ corner_active

theorem cell_subset_star {x : PalmSample} (p : MosaicPiece x) : p.cell ⊆ p.star := by
  intro z hz
  obtain ⟨t, ht, i, hi⟩ := corner_cell p z hz
  exact mem_iUnion₂.mpr ⟨t, ⟨i, hi⟩, ht⟩

theorem retainedCell_subset_star {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) :
    retainedCell p j ω h m i ⊆ retainedStar p j ω h m i := by
  unfold retainedCell retainedStar
  cases hc : mosaicPieceAt (p.finite j ω) (p.scale j) h m i with
  | none => exact Subset.rfl
  | some a => exact image_mono (cell_subset_star a)

theorem star_near_cell {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    (hf : S09.placedFlagMesh
      (fun j => ⟨ST4.size (p.finite j ω).1, (p.finite j ω).2.1.1⟩) (p.placement ω))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ h m i,
      ∀ y ∈ retainedStar p j ω h m i,
        ∃ z ∈ retainedCell p j ω h m i, dist y z < ε := by
  filter_upwards [hf ε hε] with j hj h m i y hy
  unfold retainedStar at hy
  unfold retainedCell
  cases hp : mosaicPieceAt (p.finite j ω) (p.scale j) h m i with
  | none => simp [hp] at hy
  | some a =>
    simp only [hp, Option.map_some, Option.getD_some] at hy ⊢
    obtain ⟨q, hq, rfl⟩ := hy
    obtain ⟨t, ⟨c, hc⟩, ⟨s, rfl⟩⟩ := mem_iUnion₂.mp hq
    exact ⟨_, ⟨_, hc, rfl⟩, hj t s (ST1.triangleCorner c)⟩

theorem spatialSetLimit_of_enlargement {A B : ℕ → Set ST1.Sphere} {K : Set ST1.Sphere}
    (ha : SpatialSetLimit A K) (hAB : ∀ j, A j ⊆ B j)
    (hBA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∀ z ∈ B j, ∃ w ∈ A j, dist z w < ε) : SpatialSetLimit B K := by
  intro ε hε
  have he : 0 < ε / 2 := half_pos hε
  filter_upwards [ha (ε / 2) he, hBA (ε / 2) he] with j hj hb
  constructor
  · intro z hz
    obtain ⟨w, hw, hzw⟩ := hb z hz
    obtain ⟨y, hy, hwy⟩ := hj.1 w hw
    exact ⟨y, hy, by linarith [dist_triangle z w y]⟩
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hj.2 y hy
    exact ⟨z, hAB j hz, by linarith⟩

theorem retainedGeometry_limits {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (hp : IsPrimaryExtraction p) :
    ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
      eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
        SpatialSetLimit (fun j => retainedCell p j ω h m i)
          (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
        SpatialSetLimit (fun j => retainedStar p j ω h m i)
          (spatialUpperLimit (fun j => retainedCell p j ω h m i)) := by
  intro h
  have hc : PrimaryCellComparison p := hp.2.2.2.2.2.2.1
  filter_upwards [retainedCell_limits p hp h, hc] with ω hω hmesh
  filter_upwards [hω] with m hm
  intro ha i hi
  refine ⟨hm ha i hi, spatialSetLimit_of_enlargement (hm ha i hi)
    (fun j => retainedCell_subset_star p j ω h m i) ?_⟩
  intro ε hε
  filter_upwards [star_near_cell hmesh.2 hε] with j hj
  exact hj h m i

end CriticalFK.P538
