import CriticalFK.P537Plan

/-! The clause proposed
here is now `I01.ExplorationMesh`, a part of `IsPrimaryExtraction`; the names of this folder
point to it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01

export CriticalFK.I01 (Small exploredCell stepSize SweepMesh EndMesh RingMesh RingBalance
  ExplorationMesh)

theorem small_mono {ε δ : ℝ} {S T : Set ST1.Sphere} (h : Small ε T) (hST : S ⊆ T)
    (he : ε ≤ δ) : Small δ S := fun x hx y hy => (h x (hST hx) y (hST hy)).trans_le he

theorem mesh_of_marked {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : ExplorationMesh p := hp.1.2.2.2.2.2.2.2.2.1

theorem cells_of_marked {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : PrimaryCellComparison p := hp.1.2.2.2.2.2.2.1

theorem labels_of_marked {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}
    (hp : IsMarkedPrimaryExtraction p) : PrimaryLabels p := hp.1.2.2.2.2.2.2.2.1

/-- Why the old text failed: at a sample where every admissible schedule keeps, for
arbitrarily large sizes, one piece which contains the sphere without a small ball about
`q`, there is no local chart. -/
theorem no_localCharts {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)
    (q : ST1.Sphere)
    (hb : ∀ h m, eventuallyAdmissible p ω h m → ∀ r : ℝ, 0 < r → ∃ᶠ j in atTop, ∃ i,
      ∀ y, r ≤ dist y q → y ∈ retainedCell p j ω h m i)
    {x y : ST1.Sphere} (hx : x ≠ q) (hy : y ≠ q) (hxy : x ≠ y) : ¬ P537.LocalCharts p ω := by
  intro hl
  obtain ⟨V, -, hxV, h, A, hA, hpos, hs⟩ := hl (dist x y) (dist_pos.mpr hxy) x
  obtain ⟨m, hm⟩ : A.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    simp [S12.positiveChartSupport] at hpos
  obtain ⟨ha, -, hfin⟩ := hs m hm
  obtain ⟨j, ⟨i, hi⟩, hj⟩ := ((hb h m ha (min (dist x q) (dist y q))
    (lt_min (dist_pos.mpr hx) (dist_pos.mpr hy))).and_eventually hfin).exists
  have h1 : x ∈ retainedCell p j ω h m i := hi x (min_le_left _ _)
  have h2 : y ∈ retainedCell p j ω h m i := hi y (min_le_right _ _)
  exact lt_irrefl _ (hj i ⟨x, Or.inl h1, hxV⟩ x (Or.inl h1) y (Or.inl h2))

end CriticalFK.P872
