import CriticalFK.P537

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P537
open I01

theorem pieces_length (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    (finiteMosaicPieces x P h m).length = (mosaicRequests h).length := by
  simp [finiteMosaicPieces]

theorem retainedCell_of_getElem {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (i : ℕ) (a : MosaicPiece (p.finite j ω))
    (hi : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = some a) :
    retainedCell p j ω h m i = p.placement ω j '' a.cell := by
  simp [retainedCell, mosaicPieceAt, hi]

theorem retainedStar_of_getElem {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (i : ℕ) (a : MosaicPiece (p.finite j ω))
    (hi : (finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]? = some a) :
    retainedStar p j ω h m i = p.placement ω j '' a.star := by
  simp [retainedStar, mosaicPieceAt, hi]

/-- The star at any one covered corner contains the whole flag. No degree
bound or choice of a preferred lift of a vertex enters this argument. -/
theorem finiteProtectionCovered_of_complete {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (hadm : finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m)
    (hc : (finiteRetention p b j ω h m).Complete b) :
    finiteProtectionCovered p b j ω h m := by
  dsimp only [finiteProtectionCovered]
  intro a t hmeet
  let M := ST1.representative (p.finite j ω).2.1.1.1
  let v := ST1.flagInclusion M.1.val t (ST1.triangleCorner 0)
  have hv : v ∈ ⋃ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m,
      q.cell := by
    rw [hadm.2.2.2.1]
    exact mem_univ _
  obtain ⟨q, hq, hv⟩ := mem_iUnion₂.mp hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have hstar : Set.range (fun u => p.placement ω j (ST1.flagInclusion M.1.val t u)) ⊆
      retainedStar p j ω h m i := by
    rw [retainedStar_of_getElem p j ω h m i q hi]
    rintro _ ⟨u, rfl⟩
    refine ⟨_, ?_, rfl⟩
    exact mem_iUnion₂.mpr ⟨t, ⟨0, hv⟩, ⟨u, rfl⟩⟩
  have hass : (finiteRetention p b j ω h m).assignment i = some a := by
    apply hc.1
    obtain ⟨z, hz, hp⟩ := hmeet
    exact ⟨z, Or.inr (hstar hz), hp⟩
  intro z hz
  exact mem_iUnion₂.mpr ⟨i, hass, Or.inr (hstar hz)⟩

theorem finite_cells_cover {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (hadm : finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m)
    (z : ST1.Sphere) :
    ∃ i < (mosaicRequests h).length, z ∈ retainedCell p j ω h m i := by
  have hz : (p.placement ω j).symm z ∈
      ⋃ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m, q.cell := by
    rw [hadm.2.2.2.1]
    exact mem_univ _
  obtain ⟨q, hq, hz⟩ := mem_iUnion₂.mp hz
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  refine ⟨i, ?_, ?_⟩
  · rw [← pieces_length (p.finite j ω) (p.scale j) h m]
    exact List.getElem?_eq_some_iff.mp hi |>.1
  · rw [retainedCell_of_getElem p j ω h m i q hi]
    exact ⟨_, hz, (p.placement ω j).apply_symm_apply z⟩

/-- A finite family covering at every sufficiently late index still covers
by its spatial upper limits. This uses no convergence of individual cells. -/
theorem upperLimits_cover {N : ℕ} (A : Fin N → ℕ → Set ST1.Sphere)
    (hc : ∀ᶠ j in atTop, ∀ z, ∃ i, z ∈ A i j) (z : ST1.Sphere) :
    ∃ i, z ∈ spatialUpperLimit (A i) := by
  by_contra! hn
  have he : ∀ i, ∀ᶠ j in atTop, z ∉ A i j := by
    intro i
    have hz := hn i
    simp only [spatialUpperLimit, mem_iInter] at hz
    push Not at hz
    obtain ⟨k, hk⟩ := hz
    filter_upwards [eventually_ge_atTop k] with j hj
    intro ha
    exact hk (subset_closure (mem_iUnion₂.mpr ⟨j, hj, ha⟩))
  have hh := (eventually_all.mpr he).and hc
  obtain ⟨j, hj, hjc⟩ := hh.exists
  obtain ⟨i, hi⟩ := hjc z
  exact hj i hi

theorem limit_cells_cover {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (hadm : eventuallyAdmissible p ω h m) (z : ST1.Sphere) :
    ∃ i, z ∈ spatialUpperLimit (fun j => retainedCell p j ω h m i) := by
  have hc : ∀ᶠ j in atTop, ∀ z, ∃ i : Fin (mosaicRequests h).length,
      z ∈ retainedCell p j ω h m i := by
    filter_upwards [hadm] with j hj z
    obtain ⟨i, hi, hz⟩ := finite_cells_cover p j ω h m hj z
    exact ⟨⟨i, hi⟩, hz⟩
  obtain ⟨i, hi⟩ := upperLimits_cover _ hc z
  exact ⟨i.val, hi⟩

theorem limitProtectionCovered_of_complete {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (ω : Ω) (h : ℕ) (m : MosaicMarks)
    (hadm : eventuallyAdmissible p ω h m)
    (hc : (limitRetention p b ω h m).Complete b) :
    ∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a := by
  intro a z hz
  obtain ⟨i, hi⟩ := limit_cells_cover p ω h m hadm z
  have hass := hc.1 i a ⟨z, Or.inl hi, hz⟩
  exact mem_iUnion₂.mpr ⟨i, hass, Or.inl hi⟩

end CriticalFK.P537
