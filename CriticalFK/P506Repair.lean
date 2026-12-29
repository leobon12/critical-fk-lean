import CriticalFK.I01DefsPolygonal
import CriticalFK.P490Flag

/-! The adjoining-edge repair from I03, note 2, now installed by I01.
The old and new active edges are both physical edges of the same original
flag sphere. The local copy is retained to document the exact repair. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P506
open I01

def advanceRegionRepaired {n : ℕ+} {M : ST1.Decorated n} (c : F14.DiskCode)
    (T : EmbeddedDisk M) : Set (ST1.FlagSphere M.1.val) :=
  match embeddedSplit c T with
  | none => {T.tip}
  | some q =>
      (⋃ t ∈ T.flags \ (q.1.flags ∪ q.2.flags),
        Set.range (ST1.flagInclusion M.1.val t)) ∪
      ((S03.boundaryDart T.filling.2 0).map
        (fun a => tutteSideTrace M (T.dart a))).getD {T.tip} ∪
      ((retainedEmbedding c T).bind fun U =>
        (S03.boundaryDart U.filling.2 0).map
          (fun a => tutteSideTrace M (U.dart a))).getD ∅

theorem advanceRegion_subset_repaired {n : ℕ+} {M : ST1.Decorated n}
    (c : F14.DiskCode) (T : EmbeddedDisk M) :
    advanceRegion c T ⊆ advanceRegionRepaired c T := by
  exact Subset.rfl

theorem advanceRegion_eq_repaired {n : ℕ+} {M : ST1.Decorated n}
    (c : F14.DiskCode) (T : EmbeddedDisk M) :
    advanceRegion c T = advanceRegionRepaired c T := rfl

/-- The initial vertex of every original Tutte dart lies on its whole edge,
including monochromatic base darts. -/
theorem sideOrigin_mem_trace {n : ℕ+} (M : ST1.Decorated n)
    (a : S03.TutteSide M) : sideOrigin M a ∈ tutteSideTrace M a := by
  cases a with
  | inl t =>
    refine ⟨_, ?_, rfl⟩
    cases t.2 <;> norm_num [ST1.barycentric, ST1.triangleCorner]
  | inr q =>
    apply Or.inr
    refine ⟨_, ?_, rfl⟩
    have ht := (P490.first_iff M _).mp (P70.triangleFlag_first M q)
    by_cases ho : (S03.triangleFlag M q).1.1 ∈ M.2
    · have hb := ht.mpr ho
      simp [ho, hb, ST1.barycentric, ST1.triangleCorner]
    · have hb : (S03.triangleFlag M q).2 = true := by
        cases h : (S03.triangleFlag M q).2
        · exact (ho (ht.mp h)).elim
        · rfl
      simp [ho, hb, ST1.barycentric, ST1.triangleCorner]

theorem tip_eq_origin {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M)
    {a : S03.DiskDart T.filling.2} (ha : S03.boundaryDart T.filling.2 0 = some a) :
    T.tip = sideOrigin M (T.dart a) := by
  simp [EmbeddedDisk.tip, ha]

theorem tip_mem_cell {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M)
    {a : S03.DiskDart T.filling.2} (ha : S03.boundaryDart T.filling.2 0 = some a) :
    T.tip ∈ T.cell := by
  apply Or.inl
  apply Or.inr
  rw [tip_eq_origin T ha]
  exact mem_iUnion.mpr ⟨a, sideOrigin_mem_trace M (T.dart a)⟩

theorem source_mem_repaired {n : ℕ+} {M : ST1.Decorated n}
    (c : F14.DiskCode) (T : EmbeddedDisk M) :
    T.tip ∈ advanceRegionRepaired c T := by
  unfold advanceRegionRepaired
  cases embeddedSplit c T
  · exact rfl
  · apply Or.inl
    apply Or.inr
    cases ha : S03.boundaryDart T.filling.2 0 with
    | none => simp
    | some a =>
      simpa only [Option.map_some, Option.getD_some, tip_eq_origin T ha] using
        sideOrigin_mem_trace M (T.dart a)

/-- The precise endpoint missing in a right bridge now lies in the region. -/
theorem retained_tip_mem_repaired {n : ℕ+} {M : ST1.Decorated n}
    {c : F14.DiskCode} {T U : EmbeddedDisk M}
    (hu : retainedEmbedding c T = some U)
    {a : S03.DiskDart U.filling.2} (ha : S03.boundaryDart U.filling.2 0 = some a) :
    U.tip ∈ advanceRegionRepaired c T := by
  have hs : ∃ q, embeddedSplit c T = some q := by
    cases hs : embeddedSplit c T with
    | none => simp [retainedEmbedding, hs] at hu
    | some q => exact ⟨q, rfl⟩
  obtain ⟨q, hq⟩ := hs
  simp only [advanceRegionRepaired, hq]
  apply Or.inr
  simpa only [hu, Option.bind_some, ha, Option.map_some, Option.getD_some,
    tip_eq_origin U ha] using sideOrigin_mem_trace M (U.dart a)

/-- An endpoint outside the allowed region prevents every drawing, including
the empty code. This isolates the obstruction without using continuity. -/
theorem drawsAdvance_target_mem {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D}
    {c : F14.DiskCode} {T U : EmbeddedDisk (ST1.representative J.sample.1)}
    {w : PolygonalCode} (h : DrawsAdvance J c T U w) :
    J.place U.tip ∈ J.place '' advanceRegion c T := by
  rw [← h.2.2.1]
  exact h.2.2.2 ⟨(1 : unitInterval), rfl⟩

theorem no_drawsAdvance_of_target_outside {p : ℕ} {D : S03.Disk p}
    {J : JoinedDisk p D} {c : F14.DiskCode}
    {T U : EmbeddedDisk (ST1.representative J.sample.1)}
    (h : J.place U.tip ∉ J.place '' advanceRegion c T) :
    ¬ ∃ w, DrawsAdvance J c T U w := by
  rintro ⟨w, hw⟩
  exact h (drawsAdvance_target_mem hw)

#print axioms retained_tip_mem_repaired
#print axioms no_drawsAdvance_of_target_outside

end CriticalFK.P506
