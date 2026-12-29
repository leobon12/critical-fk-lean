import CriticalFK.P506Plan
import CriticalFK.P490Disk

/-! Gap8 of the plan P506: the finite recursion. One executed step succeeds, keeps
the representation and the disk geometry, and stays in the parent cell; the
statement about the list of states follows by induction on the fuel. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1288
open I01 P506

variable {n : ℕ+} {M : ST1.Decorated n}

theorem trace_sub_cell (T : EmbeddedDisk M) (a : S03.DiskDart T.filling.2) :
    tutteSideTrace M (T.dart a) ⊆ T.cell := fun _ hx =>
  Or.inl (Or.inr (mem_iUnion.mpr ⟨a, hx⟩))

/-- A represented code which is not a point has an active edge. -/
theorem represents_perimeter {c : F14.DiskCode} {T : S08.Filling}
    (h : Represents c T) : T.1 = c.perimeter := by
  cases c with
  | point => exact h.1
  | bridge a b =>
    obtain ⟨_, _, _, _, _, _, h, _⟩ := h
    exact h
  | ring p s runs a b =>
    obtain ⟨_, _, _, _, _, _, h, _⟩ := h
    exact h

theorem perimeter_pos {c : F14.DiskCode} (hc : c.WellFormed) (hn : c ≠ .point) :
    0 < c.perimeter := by
  cases c with
  | point => exact (hn rfl).elim
  | bridge a b => simp only [F14.DiskCode.perimeter]; omega
  | ring p s runs a b => exact hc.1

theorem split_exists (hb : BridgeSplitting) (hr : RingSplitting)
    {c : F14.DiskCode} {T : EmbeddedDisk M} (hc : c.WellFormed) (hn : c ≠ .point)
    (h : Represents c T.filling) (hT : DiskGeometry T) :
    ∃ D E, IsEmbeddedSplit c T D E := by
  cases c with
  | point => exact (hn rfl).elim
  | bridge a b => exact hb n M a b T hc h hT
  | ring p s runs a b => exact hr n M p s runs a b T hc h hT

/-- The retained embedding is one of the two children, and carries the retained code. -/
theorem retained_of_split {c : F14.DiskCode} {T : EmbeddedDisk M}
    {q : EmbeddedDisk M × EmbeddedDisk M} (hq : embeddedSplit c T = some q)
    (hs : IsEmbeddedSplit c T q.1 q.2) :
    ∃ U, retainedEmbedding c T = some U ∧ (U = q.1 ∨ U = q.2) ∧
      Represents c.retained U.filling := by
  cases c with
  | point => exact hs.2.2.2.2.elim
  | bridge a b =>
    obtain ⟨-, -, -, -, ha, hb, -⟩ := hs
    refine ⟨if a.perimeter ≤ b.perimeter then q.2 else q.1, ?_, ?_, ?_⟩
    · simp [retainedEmbedding, hq]
    · split_ifs <;> simp
    · simp only [F14.DiskCode.retained]
      split_ifs
      · exact hb
      · exact ha
  | ring p s runs a b =>
    obtain ⟨-, -, -, -, -, hb, -⟩ := hs
    exact ⟨q.2, by simp [retainedEmbedding, hq], Or.inr rfl, hb⟩

theorem region_sub_cell {c : F14.DiskCode} {T U : EmbeddedDisk M}
    {q : EmbeddedDisk M × EmbeddedDisk M} (hq : embeddedSplit c T = some q)
    (hU : retainedEmbedding c T = some U) (hsub : U.cell ⊆ T.cell)
    (hp : 0 < T.filling.1) : advanceRegion c T ⊆ T.cell := by
  obtain ⟨a, ha⟩ := P490.bd_exists (D := T.filling.2) hp 0
  simp only [advanceRegion, hq, hU, ha, Option.map_some, Option.getD_some, Option.bind_some]
  refine union_subset (union_subset ?_ (trace_sub_cell T a)) ?_
  · exact iUnion₂_subset fun t ht x hx =>
      Or.inl (Or.inl (mem_iUnion₂.mpr ⟨t, ht.1, hx⟩))
  · cases hb : S03.boundaryDart U.filling.2 0 with
    | none => simp
    | some b => simpa using (trace_sub_cell U b).trans hsub

/-- One executed step. -/
theorem step (hb : BridgeSplitting) (hr : RingSplitting) (hi : SplitInheritance)
    {c : F14.DiskCode} {T : EmbeddedDisk M} (hc : c.WellFormed) (hn : c ≠ .point)
    (h : Represents c T.filling) (hT : DiskGeometry T) :
    ∃ U, retainedEmbedding c T = some U ∧ Represents c.retained U.filling ∧
      DiskGeometry U ∧ U.cell ⊆ T.cell ∧ advanceRegion c T ⊆ T.cell := by
  obtain ⟨q, hq, hs⟩ := embeddedSplit_spec c T (split_exists hb hr hc hn h hT)
  obtain ⟨U, hU, hor, hrep⟩ := retained_of_split hq hs
  obtain ⟨hD, hE, hDc, hEc⟩ := hi n M c T q.1 q.2 hc hT hs
  have hg : DiskGeometry U ∧ U.cell ⊆ T.cell := by
    rcases hor with rfl | rfl
    · exact ⟨hD, hDc⟩
    · exact ⟨hE, hEc⟩
  exact ⟨U, hU, hrep, hg.1, hg.2, region_sub_cell hq hU hg.2
    (by rw [represents_perimeter h]; exact perimeter_pos hc hn)⟩

theorem segment_head (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) :
    (embeddedSegment p fuel c T)[0]? = some T := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [embeddedSegment]
    split
    · cases retainedEmbedding c T <;> rfl
    · rfl

theorem trace (hb : BridgeSplitting) (hr : RingSplitting) (hi : SplitInheritance)
    (p fuel : ℕ) (c : F14.DiskCode) (T : EmbeddedDisk M) (hc : c.WellFormed)
    (h : Represents c T.filling) (hT : DiskGeometry T) :
    (embeddedSegment p fuel c T).length = (F14.runSegment p fuel c).word.length + 1 ∧
    ∀ i, i+1 < (embeddedSegment p fuel c T).length →
      ∃ A B, (embeddedSegment p fuel c T)[i]? = some A ∧
        (embeddedSegment p fuel c T)[i+1]? = some B ∧
        ((F14.DiskCode.retained^[i]) c).WellFormed ∧ DiskGeometry A ∧ DiskGeometry B ∧
        retainedEmbedding ((F14.DiskCode.retained^[i]) c) A = some B ∧
        advanceRegion ((F14.DiskCode.retained^[i]) c) A ⊆ T.cell := by
  induction fuel generalizing c T with
  | zero => simp [embeddedSegment, F14.runSegment]
  | succ fuel ih =>
    by_cases hband : F14.InBand p c.perimeter ∧ c ≠ .point
    · obtain ⟨U, hU, hrep, hgU, hsub, hreg⟩ := step hb hr hi hc hband.2 h hT
      have hseg : embeddedSegment p (fuel+1) c T =
          T :: embeddedSegment p fuel c.retained U := by
        simp only [embeddedSegment, ite_eq_left hband, hU]
      obtain ⟨hl, hs⟩ := ih c.retained U (F14.retained_wf c hc) hrep hgU
      rw [hseg]
      refine ⟨?_, ?_⟩
      · simp only [F14.runSegment, ite_eq_left hband, F14.SegmentOutput.prepend,
          List.length_cons, hl]
      · intro i hlt
        cases i with
        | zero =>
          exact ⟨T, U, rfl, by simpa using segment_head p fuel c.retained U,
            hc, hT, hgU, hU, hreg⟩
        | succ i =>
          obtain ⟨A, B, hA, hB, hw, hgA, hgB, hret, hr'⟩ :=
            hs i (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hlt)
          exact ⟨A, B, by simpa using hA, by simpa using hB, hw, hgA, hgB, hret,
            hr'.trans hsub⟩
    · simp [embeddedSegment, F14.runSegment, ite_eq_right hband]

theorem Gap8_of : CriticalFK.P506.Gap8 := by
  intro hb hr hi n M p fuel c T hc h hT
  obtain ⟨hl, hs⟩ := trace hb hr hi p fuel c T hc h hT
  refine ⟨hl, ?_, ?_⟩
  · intro hf hband hn
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hf.ne'
    change 1 < (embeddedSegment p (fuel+1) c T).length
    rw [hl]
    simp [F14.runSegment, hband, hn, F14.SegmentOutput.prepend]
  · intro i hlt
    obtain ⟨A, B, hA, hB, hw, hgA, hgB, hret, hreg⟩ := hs i hlt
    simp only [hA, hB, Option.getD_some]
    exact ⟨hw, hgA, hgB, hret, hreg⟩

#print axioms Gap8_of
end CriticalFK.P1288
