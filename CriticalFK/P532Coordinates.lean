import CriticalFK.I01StatementsMosaics

noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace CriticalFK.P532
open I01

/-- The schedule conditions are the last four finite admissibility checks. -/
theorem D7_5_of : I01.D7_5 := I01.D7_5_of

/-- Every rank below the filtered length is attained by an original position. -/
theorem filtered_rank {α : Type*} (p : α → Bool) (l : List α)
    (j : ℕ) (hj : j < (l.filter p).length) :
    ∃ i : Fin l.length, p l[i] = true ∧ ((l.take i).filter p).length = j := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    by_cases ha : p a = true
    · cases j with
      | zero => exact ⟨⟨0, by simp⟩, ha, rfl⟩
      | succ j =>
        have hj' : j < (l.filter p).length := by simpa [ha] using hj
        obtain ⟨i, hi, hr⟩ := ih j hj'
        refine ⟨⟨i+1, by simpa using i.isLt⟩, ?_, ?_⟩
        · simpa using hi
        · simpa [List.take_succ_cons, ha] using congrArg Nat.succ hr
    · have hj' : j < (l.filter p).length := by simpa [ha] using hj
      obtain ⟨i, hi, hr⟩ := ih j hj'
      refine ⟨⟨i+1, by simpa using i.isLt⟩, ?_, ?_⟩
      · simpa using hi
      · simpa [List.take_succ_cons, ha] using hr

/-- The schema includes the coordinate created at each chunk rank. -/
theorem outer_mem (q : MosaicRequests) (j : Fin (mosaicSchema q).chunks) :
    S12.CoordinateKey.outer j ∈ (mosaicSchema q).first := by
  obtain ⟨i, hi, hr⟩ := filtered_rank MosaicRequest.isChunk q j j.isLt
  apply List.mem_flatMap.mpr
  refine ⟨(q[i], i), ?_, ?_⟩
  · exact List.mem_iff_getElem.mpr ⟨i, by simp, by simp⟩
  · change S12.CoordinateKey.outer j ∈ requestCoordinates q i q[i]
    have hr' : chunkRank q i = j := hr
    cases hq : q[i] <;> simp_all [MosaicRequest.isChunk, requestCoordinates]

/-- Both side changes occur, including zero changes, at each sweep rank. -/
theorem sweep_mem (q : MosaicRequests) (j : Fin (mosaicSchema q).sweeps) :
    S12.CoordinateKey.sweepLeft j ∈ (mosaicSchema q).first ∧
    S12.CoordinateKey.sweepRight j ∈ (mosaicSchema q).first := by
  obtain ⟨i, hi, hr⟩ := filtered_rank MosaicRequest.isSweep q j j.isLt
  have hl : S12.CoordinateKey.sweepLeft j ∈ requestCoordinates q i q[i] := by
    have hr' : sweepRank q i = j := hr
    cases hq : q[i] <;> simp_all [MosaicRequest.isSweep, requestCoordinates]
  have hr : S12.CoordinateKey.sweepRight j ∈ requestCoordinates q i q[i] := by
    have hr' : sweepRank q i = j := hr
    cases hq : q[i] <;> simp_all [MosaicRequest.isSweep, requestCoordinates]
  exact ⟨List.mem_flatMap.mpr ⟨(q[i], i), List.mem_iff_getElem.mpr ⟨i, by simp, by simp⟩, hl⟩,
    List.mem_flatMap.mpr ⟨(q[i], i), List.mem_iff_getElem.mpr ⟨i, by simp, by simp⟩, hr⟩⟩

theorem D7_7_of : I01.D7_7 := by
  intro x P h m hm
  refine ⟨(D7_5_of x P h m hm).2.2.2, fun _ => rfl,
    fun j => ⟨outer_mem _ j, rfl⟩, fun _ => rfl, sweep_mem _, ?_⟩
  exact mosaic_discrepancy x P h m

#print axioms D7_5_of
#print axioms D7_7_of
end CriticalFK.P532
