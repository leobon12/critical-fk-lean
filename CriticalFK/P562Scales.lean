import CriticalFK.I01StatementsActualDensity
import Mathlib.Data.List.OfFn

noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P562
open I01

theorem readMosaicPiece_request (x : PalmSample) (P : ℝ) (q : MosaicRequests)
    (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) :
    (readMosaicPiece x P q m i r).request = r := by
  cases r <;> simp only [readMosaicPiece] <;> split <;> rfl

theorem finiteMosaicPieces_requests (x : PalmSample) (P : ℝ) (h : ℕ)
    (m : MosaicMarks) :
    (finiteMosaicPieces x P h m).map MosaicPiece.request = mosaicRequests h := by
  simp only [finiteMosaicPieces, List.map_map, Function.comp_def,
    readMosaicPiece_request, List.zipIdx_map_fst]

theorem sweep_count (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) :
    ((finiteMosaicPieces x P h m).filter (fun p => p.request.isSweep)).length =
      ((mosaicRequests h).filter MosaicRequest.isSweep).length := by
  have e := congrArg (fun l => (l.filter MosaicRequest.isSweep).length)
    (finiteMosaicPieces_requests x P h m)
  simpa only [List.filter_map, List.length_map, Function.comp_def] using e

theorem actualSweep_outside (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) (hi : c.key.schema.sweeps ≤ i) :
    actualSweep x P c.key.requests m i = [] := by
  have hlen : ((finiteMosaicPieces x P c.key.requests m).filter
      (fun p => p.request.isSweep)).length ≤ i := by
    rw [sweep_count]
    exact hi
  simp [actualSweep, pieceWithSweep, List.getElem?_eq_none hlen]

theorem raw_key_word (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) :
    keyWord c (rawChartKey c x P m) i =
      (actualSweep x P c.key.requests m i).map Prod.fst := by
  unfold keyWord
  split
  next w hw =>
    obtain ⟨l, b, r, _, hb, _⟩ := List.findSome?_eq_some_iff.mp hw
    split at hb
    next h =>
      have he := List.getElem_idxOf h
      have hw' := Option.some.inj hb
      rw [← hw']
      simp only [rawChartKey, actualBlockAtom, actualReferenceRaw]
      simp only [Fin.getElem_fin, Fin.val_mk]
      change (List.ofFn fun q : Fin (actualSweep x P c.key.requests m
        ((compiledLayout c b).sweeps[(compiledLayout c b).sweeps.idxOf i])).length =>
          ((actualSweep x P c.key.requests m
            ((compiledLayout c b).sweeps[(compiledLayout c b).sweeps.idxOf i]))[q.val]).1) = _
      rw [List.ofFn_getElem_eq_map, he]
    next h => simp at hb
  next hw =>
    have hn : ¬ c.sweepRetained i := by
      rintro ⟨b, hb⟩
      have hn := List.findSome?_eq_none_iff.mp hw b (by simp)
      have hi := List.idxOf_lt_length_iff.mpr hb
      simp [hi] at hn
    by_cases hi : i < c.key.schema.sweeps
    · simp [hi, rawChartKey, hn]
    · simp [hi, actualSweep_outside c x P m i (Nat.le_of_not_gt hi)]

theorem actualSweep_length (c : FiniteChartCode) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (hc : c.Realized x P m) (i : Fin c.key.schema.sweeps) :
    (actualSweep x P c.key.requests m i).length =
      (chartCoordinates c.key x P m).elapsed i := by
  unfold actualSweep chartCoordinates mosaicCoordinates
  cases he : pieceWithSweep (finiteMosaicPieces x P c.key.requests m) i with
  | none => simp [he]
  | some p =>
    have hm : p ∈ (finiteMosaicPieces x P c.key.requests m).filter
        (fun p => p.request.isSweep) := List.mem_of_getElem? he
    have hp := (List.mem_filter.mp hm).1
    have hs := (List.mem_filter.mp hm).2
    have hv := (hc.1.2.1 p hp).2.2.2
    cases hr : p.request <;> simp_all [MosaicRequest.isSweep]

/-- Exact recovery holds even for zero scales and for unused sweep indices. -/
theorem KeyScalesExact_of : I01.KeyScalesExact := by
  intro c x P m _ hc
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    dsimp only [keyScales, finiteScales]
    by_cases hi : i < c.key.schema.sweeps
    · simp only [hi, dite_true, ite_true, raw_key_word, List.length_map,
        actualSweep_length c x P m hc ⟨i, hi⟩]
    · simp [hi]
  · funext i
    dsimp only [keyScales, finiteScales]
    rw [raw_key_word]

end CriticalFK.P562
