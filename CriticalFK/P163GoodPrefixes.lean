import CriticalFK.P163BadSubsequence

/-! Positive compact-prefix records force actual finite survival and endpoint
localization. They therefore let the finite-word ring estimates apply. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08 F14

lemma compact_endpointBox {P : ℝ} (hP : 1 < P) (b : SideLengths) (h : ℝ≥0)
    {δ M : ℝ} (hδ : 0 < δ) {w : PeelingSequence}
    (hw : w ∈ survives ⌊F05.peelingTime P * (h : ℝ)⌋₊)
    (hc : CompactSurvival h δ M (stopVector h (sequencePath P b w))) :
    endpointBox P δ M b ((List.ofFn (wordRead ⌊F05.peelingTime P * (h : ℝ)⌋₊ w)).map forgetStep) := by
  let r := fun i => forgetStep (wordRead ⌊F05.peelingTime P * (h : ℝ)⌋₊ w i)
  have he : scaledWordPath P (scaledStart P b) r = stopVector h (sequencePath P b w) := by
    dsimp only [r]
    rw [← sequenceMove_read hw, raw_prefix hP]
    rfl
  rw [← he] at hc
  obtain ⟨e, he'⟩ := compact_wordEndpoint hP b h δ M hδ r hc
  refine ⟨e, ?_, ?_, ?_⟩
  · simpa only [wordEndpoint, r, List.map_ofFn, Function.comp_def] using he'
  · have hh := hc h le_rfl 0
    have hh' := congrArg Prod.fst (endpoint_at_cut hP b h r he')
    change _ = (e.left : ℝ) / P at hh'
    simpa only [← hh'] using (show (vectorEval (scaledWordPath P (scaledStart P b) r) h).1 ∈ Icc δ M
      from ⟨hh.1, hh.2.1⟩)
  · have hh := hc h le_rfl 1
    have hh' := congrArg Prod.snd (endpoint_at_cut hP b h r he')
    change _ = (e.right : ℝ) / P at hh'
    simpa only [← hh'] using (show (vectorEval (scaledWordPath P (scaledStart P b) r) h).2 ∈ Icc δ M
      from ⟨hh.1, hh.2.1⟩)

theorem records_surviving_box {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {b : ℕ → SideLengths}
    {w : ℕ → PeelingSequence} {v : S07.CornerPath} (hv : S07.CornerRegular v)
    (hc : Tendsto (fun n => peelingRecord (P n) (b n) (w n)) atTop (𝓝 (cornerRecord v)))
    (q : ℚ) (hh : (Real.toNNReal (q : ℝ) : ℝ≥0∞) < v.1) :
    ∃ k : ℕ, ∀ᶠ n in atTop,
      let h := Real.toNNReal (q : ℝ)
      let N := ⌊F05.peelingTime (P n) * (h : ℝ)⌋₊
      w n ∈ survives N ∧ endpointBox (P n) ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) (b n)
        ((List.ofFn (wordRead N (w n))).map forgetStep) := by
  obtain ⟨k, hk⟩ := regular_record_box hv q hh
  let H := Real.toNNReal (q : ℝ)
  let a₀ := boxBump H ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2)
    (stopVector H (vectorVersion v.2))
  have ha₀ : 0 < a₀ := hk
  have hm : Tendsto (fun n => peelingObservation (P n) (b n) H
      (boxBump H ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2)) (w n)) atTop (𝓝 a₀) := by
    have he : recordTest (q, k, none) = boxBump H ((k : ℝ) + 2)⁻¹ ((k : ℝ) + 2) := by
      funext p
      simp only [recordTest, recordCut, recordLower, recordUpper, mul_one, H]
    have ht := records_coordinate_tendsto hc (q, k, none)
    rw [he] at ht
    simpa only [recordCut, cornerObservation, indicator_apply, mem_setOf_eq, hh, if_true] using ht
  refine ⟨k, ?_⟩
  filter_upwards [hm.eventually_const_lt ha₀] with n hn
  have hs : w n ∈ survives ⌊F05.peelingTime (P n) * (H : ℝ)⌋₊ := by
    by_contra hs
    simp [peelingObservation, indicator_of_notMem hs] at hn
  refine ⟨hs, compact_endpointBox (hP n) (b n) H (by positivity) hs ?_⟩
  by_contra hbad
  have hb := boxBump_eq_zero hbad
  simp only [peelingObservation, indicator_of_mem hs, hb, lt_self_iff_false] at hn

lemma step_index_before {P : ℝ} (hP : 1 < P) (h : ℝ≥0) {i : ℕ}
    (hi : stepTime P i < h) : i < ⌊F05.peelingTime P * (h : ℝ)⌋₊ := by
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  have hh := (div_lt_iff₀ (clock_pos hP)).mp hi
  push_cast
  nlinarith

lemma good_prefix_mark {P δ M a d ε : ℝ} (b : SideLengths) (h : ℝ≥0)
    {w : PeelingSequence} (hs : w ∈ survives ⌊F05.peelingTime P * (h : ℝ)⌋₊)
    (hb : endpointBox P δ M b
      ((List.ofFn (wordRead ⌊F05.peelingTime P * (h : ℝ)⌋₊ w)).map forgetStep))
    (hg : w ∉ sequenceBad P δ M a d ε b h) {i : ℕ} {c : Side} {r : List ℕ}
    (hi : i < ⌊F05.peelingTime P * (h : ℝ)⌋₊) (hr : w i = some (.face c r))
    (hw : sizeWindow P a d r.length) : ¬ ringBad ε r.length r := by
  intro hbad
  apply hg
  refine ⟨⟨hb, ⟨⟨i, hi⟩, ?_⟩⟩, hs⟩
  simpa only [wordRead, hr, Option.getD_some] using (show faceTest (sizeWindow P a d)
    (ringBad ε) (.face c r) from ⟨hw, hbad⟩)

#print axioms records_surviving_box
end CriticalFK.P163
