import CriticalFK.S08StatementsRoutes

/-! Discrete side lengths read off the scaled raw path, and first crossing data. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P164
open S08 F14

lemma peelingTime_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  have hP0 : 0 < P := by linarith
  unfold F05.peelingTime
  positivity

def mesh (P : ℝ) : ℝ≥0 := Real.toNNReal (1 / F05.peelingTime P)

lemma mesh_pos {P : ℝ} (hP : 1 < P) : 0 < mesh P :=
  Real.toNNReal_pos.mpr (one_div_pos.mpr (peelingTime_pos hP))

lemma mesh_le_stepTime {P : ℝ} (hP : 1 < P) (i : ℕ) :
    ((i * mesh P : ℝ≥0) : ℝ) ≤ stepTime P i := by
  have hp := peelingTime_pos hP
  rw [NNReal.coe_mul, NNReal.coe_natCast, mesh, Real.coe_toNNReal _ (by positivity), mul_one_div,
    stepTime]
  gcongr
  linarith

lemma path_eval {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) (m : ℕ) :
    vectorEval (sequencePath P b w) (m * mesh P) =
      ((b.left : ℝ) / P + (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)).1 / P,
        (b.right : ℝ) / P + (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)).2 / P) := by
  have h0 := mesh_pos hP
  have hfl : ⌊(m * mesh P) / mesh P⌋₊ = m := by
    rw [mul_div_cancel_right₀ _ h0.ne', Nat.floor_natCast]
  unfold vectorEval sequencePath rawSequencePath GMCTilings.stepPath
  change 0 < Real.toNNReal (1 / F05.peelingTime P) at h0
  rw [dite_eq_left h0]
  simp only [GMCTilings.stepFun]
  change ⌊(m * mesh P) / Real.toNNReal (1 / F05.peelingTime P)⌋₊ = m at hfl
  rw [hfl]
  simp

lemma lengthStep_eval {d c : SideLengths} {s : Step} (h : lengthStep d s = some c) :
    (c.left : ℝ) = d.left + (rawVector (forgetStep s)).1 ∧
      (c.right : ℝ) = d.right + (rawVector (forgetStep s)).2 := by
  cases s with
  | bridge a j =>
    simp only [lengthStep] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    cases a <;>
    · simp only [SideLengths.get] at hj
      simp only [SideLengths.set, SideLengths.get, rawVector, forgetStep, Step.side, Step.increment]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      constructor <;> ring
  | face a runs =>
    simp only [lengthStep] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    cases a <;>
    · simp only [SideLengths.get] at hj
      simp only [SideLengths.set, SideLengths.get, rawVector, forgetStep, Step.side, Step.increment]
      rw [Nat.cast_sub hj.2]
      push_cast
      constructor <;> ring

lemma beforeLengths_succ (b : SideLengths) (w : PeelingSequence) (m : ℕ) :
    beforeLengths b w (m + 1) =
      (beforeLengths b w m).bind (fun d => (w m).bind (lengthStep d)) := by
  unfold beforeLengths
  rw [List.ofFn_succ_last, List.foldl_append]
  rfl

lemma before_eval (b : SideLengths) (w : PeelingSequence) : ∀ (m : ℕ) (c : SideLengths),
    beforeLengths b w m = some c →
      (c.left : ℝ) = b.left + (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)).1 ∧
      (c.right : ℝ) = b.right + (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)).2 := by
  intro m
  induction m with
  | zero =>
    intro c h
    obtain rfl : b = c := Option.some.inj h
    simp
  | succ m ih =>
    intro c h
    rw [beforeLengths_succ, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h1, h2⟩ := ih d hd
    obtain ⟨h3, h4⟩ := lengthStep_eval h
    have hm : sequenceMove w m = forgetStep s := by simp [sequenceMove, hs]
    rw [Finset.sum_range_succ, hm, Prod.fst_add, Prod.snd_add, h3, h4, h1, h2]
    constructor <;> ring

lemma before_path {P : ℝ} (hP : 1 < P) {b : SideLengths} {w : PeelingSequence} {m : ℕ}
    {c : SideLengths} (h : beforeLengths b w m = some c) (a : Side) :
    S07.coordinate (continuumSide a) (vectorEval (sequencePath P b w) (m * mesh P)) =
      (c.get a : ℝ) / P := by
  obtain ⟨h1, h2⟩ := before_eval b w m c h
  rw [path_eval hP]
  cases a
  · change _ = (c.left : ℝ) / P
    rw [h1, add_div]; rfl
  · change _ = (c.right : ℝ) / P
    rw [h2, add_div]; rfl

lemma coordinate_dist (a : S07.Side) (p q : ℝ × ℝ) :
    |S07.coordinate a p - S07.coordinate a q| ≤ dist p q := by
  rw [Prod.dist_eq]
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- The crossing index is the first index with a small length after the step. -/
lemma fork_eq {b : SideLengths} {w : PeelingSequence} {a : Side} {h i j : ℕ} {c : SideLengths}
    (hc : beforeLengths b w i = some c) (hw : w i = some (.bridge a j))
    (h1 : j + 2 ≤ c.get a) (h2 : c.get a - j < h) (h3 : h < c.get a)
    (hfirst : ∀ m < i, ∀ d, beforeLengths b w (m + 1) = some d → h < d.get a) :
    forkData b w a h = some (i, (c.set a (c.get a - h - 1)).set a.other (h - (c.get a - j) - 1),
      .bridge a.other (c.perimeter - j - 2)) := by
  have hcross : crossingIndex b w a h = some i := by
    have H : ∃ i, ∃ before after step, beforeLengths b w i = some before ∧
        w i = some step ∧ lengthStep before step = some after ∧ after.get a ≤ h := by
      refine ⟨i, c, c.set a (c.get a - j - 2), _, hc, hw, ite_eq_left h1, ?_⟩
      cases a <;> simp only [SideLengths.get, SideLengths.set] at * <;> omega
    unfold crossingIndex
    rw [dite_eq_left H, Option.some.injEq, Nat.find_eq_iff]
    refine ⟨⟨c, c.set a (c.get a - j - 2), _, hc, hw, ite_eq_left h1, ?_⟩, ?_⟩
    · cases a <;> simp only [SideLengths.get, SideLengths.set] at * <;> omega
    · rintro m hm ⟨before, after, step, hb, hs, hl, hle⟩
      have := hfirst m hm after (by rw [beforeLengths_succ, hb, hs]; exact hl)
      omega
  simp [forkData, hcross, hc, hw, forkLengths, h1, h2, h3]

end CriticalFK.P164
