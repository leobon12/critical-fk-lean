import CriticalFK.S08DefsRoutes

/-! Discrete part of the coalescing step: as long as one side is longer than the
requested height, the redirected word is the old word, seen with shifted side lengths. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

/-- Signed displacement of the side `a` in the first `m` steps. -/
def disp (w : PeelingSequence) (a : Side) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, if (sequenceMove w i).1 = a then (sequenceMove w i).2 else 0

lemma disp_succ (w : PeelingSequence) (a : Side) (m : ℕ) : disp w a (m + 1) =
    disp w a m + if (sequenceMove w m).1 = a then (sequenceMove w m).2 else 0 :=
  Finset.sum_range_succ _ _

lemma disp_congr {w w' : PeelingSequence} {m : ℕ} (h : ∀ i < m, w' i = w i) (a : Side) :
    disp w' a m = disp w a m := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have : sequenceMove w' i = sequenceMove w i := by
    unfold sequenceMove; rw [h i (Finset.mem_range.1 hi)]
  rw [this]

lemma get_set_self (b : SideLengths) (a : Side) (v : ℕ) : (b.set a v).get a = v := by
  cases a <;> rfl
lemma get_set_ne (b : SideLengths) {a c : Side} (h : a ≠ c) (v : ℕ) :
    (b.set a v).get c = b.get c := by
  cases a <;> cases c <;> first | rfl | exact absurd rfl h
lemma other_ne (a : Side) : a.other ≠ a := by cases a <;> decide
lemma eq_other {a c : Side} (h : c ≠ a) : c = a.other := by
  cases a <;> cases c <;> first | rfl | exact absurd rfl h
lemma ext_get {b c : SideLengths} (a : Side) (h : b.get a = c.get a)
    (h' : b.get a.other = c.get a.other) : b = c := by
  cases b; cases c; cases a <;> simp_all [SideLengths.get, Side.other]

lemma redirect_get (b : SideLengths) (a : Side) (h : ℕ) :
    (redirectStart b a h).get a = b.get a - h - 1 := by
  rw [redirectStart, get_set_ne _ (other_ne a), get_set_self]
lemma redirect_get_other (b : SideLengths) (a : Side) (h : ℕ) :
    (redirectStart b a h).get a.other = b.get a.other + h + 1 := by
  rw [redirectStart, get_set_self]

lemma step_get {d c : SideLengths} {s : Step} (h : lengthStep d s = some c) (a : Side) :
    (c.get a : ℤ) = d.get a + if s.side = a then s.increment else 0 := by
  cases s with
  | bridge t j =>
    simp only [lengthStep] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    by_cases hta : t = a
    · subst hta
      simp only [get_set_self, Step.side, Step.increment, ite_true]; omega
    · simp [get_set_ne _ hta, Step.side, hta]
  | face t runs =>
    simp only [lengthStep] at h
    split_ifs at h with hj
    obtain rfl := Option.some.inj h
    by_cases hta : t = a
    · subst hta
      simp only [get_set_self, Step.side, Step.increment, ite_true]; omega
    · simp [get_set_ne _ hta, Step.side, hta]

lemma before_succ (b : SideLengths) (w : PeelingSequence) (m : ℕ) :
    beforeLengths b w (m + 1) =
      (beforeLengths b w m).bind (fun d => (w m).bind (lengthStep d)) := by
  unfold beforeLengths
  rw [List.ofFn_succ_last, List.foldl_append]
  rfl

lemma before_get (b : SideLengths) (w : PeelingSequence) (a : Side) :
    ∀ (m : ℕ) (c : SideLengths), beforeLengths b w m = some c →
      (c.get a : ℤ) = b.get a + disp w a m := by
  intro m
  induction m with
  | zero =>
    intro c h
    obtain rfl : b = c := Option.some.inj h
    simp [disp]
  | succ m ih =>
    intro c h
    rw [before_succ, Option.bind_eq_some_iff] at h
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    have hm : sequenceMove w m = forgetStep s := by simp [sequenceMove, hs]
    rw [step_get h a, ih d hd, disp_succ, hm, add_assoc]
    rfl

/-- No crossing before index `K` if the side stays longer than `h` up to there. -/
lemma le_crossing {b : SideLengths} {w : PeelingSequence} {a : Side} {h K : ℕ}
    (H : ∀ m ≤ K, (h : ℤ) < b.get a + disp w a m) {i : ℕ}
    (hi : crossingIndex b w a h = some i) : K ≤ i := by
  unfold crossingIndex at hi
  split_ifs at hi with E
  obtain rfl := Option.some.inj hi
  obtain ⟨d, c, s, hd, hs, hl, hc⟩ := Nat.find_spec E
  by_contra hK
  have hb : beforeLengths b w (Nat.find E + 1) = some c := by
    rw [before_succ, hd, hs]; exact hl
  have h1 := before_get b w a _ c hb
  have h2 := H (Nat.find E + 1) (by omega)
  omega

lemma redirect_agree {b : SideLengths} {w : PeelingSequence} (child : PeelingSequence)
    {a : Side} {h K : ℕ} (H : ∀ m ≤ K, (h : ℤ) < b.get a + disp w a m) {j : ℕ} (hj : j < K) :
    redirectSequence b w child a h j = w j := by
  unfold redirectSequence
  cases hc : crossingIndex b w a h with
  | none => rfl
  | some i =>
    have := le_crossing H hc
    simp [show j < i by omega]

lemma step_redirect {d c : SideLengths} {s : Step} (hs : lengthStep d s = some c) {a : Side}
    {h : ℕ} (h1 : h < d.get a) (h2 : h < c.get a) :
    lengthStep (redirectStart d a h) s = some (redirectStart c a h) := by
  have key : ∀ e, lengthStep (redirectStart d a h) s = some e →
      lengthStep (redirectStart d a h) s = some (redirectStart c a h) := by
    intro e he
    rw [he]
    refine congrArg some (ext_get a ?_ ?_)
    · have x1 := step_get he a
      have x2 := step_get hs a
      rw [redirect_get] at x1 ⊢
      omega
    · have x1 := step_get he a.other
      have x2 := step_get hs a.other
      rw [redirect_get_other] at x1 ⊢
      omega
  have x2 := step_get hs a
  cases s with
  | bridge t j =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    have hj' : j + 2 ≤ (redirectStart d a h).get t := by
      by_cases hta : t = a
      · subst hta
        simp only [Step.side, Step.increment, ite_true] at x2
        rw [redirect_get]; omega
      · obtain rfl := eq_other hta
        rw [redirect_get_other]; omega
    exact key _ (by simp only [lengthStep]; rw [ite_eq_left hj'])
  | face t runs =>
    simp only [lengthStep] at hs
    split_ifs at hs with hj
    have hj' : 0 < runs.length ∧ 2 ≤ (redirectStart d a h).get t + runs.length := by
      refine ⟨hj.1, ?_⟩
      by_cases hta : t = a
      · subst hta
        simp only [Step.side, Step.increment, ite_true] at x2
        rw [redirect_get]; omega
      · obtain rfl := eq_other hta
        rw [redirect_get_other]; omega
    exact key _ (by simp only [lengthStep]; rw [ite_eq_left hj'])

lemma before_redirect {b : SideLengths} {w w' : PeelingSequence} {a : Side} {h : ℕ} :
    ∀ (m : ℕ) (d : SideLengths), (∀ i < m, w' i = w i) →
      (∀ i ≤ m, (h : ℤ) < b.get a + disp w a i) → beforeLengths b w m = some d →
      beforeLengths (redirectStart b a h) w' m = some (redirectStart d a h) := by
  intro m
  induction m with
  | zero =>
    intro d _ _ hd
    obtain rfl : b = d := Option.some.inj hd
    rfl
  | succ m ih =>
    intro c hw H hc
    have hc' := before_get b w a _ c hc
    rw [before_succ, Option.bind_eq_some_iff] at hc
    obtain ⟨d, hd, hc⟩ := hc
    obtain ⟨s, hs, hc⟩ := Option.bind_eq_some_iff.mp hc
    have hd' := before_get b w a _ d hd
    rw [before_succ, ih d (fun i hi => hw i (by omega)) (fun i hi => H i (by omega)) hd,
      hw m (by omega), hs]
    have h1 := H m (by omega)
    have h2 := H (m + 1) le_rfl
    exact step_redirect hc (by omega) (by omega)

/-! The scaled path. -/

lemma time_pos {P : ℝ} (hP : 1 < P) : 0 < F05.peelingTime P := by
  have := Real.log_pos hP
  have hP0 : 0 < P := by linarith
  unfold F05.peelingTime
  positivity

/-- Number of steps made up to time `t`. -/
def count (P : ℝ) (t : ℝ≥0) : ℕ := ⌊t / Real.toNNReal (1 / F05.peelingTime P)⌋₊

lemma count_mono (P : ℝ) : Monotone (count P) := fun _ _ h =>
  Nat.floor_mono (div_le_div_of_nonneg_right h (zero_le))

lemma count_surj {P : ℝ} (hP : 1 < P) {t : ℝ≥0} {m : ℕ} (hm : m ≤ count P t) :
    ∃ s ≤ t, count P s = m := by
  have h0 : 0 < Real.toNNReal (1 / F05.peelingTime P) :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr (time_pos hP))
  refine ⟨m * Real.toNNReal (1 / F05.peelingTime P), ?_, ?_⟩
  · exact (le_div_iff₀ h0).1 ((Nat.le_floor_iff (zero_le)).1 hm)
  · unfold count
    rw [mul_div_cancel_right₀ _ h0.ne', Nat.floor_natCast]

lemma lt_count {P : ℝ} (hP : 1 < P) {t : ℝ≥0} {i : ℕ} (hi : stepTime P i < t) :
    i < count P t := by
  have hp := time_pos hP
  have h0 : 0 < Real.toNNReal (1 / F05.peelingTime P) :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr hp)
  refine Nat.succ_le_iff.1 ((Nat.le_floor_iff (zero_le)).2 ((le_div_iff₀ h0).2 ?_))
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), mul_one_div]
  unfold stepTime at hi
  push_cast
  exact hi.le

lemma path_eval {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : PeelingSequence) (t : ℝ≥0)
    (a : Side) : S07.coordinate (continuumSide a) (vectorEval (sequencePath P b w) t) =
      ((b.get a : ℝ) + (disp w a (count P t) : ℤ)) / P := by
  have h0 : 0 < Real.toNNReal (1 / F05.peelingTime P) :=
    Real.toNNReal_pos.mpr (one_div_pos.mpr (time_pos hP))
  have hs : ∀ m, S07.coordinate (continuumSide a)
      (∑ i ∈ Finset.range m, rawVector (sequenceMove w i)) = (disp w a m : ℤ) := by
    intro m
    induction m with
    | zero => cases a <;> simp [disp, S07.coordinate, continuumSide]
    | succ m ih =>
      rw [Finset.sum_range_succ, disp_succ, Int.cast_add, ← ih]
      rcases hm : sequenceMove w m with ⟨t, k⟩
      cases a <;> cases t <;> simp [S07.coordinate, continuumSide, rawVector]
  unfold vectorEval sequencePath rawSequencePath GMCTilings.stepPath
  rw [dite_eq_left h0]
  simp only [GMCTilings.stepFun]
  rw [add_div, ← hs (count P t)]
  cases a <;> simp [S07.coordinate, continuumSide, count, SideLengths.get]

lemma dist_le_sides {x y : ℝ × ℝ} {r : ℝ} (a : Side)
    (h1 : |S07.coordinate (continuumSide a) x - S07.coordinate (continuumSide a) y| ≤ r)
    (h2 : |S07.coordinate (continuumSide a.other) x -
      S07.coordinate (continuumSide a.other) y| ≤ r) : dist x y ≤ r := by
  rw [Prod.dist_eq]
  cases a
  · exact max_le h1 h2
  · exact max_le h2 h1

lemma side_le_dist (a : S07.Side) (x y : ℝ × ℝ) :
    |S07.coordinate a x - S07.coordinate a y| ≤ dist x y := by
  rw [Prod.dist_eq]
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

/-- Up to the last safe step the redirected path is a small translate of the old one. -/
lemma path_redirect {P : ℝ} (hP : 1 < P) {b : SideLengths} {w w' : PeelingSequence} {a : Side}
    {h : ℕ} (hb : h < b.get a) {t : ℝ≥0} (hw : ∀ i < count P t, w' i = w i) :
    dist (vectorEval (sequencePath P (redirectStart b a h) w') t)
      (vectorEval (sequencePath P b w) t) ≤ ((h : ℝ) + 1) / P := by
  have hP0 : 0 < P := by linarith
  refine dist_le_sides a ?_ ?_
  · rw [path_eval hP, path_eval hP, disp_congr hw, redirect_get, ← sub_div, abs_div,
      abs_of_pos hP0]
    gcongr
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
  · rw [path_eval hP, path_eval hP, disp_congr hw, redirect_get_other, ← sub_div, abs_div,
      abs_of_pos hP0]
    gcongr
    push_cast
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]

end CriticalFK.P165
