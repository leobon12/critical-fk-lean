import CriticalFK.P1755Step
import CriticalFK.P1062Clock

/-! P1755: the score of a whole word of the peeling. Its mean is at most the mean score of a step times the mean length; a word
with score below 1 has only balanced rings, and all its detached disks are not much longer than the start. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1755
open F14 S08

def total (s N A : ℝ) (w : List Step) : ℝ≥0∞ := (w.map (score s N A)).sum

/-- One step at the time `i`. -/
theorem at_time {φ : Step → ℝ≥0∞} {ρ : ℝ≥0∞} (h : ∀ c, (∑' x, peelStepMass c x * φ x) ≤ ρ) (b : SideLengths) (i : ℕ) :
    (∑' x, peelingSequenceLaw b {s | s i = some x} * φ x) ≤
      ρ * peelingSequenceLaw b {s | i ≤ (S48.stopWord s).length} := by
  have := P163.countable_step
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have h1 : ∀ x, peelingSequenceLaw b {s | s i = some x} ≤
      ∑' a : Fin i → Step, match runLengths b (List.ofFn a) with
        | none => 0 | some c => peelWordMass b (List.ofFn a) * peelStepMass c x := by
    intro x
    refine le_trans (b := ∑' a : Fin i → Step, peelingSequenceLaw b
      {s | (∀ j : Fin i, s j = some (a j)) ∧ ∃ y, s i = some y ∧ y = x}) ?_ (le_of_eq (tsum_congr fun a => ?_))
    · refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
      filter_upwards [(P488.sequence_spec b).2.1] with s hs h2
      have H : ∀ j : Fin i, ∃ a, s j = some a := fun j => Option.ne_none_iff_exists'.1 fun h4 => by
        have h2' : s i = some x := h2
        rw [hs j i j.2.le h4] at h2'; cases h2'
      choose a ha using H
      exact mem_iUnion.2 ⟨a, ha, x, h2, rfl⟩
    · rw [P488.snoc_law]
      cases runLengths b (List.ofFn a) with
      | none => rfl
      | some c => simp only; congr 1; exact (tsum_eq_single x (by intro y hy; simp [hy])).trans (by simp)
  have h2 : (∑' a : Fin i → Step, peelWordMass b (List.ofFn a)) ≤
      peelingSequenceLaw b {s | i ≤ (S48.stopWord s).length} := by
    have e : ∀ a : Fin i → Step, peelWordMass b (List.ofFn a) = peelingSequenceLaw b {s | ∀ j : Fin i, s j = some (a j)} :=
      fun a => ((P488.sequence_spec b).2.2 i a).symm
    simp_rw [e]
    rw [← measure_iUnion]
    · refine measure_mono_ae ?_
      filter_upwards [P483.stops b] with s hs h3
      obtain ⟨a, ha⟩ := mem_iUnion.1 h3
      by_contra hc
      have h4 := P488.stopWord_iff.1 ⟨rfl, hs⟩ (S48.stopWord s).length le_rfl
      rw [ha ⟨_, not_le.1 hc⟩] at h4
      simp at h4
    · intro a a' haa
      refine Set.disjoint_left.2 fun s h2 h3 => haa (funext fun j => ?_)
      exact Option.some.inj ((h2 j).symm.trans (h3 j))
    · intro a
      have : {s : PeelingSequence | ∀ j : Fin i, s j = some (a j)} = ⋂ j : Fin i, {s | s j = some (a j)} := by ext; simp
      rw [this]; exact .iInter fun j => hN _ _
  calc _ ≤ ∑' x, ∑' a : Fin i → Step, (match runLengths b (List.ofFn a) with
        | none => 0 | some c => peelWordMass b (List.ofFn a) * peelStepMass c x) * φ x := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (h1 x) _
    _ = ∑' a : Fin i → Step, ∑' x, (match runLengths b (List.ofFn a) with
        | none => 0 | some c => peelWordMass b (List.ofFn a) * peelStepMass c x) * φ x := ENNReal.tsum_comm
    _ ≤ ∑' a : Fin i → Step, ρ * peelWordMass b (List.ofFn a) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        cases runLengths b (List.ofFn a) with
        | none => simp
        | some c =>
          simp only [mul_assoc]
          rw [ENNReal.tsum_mul_left, mul_comm]
          exact mul_le_mul_left (h c) _
    _ ≤ _ := by rw [ENNReal.tsum_mul_left]; exact mul_le_mul_right h2 _

theorem list_sum_le (φ : Step → ℝ≥0∞) (w : List Step) :
    (w.map φ).sum ≤ ∑' i : ℕ, ∑' x, if w[i]? = some x then φ x else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons, List.sum_cons, tsum_eq_zero_add' ENNReal.summable]
    refine add_le_add (le_of_eq ?_) (ih.trans (le_of_eq ?_))
    · rw [tsum_eq_single a]
      · simp
      · intro x hx; simp [hx.symm]
    · simp

/-- **The mean score of a word.** -/
theorem word_mean {s N A : ℝ} {ρ : ℝ≥0∞} (h : ∀ c, (∑' x, peelStepMass c x * score s N A x) ≤ ρ) (b : SideLengths) :
    (∫⁻ q, total s N A (S48.stopWord q) ∂peelingSequenceLaw b) ≤
      ρ * ((∫⁻ q, ((S48.stopWord q).length : ℝ≥0∞) ∂peelingSequenceLaw b) + 1) := by
  have := P163.countable_step
  have hN : ∀ n (o : Option Step), MeasurableSet {s : PeelingSequence | s n = o} := fun n o =>
    measurable_pi_apply n (measurableSet_singleton _)
  have hL : ∀ m : ℕ, MeasurableSet {q : PeelingSequence | m ≤ (S48.stopWord q).length} := fun m =>
    P488.measurable_stopWord (MeasurableSet.of_discrete (s := {w : List Step | m ≤ w.length}))
  have e : ∀ q : PeelingSequence, ((S48.stopWord q).length : ℝ≥0∞) + 1 =
      ∑' m : ℕ, {q : PeelingSequence | m ≤ (S48.stopWord q).length}.indicator (fun _ => (1 : ℝ≥0∞)) q := by
    intro q
    rw [tsum_eq_sum (s := Finset.range ((S48.stopWord q).length + 1))]
    · rw [Finset.sum_congr rfl fun m hm => indicator_of_mem (show q ∈ {q : PeelingSequence | m ≤ (S48.stopWord q).length}
        from Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) _]
      simp
    · intro m hm
      exact indicator_of_notMem (s := {q : PeelingSequence | m ≤ (S48.stopWord q).length})
        (fun h => hm (Finset.mem_range.2 (Nat.lt_succ_iff.2 h))) _
  have e2 : (∫⁻ q, ((S48.stopWord q).length : ℝ≥0∞) ∂peelingSequenceLaw b) + 1 =
      ∑' m : ℕ, peelingSequenceLaw b {q | m ≤ (S48.stopWord q).length} := by
    have : (∫⁻ q, ((S48.stopWord q).length : ℝ≥0∞) ∂peelingSequenceLaw b) + 1 =
        ∫⁻ q, ((S48.stopWord q).length : ℝ≥0∞) + 1 ∂peelingSequenceLaw b := by
      rw [lintegral_add_right _ measurable_const]; simp
    rw [this]
    simp_rw [e]
    rw [lintegral_tsum fun m => (measurable_const.indicator (hL m)).aemeasurable]
    exact tsum_congr fun m => by rw [lintegral_indicator_const (hL m), one_mul]
  rw [e2, ← ENNReal.tsum_mul_left]
  have h3 : ∀ q : PeelingSequence, total s N A (S48.stopWord q) ≤
      ∑' i : ℕ, ∑' x, {q : PeelingSequence | q i = some x}.indicator (fun _ => score s N A x) q := fun q => by
    refine (list_sum_le _ _).trans (ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun x => ?_)
    split_ifs with h4
    · rw [indicator_of_mem (show q ∈ {q : PeelingSequence | q i = some x} from P488.stopWord_get h4)]
    · exact zero_le
  refine (lintegral_mono h3).trans ?_
  rw [lintegral_tsum fun i => (Measurable.tsum fun x => measurable_const.indicator (hN i _)).aemeasurable]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_tsum fun x => (measurable_const.indicator (hN i _)).aemeasurable]
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (at_time h b i)
  rw [lintegral_indicator_const (hN i _), mul_comm]

/-- Total outer length of the rings of a word. -/
def outer : Step → ℕ
  | .bridge _ _ => 0
  | .face _ r => r.length

theorem outer_le {s N A : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (hN : 0 < N) {w : List Step} (h : total s N A w < 1) :
    ENNReal.ofReal (((w.map outer).sum : ℝ) / N) ≤ total s N A w := by
  induction w with
  | nil => simp
  | cons a w ih =>
    unfold total at h ih ⊢
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have h1 := ih (le_add_self.trans_lt h)
    rw [Nat.cast_add]
    rw [add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ h1
    cases a with
    | bridge a j => simp [outer]
    | face a r =>
      have h2 : ENNReal.ofReal (((r.length : ℝ) / N) ^ s) < 1 := (le_self_add.trans le_self_add).trans_lt h
      rw [ENNReal.ofReal_lt_one] at h2
      have h3 : (r.length : ℝ) / N ≤ 1 := by
        by_contra hc
        exact absurd (Real.one_le_rpow (not_le.1 hc).le hs0.le) (not_le.2 h2)
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
      change (r.length : ℝ) / N ≤ _
      rcases eq_or_lt_of_le (show 0 ≤ (r.length : ℝ) / N by positivity) with h0 | h0
      · rw [← h0]; positivity
      · calc (r.length : ℝ) / N = ((r.length : ℝ) / N) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge h0 h3 hs

theorem ring_ok {s N A : ℝ} (hs0 : 0 < s) (hN : 0 < N) {w : List Step} (h : total s N A w < 1) {a r}
    (hm : Step.face a r ∈ w) : ¬ Off A r := by
  intro ho
  have h1 : score s N A (.face a r) ≤ total s N A w := List.single_le_sum (by simp) _ (List.mem_map_of_mem hm)
  have h2 := h1.trans_lt h
  by_cases hr : (r.length : ℝ) ≤ N
  · simp only [score, hr, ho, and_self, ite_true] at h2
    exact absurd (le_add_self.trans_lt h2) (lt_irrefl _)
  · have h3 : ENNReal.ofReal (((r.length : ℝ) / N) ^ s) < 1 := le_self_add.trans_lt h2
    rw [ENNReal.ofReal_lt_one] at h3
    exact absurd (Real.one_le_rpow ((one_le_div hN).2 (not_le.1 hr).le) hs0.le) (not_le.2 h3)

theorem step_perimeter {b c : SideLengths} {a : Step} (h : lengthStep b a = some c) :
    c.perimeter ≤ b.perimeter + outer a := by
  cases a with
  | bridge s j =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    cases s <;> simp [SideLengths.set, SideLengths.get, SideLengths.perimeter] <;> omega
  | face s r =>
    simp only [lengthStep] at h
    split_ifs at h with h1
    obtain rfl := Option.some.inj h
    cases s <;> simp [SideLengths.set, SideLengths.get, SideLengths.perimeter, outer] <;> omega

/-- Detached disks of a word with balanced rings. -/
theorem child_le {A : ℝ} (hA : 0 ≤ A) {w : List Step} {b : SideLengths} (hv : (runLengths b w).isSome)
    (h : ∀ a r, Step.face a r ∈ w → ¬ Off A r) (a : Step) (ha : a ∈ w) :
    (a.child : ℝ) ≤ b.perimeter + ((w.map outer).sum : ℕ) + A := by
  induction w generalizing b with
  | nil => simp at ha
  | cons x w ih =>
    unfold runLengths at hv
    cases hc : lengthStep b x with
    | none => simp [hc] at hv
    | some c =>
      rw [hc, Option.bind_some] at hv
      have h1 : (c.perimeter : ℝ) ≤ b.perimeter + outer x := by exact_mod_cast step_perimeter hc
      simp only [List.map_cons, List.sum_cons]
      push_cast
      rcases List.mem_cons.1 ha with rfl | ha
      · have h0 : (0 : ℝ) ≤ ((w.map outer).sum : ℕ) := Nat.cast_nonneg _
        cases a with
        | bridge s j =>
          simp only [lengthStep] at hc
          split_ifs at hc with h2
          have h3 : j ≤ b.perimeter := by cases s <;> simp [SideLengths.get, SideLengths.perimeter] at h2 ⊢ <;> omega
          have h4 : (j : ℝ) ≤ b.perimeter := by exact_mod_cast h3
          simp only [Step.child, outer]; push_cast at h0 ⊢; linarith
        | face s r =>
          have h2 := (abs_le.1 (not_lt.1 (h s r (by simp)))).2
          have h3 : (0 : ℝ) ≤ b.perimeter := Nat.cast_nonneg _
          simp only [Step.child, outer]; push_cast at h0 h2 ⊢; linarith
      · have := ih hv (fun a r hm => h a r (List.mem_cons_of_mem _ hm)) ha
        push_cast at this
        linarith

/-- Words which are impossible, or have a large or an unbalanced ring. -/
def Poor (s N A : ℝ) (b : SideLengths) : Set (List Step) := {w | ¬ (runLengths b w).isSome ∨ 1 ≤ total s N A w}

/-- **A poor word is unlikely.** -/
theorem poor_le {s : ℝ} (h1 : s < 1) : ∃ C : ℝ, 0 < C ∧ ∀ N A : ℝ, 1 ≤ N → 0 < A → A ≤ 3 / 4 * N →
    ∀ b, peelingSequenceLaw b {q | S48.stopWord q ∈ Poor s N A b} ≤
      ENNReal.ofReal (C * b.perimeter * (N ^ (-s) + (N + 1) ^ 2 * Real.exp (-(A ^ 2 / (12 * N))))) := by
  have := P163.countable_step
  obtain ⟨C₁, hC₁, k1⟩ := step_score h1
  obtain ⟨C₂, hC₂, k2⟩ := P1062.Gap9_of
  set D := C₂ * (Real.pi ^ 2 / 2 / Real.log 2) + 1 with hD
  have hl := Real.log_pos one_lt_two
  have hD0 : 0 < D := by positivity
  refine ⟨C₁ * D, by positivity, fun N A hN hA hAN b => ?_⟩
  set X := N ^ (-s) + (N + 1) ^ 2 * Real.exp (-(A ^ 2 / (12 * N))) with hX
  have hX0 : 0 ≤ X := by positivity
  have hb : (2 : ℝ) ≤ b.perimeter := by unfold SideLengths.perimeter; push_cast; linarith [Nat.cast_nonneg (α := ℝ) b.left, Nat.cast_nonneg (α := ℝ) b.right]
  have h2 : (∫⁻ q, ((S48.stopWord q).length : ℝ≥0∞) ∂peelingSequenceLaw b) + 1 ≤ ENNReal.ofReal (D * b.perimeter) := by
    have e : ENNReal.ofReal 1 = 1 := ENNReal.ofReal_one
    refine (add_le_add (k2 b) e.ge).trans ?_
    have h3 : F05.peelingTime b.perimeter ≤ Real.pi ^ 2 / 2 / Real.log 2 * b.perimeter := by
      unfold F05.peelingTime
      calc _ ≤ Real.pi ^ 2 / 2 * (b.perimeter : ℝ) / Real.log 2 := by
            gcongr
        _ = _ := by ring
    have h4 : 0 ≤ F05.peelingTime b.perimeter := by
      unfold F05.peelingTime
      have := Real.log_nonneg (show (1 : ℝ) ≤ b.perimeter by linarith)
      positivity
    rw [← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := mul_le_mul_of_nonneg_left h3 hC₂.le
    rw [hD, add_mul, one_mul, mul_assoc]
    linarith
  have hm : Measurable fun q => total s N A (S48.stopWord q) :=
    (Measurable.of_discrete (f := total s N A)).comp P488.measurable_stopWord
  refine (measure_mono_ae (t := {q | 1 ≤ total s N A (S48.stopWord q)}) ?_).trans ?_
  · filter_upwards [P163.valid_cylinders P488.sequences b] with q hq hp
    rcases hp with hp | hp
    · refine absurd ?_ hp
      have h3 := hq (S48.stopWord q).length (fun i => (S48.stopWord q)[i.1]) fun i => P488.stopWord_get (by simp)
      rwa [List.ofFn_getElem] at h3
    · exact hp
  · have h3 := mul_meas_ge_le_lintegral₀ (μ := peelingSequenceLaw b) hm.aemeasurable 1
    rw [one_mul] at h3
    refine h3.trans ((word_mean (k1 N A hN hA hAN) b).trans ((mul_le_mul_right h2 _).trans ?_))
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- What a word which is not poor says. -/
theorem rich {s N A : ℝ} (hs0 : 0 < s) (hs : s ≤ 1) (hN : 0 < N) (hA : 0 ≤ A) {b : SideLengths} {w : List Step} (h : w ∉ Poor s N A b) :
    (∀ a r, Step.face a r ∈ w → ¬ Off A r) ∧ ∀ a ∈ w, (a.child : ℝ) ≤ b.perimeter + N + A := by
  unfold Poor at h
  simp only [mem_ofPred_eq, not_or, not_not, not_le] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : ∀ a r, Step.face a r ∈ w → ¬ Off A r := fun a r => ring_ok hs0 hN h2
  refine ⟨h3, fun a ha => (child_le hA h1 h3 a ha).trans ?_⟩
  have h4 := (outer_le hs0 hs hN h2).trans_lt h2
  rw [ENNReal.ofReal_lt_one, div_lt_one hN] at h4
  linarith

end CriticalFK.P1755
#print axioms CriticalFK.P1755.poor_le
#print axioms CriticalFK.P1755.rich
