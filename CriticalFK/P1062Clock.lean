import CriticalFK.P1062Side
import CriticalFK.P483Words
import CriticalFK.P658Plan

/-! P1062: the expected length of the peeling word is at most a constant times the peeling clock.
The Lyapunov function is `18 / (p f p)`; bounded perimeters are paid by the truncated clock of P483. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P1062
open F10 F14 S08 P161 P483

lemma next_add (b : SideLengths) (U V : SideLengths → ℝ≥0∞) :
    next b (fun c => U c + V c) = next b U + next b V := by
  unfold next
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun s => ?_
  cases lengthStep b s with
  | none => simp
  | some c => simp only; ring

/-- Large perimeters. -/
theorem large_step : ∃ S₀ : ℕ, ∀ b : SideLengths, S₀ ≤ b.perimeter →
    1 + next b (fun c => 18 * lift inv c) ≤ 18 * lift inv b := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  obtain ⟨S₀, h⟩ := eventually_atTop.1 (loss_inv.and weight_uniform)
  refine ⟨S₀, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := h _ hb
  obtain ⟨s1, s2, h3⟩ := h1 (b.get .left) (b.get .right) rfl
  have hup := h2.1 _ le_rfl
  have hf := f_pos recursion b.perimeter
  have hp : (2 : ℝ) ≤ b.perimeter := by exact_mod_cast perimeter_two b
  have n1 : 0 ≤ ∑' i, term inv b.perimeter (b.get .left) i := tsum_nonneg (term_nonneg hw inv_nonneg _ _)
  have n2 : 0 ≤ ∑' i, term inv b.perimeter (b.get .right) i := tsum_nonneg (term_nonneg hw inv_nonneg _ _)
  set S := b.perimeter
  set l := L S / (16 * (S : ℝ) ^ 2) with hl
  have hn : next b (lift inv) ≤ ENNReal.ofReal ((1 / S - l) * (1 / S03.f S)) := by
    refine (next_lift_le inv_nonneg b).trans ?_
    rw [tsum_side, ← ENNReal.ofReal_tsum_of_nonneg (term_nonneg hw inv_nonneg _ _) s1,
      ← ENNReal.ofReal_tsum_of_nonneg (term_nonneg hw inv_nonneg _ _) s2, ← add_mul,
      ← ENNReal.ofReal_add n1 n2, ← ENNReal.ofReal_mul (add_nonneg n1 n2)]
    gcongr
  have hone : 1 ≤ 18 * (l * (1 / S03.f S)) := by
    have e : 18 * (l * (1 / S03.f S)) = 9 / 8 * L S / (S03.f S * (S : ℝ) ^ 2) := by rw [hl]; field_simp; ring
    rw [e]; exact (one_le_div (by positivity)).2 hup
  have e18 : (18 : ℝ≥0∞) = ENNReal.ofReal 18 := by norm_num
  rw [next_mul]
  calc 1 + 18 * next b (lift inv)
      ≤ ENNReal.ofReal (18 * (l * (1 / S03.f S))) +
          ENNReal.ofReal 18 * ENNReal.ofReal ((1 / S - l) * (1 / S03.f S)) := by
        rw [e18]
        refine add_le_add ?_ (by gcongr)
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hone
    _ = 18 * lift inv b := by
        have : 0 ≤ 1 / (S : ℝ) - l := (add_nonneg n1 n2).trans h3
        rw [e18, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith) (by positivity), lift,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; unfold inv; ring

lemma lift_upper : ∃ D : ℝ, 0 < D ∧ ∀ b : SideLengths,
    lift inv b ≤ ENNReal.ofReal (D * (b.perimeter / Real.log b.perimeter)) := by
  obtain ⟨C₁, C₂, hw⟩ := exists_weights
  have h1 := hw.c1
  refine ⟨4 / C₁, by positivity, fun b => ENNReal.ofReal_le_ofReal ?_⟩
  have hf := f_pos recursion b.perimeter
  have hp : (2 : ℝ) ≤ b.perimeter := by exact_mod_cast perimeter_two b
  have hl : 0 < Real.log b.perimeter := Real.log_pos (by linarith)
  set p : ℝ := (b.perimeter : ℝ)
  have h2 : C₁ * Real.log p / (4 * p ^ 2) ≤ S03.f b.perimeter := by
    refine le_trans ?_ (hw.low _)
    have h3 : Real.log p ≤ Real.log (p + 2) := Real.log_le_log (by linarith) (by linarith)
    have h4 : (p + 1) ^ 2 ≤ 4 * p ^ 2 := by nlinarith
    exact div_le_div₀ (by have := hl.le.trans h3; positivity) (by gcongr) (by positivity) h4
  unfold inv
  calc 1 / p / S03.f b.perimeter ≤ 1 / p / (C₁ * Real.log p / (4 * p ^ 2)) := by gcongr
    _ = _ := by field_simp

/-- **A clock of the right order.** -/
theorem sharp_clock : ∃ (C : ℝ) (W : SideLengths → ℝ≥0∞), 0 < C ∧ (∀ b, 1 + next b W ≤ W b) ∧
    ∀ b, W b ≤ ENNReal.ofReal (C * F05.peelingTime b.perimeter) := by
  obtain ⟨S₀, hbig⟩ := large_step
  obtain ⟨D, hD, hup⟩ := lift_upper
  obtain ⟨W₀, hfin, hW₀⟩ := exists_clock
  obtain ⟨c, C, Q, hc, hC, hQ, hQl, hQu⟩ := exists_square
  have hlog : ∀ b : SideLengths, 1 ≤ (b.perimeter : ℝ) / Real.log b.perimeter ∧
      (b.perimeter : ℝ) / Real.log b.perimeter ≤ 2 * (b.perimeter : ℝ) ^ 2 := fun b => by
    have hp : (2 : ℝ) ≤ b.perimeter := by exact_mod_cast perimeter_two b
    have h1 : 1 / 2 ≤ Real.log b.perimeter := by
      have := Real.log_le_log (by norm_num) hp
      linarith [Real.log_two_gt_d9]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < b.perimeter by linarith)
    refine ⟨(one_le_div (by linarith)).2 (by linarith), ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (b.perimeter : ℝ) ^ 2 by positivity)]
  -- the first function at bounded perimeters
  set B : ℝ≥0∞ := ENNReal.ofReal (2 * D / c) * ENNReal.ofReal (C * (S₀ : ℝ) ^ 2) with hB
  have hsmall : ∀ b : SideLengths, b.perimeter < S₀ → next b (lift inv) ≤ B := fun b hb => by
    have h1 : ∀ d, lift inv d ≤ ENNReal.ofReal (2 * D / c) * Q d := fun d => by
      refine (hup d).trans (le_trans ?_ (mul_le_mul_right (hQl d) _))
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc D * ((d.perimeter : ℝ) / Real.log d.perimeter) ≤ D * (2 * (d.perimeter : ℝ) ^ 2) := by
            gcongr; exact (hlog d).2
        _ = _ := by field_simp
    refine (next_mono h1).trans ?_
    rw [next_mul, hB]
    refine mul_le_mul_right ((hQ b).trans ((hQu b).trans (ENNReal.ofReal_le_ofReal ?_))) _
    gcongr
  -- the truncated clock
  set N : ℝ≥0∞ := ∑ l ∈ Finset.range S₀, ∑ r ∈ Finset.range S₀, W₀ ⟨l, r⟩ with hN
  have hNf : N ≠ ⊤ := ENNReal.sum_ne_top.2 fun l _ => ENNReal.sum_ne_top.2 fun r _ => hfin _
  have hle : ∀ b : SideLengths, b.perimeter < S₀ → W₀ b ≤ N := fun b hb => by
    unfold SideLengths.perimeter at hb
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ r ∈ Finset.range S₀, W₀ ⟨l, r⟩)
      (fun _ _ => zero_le) (Finset.mem_range.2 (show b.left < S₀ by omega)))
    exact Finset.single_le_sum (f := fun r => W₀ ⟨b.left, r⟩) (fun _ _ => zero_le)
      (Finset.mem_range.2 (show b.right < S₀ by omega))
  set V : SideLengths → ℝ≥0∞ := fun b => min (W₀ b) N with hV
  have hV0 : ∀ b, next b V ≤ next b W₀ := fun b => next_mono fun _ => min_le_left _ _
  have hVN : ∀ b, next b V ≤ N := fun b => by
    have h1 := next_mul b (fun _ => 1) N
    simp only [mul_one] at h1
    refine (next_mono fun _ => min_le_right _ _).trans ?_
    rw [h1]
    exact (mul_le_mul_right (next_one_le b) _).trans (mul_one _).le
  have hV1 : ∀ b, next b V ≤ V b := fun b =>
    le_min ((hV0 b).trans (le_add_self.trans (hW₀ b))) (hVN b)
  have hV2 : ∀ b : SideLengths, b.perimeter < S₀ → 1 + next b V ≤ V b := fun b hb => by
    rw [hV]; simp only
    rw [min_eq_left (hle b hb)]
    exact (add_le_add le_rfl (hV0 b)).trans (hW₀ b)
  set M : ℝ≥0∞ := 1 + 18 * B with hM
  have hMf : M ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by norm_num) ?_⟩
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hMN : M * N ≠ ⊤ := ENNReal.mul_ne_top hMf hNf
  refine ⟨18 * D + (M * N).toReal, fun b => 18 * lift inv b + M * V b, by positivity, fun b => ?_, fun b => ?_⟩
  · rw [next_add b (fun c => 18 * lift inv c) (fun c => M * V c), next_mul b V M]
    rcases lt_or_ge b.perimeter S₀ with hb | hb
    · calc 1 + (next b (fun c => 18 * lift inv c) + M * next b V) ≤ 1 + (18 * B + M * next b V) := by
            rw [next_mul]; gcongr; exact hsmall b hb
        _ = M * (1 + next b V) := by rw [mul_add, mul_one, ← add_assoc]
        _ ≤ M * V b := by gcongr; exact hV2 b hb
        _ ≤ _ := le_add_self
    · rw [← add_assoc]
      exact add_le_add (hbig b hb) (mul_le_mul_right (hV1 b) M)
  · obtain ⟨h1, -⟩ := hlog b
    have hq : 0 ≤ (b.perimeter : ℝ) / Real.log b.perimeter := by linarith
    have ht : (b.perimeter : ℝ) / Real.log b.perimeter ≤ F05.peelingTime b.perimeter := by
      have e : F05.peelingTime b.perimeter = Real.pi ^ 2 / 2 * ((b.perimeter : ℝ) / Real.log b.perimeter) := by
        unfold F05.peelingTime; ring
      rw [e]
      have : 1 ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have hm : 0 ≤ (M * N).toReal := ENNReal.toReal_nonneg
    calc 18 * lift inv b + M * V b
        ≤ ENNReal.ofReal 18 * ENNReal.ofReal (D * (b.perimeter / Real.log b.perimeter)) +
            ENNReal.ofReal (M * N).toReal := by
          rw [ENNReal.ofReal_toReal hMN, show ENNReal.ofReal 18 = 18 by norm_num]
          gcongr
          · exact hup b
          · exact min_le_right _ _
      _ = ENNReal.ofReal (18 * (D * (b.perimeter / Real.log b.perimeter)) + (M * N).toReal) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) hm]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 18 * (D * (b.perimeter / Real.log b.perimeter)) + (M * N).toReal
              ≤ (18 * D + (M * N).toReal) * (b.perimeter / Real.log b.perimeter) := by nlinarith
            _ ≤ _ := by gcongr

/-- The mean length of the word is at most any clock. -/
theorem length_le {W : SideLengths → ℝ≥0∞} (hW : ∀ b, 1 + next b W ≤ W b) (b : SideLengths) :
    (∫⁻ s, ((S48.stopWord s).length : ℝ≥0∞) ∂peelingSequenceLaw b) ≤ W b := by
  have := P163.countable_step
  have hm : ∀ m : ℕ, MeasurableSet {s : PeelingSequence | m < (S48.stopWord s).length} := fun m =>
    measurable_stopWord (MeasurableSet.of_discrete (s := {w : List Step | m < w.length}))
  have e : ∀ s : PeelingSequence, ((S48.stopWord s).length : ℝ≥0∞) =
      ∑' m : ℕ, {s : PeelingSequence | m < (S48.stopWord s).length}.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    intro s
    rw [tsum_eq_sum (s := Finset.range (S48.stopWord s).length)]
    · rw [Finset.sum_congr rfl fun m hm => indicator_of_mem (show s ∈ {s : PeelingSequence | m < (S48.stopWord s).length}
        from Finset.mem_range.1 hm) _]
      simp
    · intro m hm
      exact indicator_of_notMem (s := {s : PeelingSequence | m < (S48.stopWord s).length})
        (fun h => hm (Finset.mem_range.2 h)) _
  simp_rw [e]
  rw [lintegral_tsum fun m => (measurable_const.indicator (hm m)).aemeasurable]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  refine le_trans (Finset.sum_le_sum fun m _ => ?_) (steps_le hW n b)
  rw [lintegral_indicator_const (hm m), one_mul]
  refine (measure_mono fun s hs => ?_).trans ((prefix_le b fun w => w.length = m).trans
    (le_of_eq (tsum_congr fun w => by by_cases h : w.length = m <;> simp [h])))
  refine ⟨(S48.stopWord s).take m, by simpa using le_of_lt hs, fun i a hi => stopWord_get ?_⟩
  rw [List.getElem?_take] at hi
  split_ifs at hi with h
  exact hi

/-- **The expected finite lifetime.** -/
theorem Gap9_of : CriticalFK.P658.Gap9 := by
  obtain ⟨C, W, hC, h1, h2⟩ := sharp_clock
  exact ⟨C, hC, fun b => (length_le h1 b).trans (h2 b)⟩

end CriticalFK.P1062
#print axioms CriticalFK.P1062.Gap9_of
