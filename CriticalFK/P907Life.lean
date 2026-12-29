import CriticalFK.P658Contracts
import CriticalFK.P483Words
import CriticalFK.P483Tail
import CriticalFK.P488Words
import CriticalFK.P162Clock

/-! P907: after a step at which the side sum is small few steps are left: `FiniteLifetime` for the remaining word (Markov). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P907
open F14 S08 P483

/-- Mass of the words with exactly `n` steps: the probability that there are at least `n` steps. -/
theorem length_mass (b : SideLengths) (n : ℕ) :
    (∑' w : List Step, if w.length = n then peelWordMass b w else 0) ≤ peelingSequenceLaw b {s | n ≤ (S48.stopWord s).length} := by
  have := P163.countable_step
  let A : List Step → Set PeelingSequence := fun w => {s | w.length = n ∧ ∀ i : Fin w.length, s i = some (w.get i)}
  have hA : ∀ w, MeasurableSet (A w) := fun w => by
    have e : A w = {_s | w.length = n} ∩ ⋂ i : Fin w.length, {s : PeelingSequence | s i = some (w.get i)} := by ext s; simp [A]
    rw [e]
    exact (MeasurableSet.const _).inter (.iInter fun i => measurable_pi_apply (i : ℕ) (measurableSet_singleton _))
  have hd : Pairwise (Function.onFun Disjoint A) := by
    intro w w' hne
    refine Set.disjoint_left.2 fun s h1 h2 => hne ?_
    refine List.ext_getElem (h1.1.trans h2.1.symm) fun i hi hi' => ?_
    exact Option.some.inj ((h1.2 ⟨i, hi⟩).symm.trans (h2.2 ⟨i, hi'⟩))
  calc _ = ∑' w, peelingSequenceLaw b (A w) := by
        refine tsum_congr fun w => ?_
        by_cases hw : w.length = n
        · have h1 := (sequence_spec b).2.2 w.length w.get
          rw [List.ofFn_get] at h1
          rw [ite_eq_left hw, ← h1]
          congr 1; ext s; exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
        · rw [ite_eq_right hw]
          exact (measure_mono_null (t := ∅) (fun s hs => hw hs.1) measure_empty).symm
    _ = peelingSequenceLaw b (⋃ w, A w) := (measure_iUnion hd hA).symm
    _ ≤ _ := by
        refine measure_mono_ae ?_
        filter_upwards [sequence_word b] with s hs h
        obtain ⟨w, hw, h1⟩ := mem_iUnion.1 h
        change n ≤ (S48.stopWord s).length
        by_contra hc
        have h2 := h1 ⟨(S48.stopWord s).length, by omega⟩
        have h3 : S48.asSequence (S48.stopWord s) (S48.stopWord s).length = none := by simp [S48.asSequence]
        rw [congrFun hs _] at h3
        exact Option.some_ne_none _ (h2.symm.trans h3)

/-- The side sum after `J` steps is at most `m`, and `R` steps follow. -/
def Long (m : ℝ) : ℕ → ℕ → SideLengths → List Step → Prop
  | 0, R, c, w => (c.perimeter : ℝ) ≤ m ∧ w.length = R
  | _ + 1, _, _, [] => False
  | J + 1, R, c, a :: w => ∃ c', lengthStep c a = some c' ∧ Long m J R c' w

theorem long_sum {m : ℝ} {R : ℕ} {r : ℝ≥0∞} (h : ∀ c : SideLengths, (c.perimeter : ℝ) ≤ m →
    (∑' w : List Step, if w.length = R then peelWordMass c w else 0) ≤ r) :
    ∀ J b, (∑' w, if Long m J R b w then peelWordMass b w else 0) ≤ r := by
  intro J
  induction J with
  | zero =>
    intro b
    by_cases hb : (b.perimeter : ℝ) ≤ m
    · simpa only [Long, hb, true_and] using h b hb
    · simp [Long, hb]
  | succ J ih =>
    intro b
    rw [P161.tsum_list_cons _ (by simp [Long])]
    have h1 : ∀ a, (∑' w, if Long m (J + 1) R b (a :: w) then peelWordMass b (a :: w) else 0) =
        match lengthStep b a with
        | none => 0
        | some c => peelStepMass b a * ∑' w, if Long m J R c w then peelWordMass c w else 0 := by
      intro a
      cases hs : lengthStep b a with
      | none => simp [Long, hs]
      | some c =>
        simp only [Long, hs, Option.some.injEq, exists_eq_left', mass_cons]
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun w => by split_ifs <;> simp
    simp_rw [h1]
    change next b (fun c => ∑' w, if Long m J R c w then peelWordMass c w else 0) ≤ r
    refine (next_mono (K := fun _ => r * 1) fun c => (ih c).trans (mul_one r).ge).trans ?_
    rw [next_mul b (fun _ => 1) r]
    exact (mul_le_mul_right (next_one_le b) r).trans (mul_one r).le

theorem long_of {m : ℝ} {R : ℕ} : ∀ (J : ℕ) (b c : SideLengths) (w : List Step), runLengths b (w.take J) = some c → (c.perimeter : ℝ) ≤ m →
    J + R ≤ w.length → Long m J R b (w.take (J + R))
  | 0, b, c, w, h, hc, hl => by
    obtain rfl : b = c := by simpa [runLengths] using h
    exact ⟨hc, by simp; omega⟩
  | J + 1, b, c, [], h, hc, hl => by simp at hl
  | J + 1, b, c, a :: w, h, hc, hl => by
    simp only [List.take_succ_cons, runLengths] at h
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    rw [show J + 1 + R = (J + R) + 1 by omega, List.take_succ_cons]
    exact ⟨d, h1, long_of J d c w h2 hc (by simp at hl; omega)⟩

/-- Small side sum after `J` steps, and `R` more steps. -/
def Lasts (m : ℝ) (J R : ℕ) (q : SideLengths × List Step) : Prop :=
  ∃ c, runLengths q.1 (q.2.take J) = some c ∧ (c.perimeter : ℝ) ≤ m ∧ J + R ≤ q.2.length

theorem lasts_le {C : ℝ} (hC : 0 < C) (H : ∀ b : SideLengths, (∫⁻ s, ((S48.stopWord s).length : ℝ≥0∞) ∂peelingSequenceLaw b) ≤
      ENNReal.ofReal (C * F05.peelingTime b.perimeter)) {m t : ℝ} {R : ℕ} (hR : 0 < R)
    (ht : ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ m → F05.peelingTime p ≤ t) (J k : ℕ) :
    S48.wordLaw k {q | Lasts m J R q} ≤ ENNReal.ofReal (C * t / R) := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  refine P488.wordLaw_le (fun b => ?_) k
  refine le_trans (measure_mono ?_) ((prefix_le b (Long m J R b)).trans (long_sum (fun c hc => ?_) J b))
  · rintro s ⟨c, h1, h2, h3⟩
    refine ⟨(S48.stopWord s).take (J + R), long_of J b c _ h1 h2 h3, fun i a hi => stopWord_get ?_⟩
    rw [List.getElem?_take] at hi
    split_ifs at hi with h
    exact hi
  · refine (length_mass c R).trans ?_
    have h1 : Measurable fun s : PeelingSequence => ((S48.stopWord s).length : ℝ≥0∞) := by
      have := P163.countable_step
      exact (Measurable.of_discrete (f := fun w : List Step => (w.length : ℝ≥0∞))).comp measurable_stopWord
    have h2 := mul_meas_ge_le_lintegral₀ (μ := peelingSequenceLaw c) h1.aemeasurable (R : ℝ≥0∞)
    have e : {s : PeelingSequence | (R : ℝ≥0∞) ≤ ((S48.stopWord s).length : ℝ≥0∞)} = {s | R ≤ (S48.stopWord s).length} := by
      ext s; simp
    rw [e] at h2
    have h3 : (2 : ℕ) ≤ c.perimeter := by simp only [SideLengths.perimeter]; omega
    have h4 := (h2.trans (H c)).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (ht _ h3 hc) hC.le))
    rw [ENNReal.ofReal_div_of_pos hR', ENNReal.ofReal_natCast]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp))).2 ?_
    rw [mul_comm]; exact h4

/-- The clock at small perimeters. -/
theorem clock_small {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k : ℕ in atTop, ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ δ * k →
    F05.peelingTime p ≤ 2 * δ * F05.peelingTime k := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) := (isLittleO_log_rpow_atTop (by norm_num)).tendsto_div_nhds_zero
  have h2 : 0 < 2 * δ * Real.log 2 := by have := Real.log_pos one_lt_two; positivity
  have h3 := (h1.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds h2)
  filter_upwards [h3, eventually_ge_atTop 4] with k hk hk4 p hp hpk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hp0 : (0 : ℝ) < p := by linarith
  have hlk := Real.log_pos hk1
  have hlp := Real.log_pos hp1
  have hl2 := Real.log_pos one_lt_two
  have hsq : (k : ℝ) ^ (1 / 2 : ℝ) = √k := (Real.sqrt_eq_rpow _).symm
  simp only [Function.comp, hsq] at hk
  have hs0 : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  rw [div_lt_iff₀ hs0] at hk
  suffices h : (p : ℝ) / Real.log p ≤ 2 * δ * (k / Real.log k) by
    have h5 : (0 : ℝ) ≤ Real.pi ^ 2 / 2 := by positivity
    have h6 := mul_le_mul_of_nonneg_left h h5
    unfold F05.peelingTime
    calc Real.pi ^ 2 / 2 * p / Real.log p = Real.pi ^ 2 / 2 * (p / Real.log p) := by ring
      _ ≤ _ := h6
      _ = _ := by ring
  rw [← mul_div_assoc, div_le_div_iff₀ hlp hlk]
  rcases le_total (√(k : ℝ)) p with hc | hc
  · have h4 : Real.log k / 2 ≤ Real.log p := by rw [← Real.log_sqrt hk0.le]; exact Real.log_le_log hs0 hc
    calc (p : ℝ) * Real.log k ≤ δ * k * Real.log k := by gcongr
      _ = 2 * δ * k * (Real.log k / 2) := by ring
      _ ≤ _ := by gcongr
  · have h4 : Real.log 2 ≤ Real.log p := Real.log_le_log two_pos (by exact_mod_cast hp)
    calc (p : ℝ) * Real.log k ≤ √k * (2 * δ * Real.log 2 * √k) := by gcongr
      _ = 2 * δ * (√k * √k) * Real.log 2 := by ring
      _ = 2 * δ * k * Real.log 2 := by rw [Real.mul_self_sqrt hk0.le]
      _ ≤ _ := by gcongr

end CriticalFK.P907
#print axioms CriticalFK.P907.lasts_le
#print axioms CriticalFK.P907.clock_small
