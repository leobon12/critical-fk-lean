import CriticalFK.P264Stay
import CriticalFK.P264Local
import CriticalFK.P264Chain
import CriticalFK.P33Paper

/-! The mass of a completed switch of duration `d` is `O(1/(d² log d))`. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264

lemma compSet_eq (a : F14.Side) {d : ℕ} (hd : 0 < d) :
    compSet a d = (fun w i => P34.sideStep a (w i)) ⁻¹' switchAt d := by
  ext w
  simp only [compSet, switchAt, mem_ofPred_eq, mem_preimage, hd, true_and, P34.coord_eq]
  refine and_congr ?_ (forall₂_congr fun k _ => Int.cast_nonneg_iff)
  exact_mod_cast Iff.rfl

lemma log_div_le {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) / k ≤ Real.log (1 + x / k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := one_add_mul_le_pow (a := x / k) (by have : 0 ≤ x / k := by positivity
                                                 linarith) k
  rw [mul_div_cancel₀ _ hk0.ne'] at h1
  rw [div_le_iff₀ hk0, mul_comm, ← Real.log_pow]
  exact Real.log_le_log (by linarith) h1

theorem single_side (h : P33.LogTail P33.rawWeight) (hr : S03.E3_3) (a : F14.Side) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1 ≤ d →
      (S09.rawCriticalWordLaw d (compSet a d)).toReal ≤ C / ((d : ℝ) ^ 2 * Real.log (d + 1)) := by
  obtain ⟨p, hp, -⟩ := P34.exists_stepPMF hr a
  obtain ⟨C₁, hC₁, H1⟩ := local_word h
  have hloc (n : ℕ) (hn : 1 ≤ n) (x : ℤ) : (F05.wordMeasure p n {w | ∑ i, w i = x}).toReal ≤
      C₁ / (n * Real.log (n + 1)) := by
    rw [← P34.word_map hr a hp, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete]
    exact H1 a n hn x
  have hl2 : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  obtain ⟨C₂, hC₂, H2⟩ := stay_product p (C₀ := 2 * C₁) (by positivity) fun k => by
    refine (hloc (k + 1) (by omega) 0).trans ?_
    push_cast
    have h1 : 1 / 2 ≤ Real.log ((k : ℝ) + 1 + 1) :=
      hl2.trans (Real.log_le_log (by norm_num) (by
        have : (0 : ℝ) ≤ k := by positivity
        linarith))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < C₁ * ((k : ℝ) + 1) := by positivity
    nlinarith
  refine ⟨45 * C₁ * C₂ + 8, by positivity, fun d hd => ?_⟩
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos (by linarith)
  have hprob : IsProbabilityMeasure (S09.rawCriticalWordLaw d) := by
    have := P161.rawMove_probability hr
    unfold S09.rawCriticalWordLaw S08.rawWordLaw; infer_instance
  rcases lt_or_ge d 3 with h3 | h3
  · refine (toReal_le_one _ _).trans ?_
    rw [one_le_div (by positivity)]
    have h4 : (d : ℝ) ≤ 2 := by exact_mod_cast (by omega : d ≤ 2)
    have h5 : Real.log ((d : ℝ) + 1) ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d + 1); linarith
    have h6 : (d : ℝ) ^ 2 * Real.log (d + 1) ≤ 2 ^ 2 * 2 := by gcongr
    have : 0 < 45 * C₁ * C₂ := by positivity
    linarith
  obtain ⟨m, r, hm, hr1, e, hm5, hr3⟩ : ∃ m r : ℕ, 1 ≤ m ∧ 1 ≤ r ∧ d = m + (r + m) ∧
      d ≤ 5 * m ∧ d ≤ 3 * r := ⟨d / 3, d - 2 * (d / 3), by omega, by omega, by omega, by omega, by omega⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hm5' : (d : ℝ) ≤ 5 * m := by exact_mod_cast hm5
  have hr3' : (d : ℝ) ≤ 3 * r := by exact_mod_cast hr3
  let K : ℝ := C₁ / (r * Real.log (r + 1))
  have hlr : 0 < Real.log ((r : ℝ) + 1) := Real.log_pos (by linarith)
  have h4 : S09.rawCriticalWordLaw d (compSet a d) ≤ ENNReal.ofReal K *
      F05.wordMeasure (refl p) m (stay m) * F05.wordMeasure p m (stay m) := by
    rw [compSet_eq a (by omega), ← Measure.map_apply (measurable_of_countable _)
      MeasurableSet.of_discrete, P34.word_map hr a hp, e]
    refine three_pieces p r m (fun x => ?_) (by omega)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 (hloc r hr1 x)
  have h5 := ENNReal.toReal_mono (by finiteness) h4
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc,
    mul_comm (F05.wordMeasure (refl p) m (stay m)).toReal] at h5
  refine h5.trans ((mul_le_mul_of_nonneg_left (H2 m hm) (by positivity)).trans ?_)
  have h6 : K ≤ 9 * C₁ / (d * Real.log (d + 1)) := by
    have h7 := log_div_le (k := 3) (by norm_num) (x := d) (by linarith)
    have h8 : Real.log (1 + (d : ℝ) / (3 : ℕ)) ≤ Real.log (r + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h9 : Real.log ((d : ℝ) + 1) ≤ 3 * Real.log (r + 1) := by
      have := h7.trans h8
      rw [div_le_iff₀ (by norm_num), add_comm] at this
      push_cast at this; linarith
    simp only [K]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ C₁ * ((3 * r) * (3 * Real.log (r + 1))) := by gcongr
      _ = _ := by ring
  have h7 : C₂ / m ≤ 5 * C₂ / d := by
    rw [div_le_div_iff₀ hm0 (by linarith)]; nlinarith
  calc _ ≤ 9 * C₁ / (d * Real.log (d + 1)) * (5 * C₂ / d) := by gcongr
    _ = 45 * C₁ * C₂ / ((d : ℝ) ^ 2 * Real.log (d + 1)) := by field_simp; ring
    _ ≤ _ := by gcongr; linarith

theorem single_mass (h : P33.LogTail P33.rawWeight) (hr : S03.E3_3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : F14.Side) (d : ℕ), 1 ≤ d → S09.rawCriticalWordLaw d (compSet a d) ≤
      ENNReal.ofReal (C / ((d : ℝ) ^ 2 * Real.log (d + 1))) := by
  obtain ⟨C₁, h1, H1⟩ := single_side h hr .left
  obtain ⟨C₂, h2, H2⟩ := single_side h hr .right
  refine ⟨C₁ + C₂, by positivity, fun a d hd => ?_⟩
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos (by linarith)
  have hprob : IsProbabilityMeasure (S09.rawCriticalWordLaw d) := by
    have := P161.rawMove_probability hr
    unfold S09.rawCriticalWordLaw S08.rawWordLaw; infer_instance
  refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_
  cases a
  · exact (H1 d hd).trans (by gcongr; linarith)
  · exact (H2 d hd).trans (by gcongr; linarith)

end CriticalFK.P264
