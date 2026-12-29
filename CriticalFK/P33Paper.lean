import CriticalFK.P33Ends
import CriticalFK.P33Witness
import CriticalFK.P162Tails
import CriticalFK.S08StatementsPeeling
import CriticalFK.S12StatementsAnalysis
import CriticalFK.S12StatementsBridges
import CriticalFK.S20StatementsDiscrete

/-! The walk of the paper belongs to the class, and the statements of the
paper which follow. The inputs from Section 3 and (5.1) are named hypotheses. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.P33

/-- The weight of one side in (5.1). -/
abbrev rawWeight : ℤ → ℝ := S08.sideWeight S03.cStar S03.f S03.gTilde

lemma cStar_nonneg : 0 ≤ S03.cStar := by
  unfold S03.cStar F03.cStar; positivity

lemma rawWeight_nonneg (hd : S03.U3_criticalDisk) (d : ℤ) : 0 ≤ rawWeight d := by
  have h0 := cStar_nonneg
  unfold rawWeight S08.sideWeight
  split_ifs
  · exact mul_nonneg (by positivity) (hd.1 _).2.2.le
  · have : 0 ≤ S03.gTilde (d + 2).toNat := by
      unfold S03.gTilde S03.g
      exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
    positivity

lemma log_shift (k : ℕ) : Real.log ((k : ℝ) + 4) / ((k : ℝ) + 3) ^ 2 ≤ 2 * ell (k + 3) := by
  unfold ell
  push_cast
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h0 : (0 : ℝ) ≤ k := by positivity
  calc _ ≤ Real.log (((k : ℝ) + 3) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = _ := by rw [Real.log_pow]; norm_num

/-- One term of the truncated mean. -/
lemma drift_term (hd : S03.U3_criticalDisk) {C C₂ : ℝ} (hC : 0 < C) (hC₂ : 0 < C₂)
    (hb : ∀ i j : ℕ, 1 ≤ i → |(j : ℝ) - i| ≤ (i : ℝ) / 2 →
      |S03.f j / S03.f i - 1| ≤ C * |(j : ℝ) - i| / i)
    (hf : ∀ p : ℕ, S03.f p ≤ C₂ * Real.log (p + 2) / (p + 1 : ℝ) ^ 2) {k : ℕ} (hk : 6 ≤ k) :
    |(k : ℝ) * (rawWeight k - rawWeight (-(k : ℤ)))| ≤
      ((k + 2 : ℕ) : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)| + 8 * C * C₂ * ell (k + 3) := by
  have hk' : (6 : ℝ) ≤ k := by exact_mod_cast hk
  have e1 : rawWeight k = S03.gTilde (k + 2) / 16 := by
    unfold rawWeight S08.sideWeight
    rw [ite_eq_right (by omega : ¬ (k : ℤ) ≤ -2), P162.cStar_inv_sq,
      show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    ring
  have e2 : rawWeight (-(k : ℤ)) = S03.f (k - 2) / 8 := by
    unfold rawWeight S08.sideWeight
    rw [ite_eq_left (by omega : -(k : ℤ) ≤ -2), P162.cStar_inv_sq,
      show -(-(k : ℤ)) - 2 = ((k - 2 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    ring
  have fp := (hd.1 (k + 2)).2.2
  have c1 : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have b1 := hb (k + 2) (k - 2) (by omega) (by
    rw [c1]; push_cast
    rw [show (k : ℝ) - 2 - (k + 2) = -4 by ring, abs_neg, abs_of_pos (by norm_num)]
    linarith)
  have e3 : |((k - 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ)| = 4 := by
    rw [c1]; push_cast
    rw [show (k : ℝ) - 2 - (k + 2) = -4 by ring, abs_neg, abs_of_pos (by norm_num)]
  rw [e3] at b1
  have b2 : |S03.f (k - 2) - S03.f (k + 2)| ≤ C * 4 / ((k + 2 : ℕ) : ℝ) * S03.f (k + 2) := by
    have : S03.f (k - 2) - S03.f (k + 2) = (S03.f (k - 2) / S03.f (k + 2) - 1) * S03.f (k + 2) := by
      field_simp
    rw [this, abs_mul, abs_of_pos fp]
    exact mul_le_mul_of_nonneg_right b1 fp.le
  have b3 : S03.f (k + 2) ≤ C₂ * (2 * ell (k + 3)) := by
    refine (hf (k + 2)).trans ?_
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (log_shift k)) hC₂.le
    push_cast; ring_nf
  have b4 : (k : ℝ) * |S03.f (k - 2) - S03.f (k + 2)| ≤ 8 * C * C₂ * ell (k + 3) := by
    calc (k : ℝ) * |S03.f (k - 2) - S03.f (k + 2)| ≤
          ((k + 2 : ℕ) : ℝ) * (C * 4 / ((k + 2 : ℕ) : ℝ) * S03.f (k + 2)) := by
            gcongr; omega
      _ = C * 4 * S03.f (k + 2) := by field_simp
      _ ≤ C * 4 * (C₂ * (2 * ell (k + 3))) := by gcongr
      _ = _ := by ring
  have b5 : |(k : ℝ) * (rawWeight k - rawWeight (-(k : ℤ)))| ≤ (k : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)| +
      (k : ℝ) * |S03.f (k - 2) - S03.f (k + 2)| := by
    rw [e1, e2, abs_mul, Nat.abs_cast, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e4 : S03.gTilde (k + 2) / 16 - S03.f (k - 2) / 8 =
        (1 / 16) * (S03.gTilde (k + 2) - 2 * S03.f (k + 2)) -
          (1 / 8) * (S03.f (k - 2) - S03.f (k + 2)) := by ring
    rw [e4]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    linarith [abs_nonneg (S03.gTilde (k + 2) - 2 * S03.f (k + 2)),
      abs_nonneg (S03.f (k - 2) - S03.f (k + 2))]
  have b6 : (k : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)| ≤
      ((k + 2 : ℕ) : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)| := by
    gcongr; omega
  linarith
/-- The bounded symmetric truncated mean, from the smoothness of the disk weights. -/
lemma raw_drift (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) :
    ∃ C : ℝ, ∀ K : ℕ, |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * rawWeight d| ≤ C := by
  obtain ⟨C, hC, hb⟩ := hs.2.2.2
  obtain ⟨C₁, C₂, _, hC₂, hf⟩ := hd.2.2.1
  let r : ℕ → ℝ := fun k => (k : ℝ) * (rawWeight k - rawWeight (-(k : ℤ)))
  have g1 : Summable (fun k : ℕ => ((k + 2 : ℕ) : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)|) :=
    (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ) * |S03.gTilde i - 2 * S03.f i|) 2).2 hs.2.1
  have g2 : Summable (fun k : ℕ => 8 * C * C₂ * ell (k + 3)) :=
    ((summable_nat_add_iff (f := ell) 3).2 Witness.summable_ell).mul_left _
  have h0 : ∀ᶠ k : ℕ in atTop, ‖r k‖ ≤
      ((k + 2 : ℕ) : ℝ) * |S03.gTilde (k + 2) - 2 * S03.f (k + 2)| + 8 * C * C₂ * ell (k + 3) := by
    filter_upwards [eventually_ge_atTop 6] with k hk
    exact drift_term hd hC hC₂ hb (fun p => (hf p).2) hk
  have hr0 : Summable r := Summable.of_norm_bounded_eventually_nat (g1.add g2) h0
  have hr : Summable (fun k => ‖r k‖) := hr0.norm
  refine ⟨∑' k, ‖r k‖, fun K => ?_⟩
  rw [← sum_signed K]
  exact (norm_sum_le (Finset.range (K + 1)) r).trans
    (hr.sum_le_tsum _ fun k _ => norm_nonneg _)

/-- The walk of the paper belongs to the class. -/
theorem raw_logTail (hd : S03.U3_criticalDisk) (hs : S03.U3_smooth) (h5 : S08.E5_1) :
    LogTail rawWeight := by
  have hn := rawWeight_nonneg hd
  refine ⟨hn, ?_, P162.side_tails hd hs true, P162.side_tails hd hs false, raw_drift hd hs⟩
  have ht : ∑' d : ℤ, ENNReal.ofReal (rawWeight d) = 1 / 2 := h5.2.2.2.1
  have hS : Summable rawWeight := by
    have := ENNReal.summable_toReal (f := fun d : ℤ => ENNReal.ofReal (rawWeight d))
      (by rw [ht]; norm_num)
    exact this.congr fun d => ENNReal.toReal_ofReal (hn d)
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hS] at ht
  have h1 : ∑' d : ℤ, rawWeight d = 1 / 2 := by
    have := congrArg ENNReal.toReal ht
    rwa [ENNReal.toReal_ofReal (tsum_nonneg hn), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] at this
  rw [← h1]; exact hS.hasSum

lemma endpointLaw_eq (n : ℕ) (z : S12.IntegerEndpoint) :
    (S12.endpointLaw n {z}).toReal = endMass rawWeight n z := by
  unfold S12.endpointLaw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]; rfl

/-- Lemma 7.8, end points. -/
theorem L7_8_endpoints_of (h : LogTail rawWeight) : S12.L7_8_endpoints := by
  constructor
  · intro a A ha hA K _ ε hε
    obtain ⟨P₀, H⟩ := joint_local_limit_time h ha hA hε
    exact ⟨P₀, fun P hP h1 t ht z _ => by rw [endpointLaw_eq]; exact H P hP h1 t ht z⟩
  · intro a A ha hA K hK
    obtain ⟨c, P₁, hc, G⟩ := joint_mass_ge h (half_pos ha) (by linarith : a / 2 < A + 1) hK
    obtain ⟨P₂, D⟩ := eventually_duration (η := min (a / 2) 1) (by positivity)
    refine ⟨max P₁ P₂, fun P hP h1 t ht z hz => ?_⟩
    have hd := abs_le.1 (D P ((le_max_right _ _).trans hP) h1 t (ha.le.trans ht.1))
    have m1 := min_le_left (a / 2) 1
    have m2 := min_le_right (a / 2) 1
    have h3 := G P ((le_max_left _ _).trans hP) h1 (S12.stepCount P t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ z hz
    have h4 : 0 < endMass rawWeight (S12.stepCount P t) z :=
      (show 0 < c / P ^ 2 by positivity).trans_le h3
    rw [← endpointLaw_eq] at h4
    exact (ENNReal.toReal_pos_iff.1 h4).1

/-- Lemma 7.8, tightness at the ends. -/
theorem L7_8_tightness_of (h : LogTail rawWeight) : S12.L7_8_tightness := by
  intro a A ε η ha hA hε hη K hK
  obtain ⟨δ, P₀, h1, h2, H⟩ := bridge_end_oscillation h ha hA hε hη hK
  exact ⟨δ, P₀, h1, h2, fun P hP hP1 t ht z hz => (H P hP hP1 t ht z hz).2⟩

lemma integerHeight_iff {n : ℕ} (v : Fin n → S08.RawMove) (z : Fin 2 → ℤ) :
    (∀ a, S20.integerHeight v n a = z a) ↔ S12.integerEndpoint v = (z 0, z 1) := by
  have e1 : (S12.integerEndpoint v).1 = S20.integerHeight v n 0 := by
    unfold S12.integerEndpoint S20.integerHeight
    rw [Prod.fst_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases v i with ⟨s, d⟩; cases s <;> simp
  have e2 : (S12.integerEndpoint v).2 = S20.integerHeight v n 1 := by
    unfold S12.integerEndpoint S20.integerHeight
    rw [Prod.snd_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases v i with ⟨s, d⟩; cases s <;> simp
  rw [Prod.ext_iff, Fin.forall_fin_two, e1, e2]

/-- The upper mass of p. 183. -/
theorem rawJointUpperMass_of (h : LogTail rawWeight) : S20.RawJointUpperMass := by
  intro lam Λ hl _
  obtain ⟨C, r₀, hC, hr, H⟩ := joint_mass_le_clock h hl
  refine ⟨C, r₀, hC, hr, fun r hr' => ?_⟩
  intro P n hn _ z
  have h1 := H r hr' n hn (z 0, z 1)
  have e : {v : Fin n → S08.RawMove | ∀ a, S20.integerHeight v n a = z a} =
      {v | S12.integerEndpoint v = (z 0, z 1)} := by
    ext v; exact integerHeight_iff v z
  change wordLaw rawWeight n _ ≤ _
  rw [e, ← ofReal_endMass h]
  exact ENNReal.ofReal_le_ofReal h1

end CriticalFK.P33
