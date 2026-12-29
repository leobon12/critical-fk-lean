import CriticalFK.P1598Item

/-! P1598: the weight of an entered step is bounded. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

/-- **An entered step.** -/
theorem entered_sum {h : ℕ → ℝ} {C : ℝ} (hC : 0 < C) (h0 : ∀ p, 0 < h p) (hf : ∀ p, S03.f p ≤ C * h p ∧ h p ≤ C * S03.f p) :
    ∃ D : ℝ, 0 < D ∧ ∀ s : ℕ, ∑' z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤
      ENNReal.ofReal D := by
  obtain ⟨B, hB, hr⟩ := f_ratio
  refine ⟨C ^ 2 * 2 + C ^ 2 * (B * 3 ^ 2), by positivity, fun s => ?_⟩
  have hratio : ∀ q p, h q / h p ≤ C ^ 2 * (S03.f q / S03.f p) := by
    intro q p
    have h1 := f_pos p
    have h2 := f_pos q
    rw [div_le_iff₀ (h0 p)]
    calc h q ≤ C * S03.f q := (hf q).2
      _ = C * (S03.f q / S03.f p) * S03.f p := by field_simp
      _ ≤ C * (S03.f q / S03.f p) * (C * h p) := by gcongr; exact (hf p).1
      _ = _ := by ring
  set F : F14.Step → ℝ≥0∞ := fun st => ENNReal.ofReal (C ^ 2) * (S08.peelStepMass ⟨s-2,0⟩ st + S08.peelStepMass ⟨0,s-2⟩ st) +
    ENNReal.ofReal (C ^ 2 * (B * 3 ^ 2)) * ENNReal.ofReal (S08.markedWeight st) with hF
  have hle : ∀ z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤ F z.1 * deco True z := by
    rintro ⟨st, D⟩
    split_ifs with hz
    · rw [deco, ite_eq_left trivial, mul_right_comm]
      refine mul_le_mul_left ?_ _
      unfold mark
      dsimp only
      have hc := P75.cStar_pos
      have hw : 0 ≤ S08.markedWeight st := by
        cases st with
        | bridge _ j => have := (f_pos j).le; simp only [S08.markedWeight]; positivity
        | face _ r => have := (f_pos r.sum).le; simp only [S08.markedWeight]; split_ifs <;> positivity
      cases st with
      | bridge sd j =>
        have hz : j + 4 ≤ s := hz
        have key : ENNReal.ofReal (S08.markedWeight (.bridge sd j) * S03.f (s - (j+2)) / S03.f s) ≤
            S08.peelStepMass ⟨s-2,0⟩ (.bridge sd j) + S08.peelStepMass ⟨0,s-2⟩ (.bridge sd j) := by
          cases sd with
          | left =>
            refine le_trans (le_of_eq ?_) le_self_add
            have h1 : S08.lengthStep ⟨s-2,0⟩ (.bridge .left j) = some ⟨s-2-j-2, 0⟩ := 
              ite_eq_left (show j + 2 ≤ s - 2 by omega)
            simp only [S08.peelStepMass, h1, S08.SideLengths.perimeter]
            rw [show s - 2 - j - 2 + 0 + 2 = s - (j+2) by omega, show s - 2 + 0 + 2 = s by omega]
          | right =>
            refine le_trans (le_of_eq ?_) le_add_self
            have h1 : S08.lengthStep ⟨0,s-2⟩ (.bridge .right j) = some ⟨0, s-2-j-2⟩ := 
              ite_eq_left (show j + 2 ≤ s - 2 by omega)
            simp only [S08.peelStepMass, h1, S08.SideLengths.perimeter]
            rw [show 0 + (s - 2 - j - 2) + 2 = s - (j+2) by omega, show 0 + (s - 2) + 2 = s by omega]
        refine le_trans ?_ le_self_add
        refine le_trans ?_ (mul_le_mul_right key _)
        rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ S08.markedWeight (.bridge sd j) * (C ^ 2 * (S03.f (s - (j+2)) / S03.f s)) :=
              mul_le_mul_of_nonneg_left (hratio _ _) hw
          _ = _ := by ring
      | face sd r =>
        have hz : 0 < r.length ∧ 2 ≤ s + r.length := hz
        refine le_trans ?_ le_add_self
        rw [mul_comm]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ((hratio _ _).trans ?_)) _
        gcongr
        rw [div_le_iff₀ (f_pos _)]
        refine hr 3 _ _ (by norm_num) ?_
        have : s + 1 ≤ 3 * (s + r.length - 2 + 1) := by omega
        exact_mod_cast this
    · exact zero_le
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  rw [item_sum F True]
  simp only [hF]
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_add, mark_total, mul_one,
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := C^2) (q := 2) (by positivity)]
  have h1 : ∀ b, ∑' st, S08.peelStepMass b st ≤ 1 := by
    intro b
    have := P160.peelStep_le_one P73.E3_3_of b
    rwa [S08.peelStepLaw, Measure.sum_apply _ .univ, show (∑' i, (S08.peelStepMass b i • Measure.dirac i) univ) =
      ∑' i, S08.peelStepMass b i from tsum_congr fun i => by simp] at this
  gcongr
  refine (add_le_add (h1 _) (h1 _)).trans (le_of_eq ?_)
  rw [one_add_one_eq_two]; simp

end CriticalFK.P1598
