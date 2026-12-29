import CriticalFK.P76RealBilinear

noncomputable section
open scoped ENNReal BigOperators

namespace CriticalFK.P76

lemma enormMass_eq {f : ℕ → ℝ} (hf : Summable (fun p => ‖f p‖)) :
    (∑' p, ‖f p‖ₑ) = ENNReal.ofReal (∑' p, ‖f p‖) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hf]
  simp only [ofReal_norm]

theorem real_fixed_enormMass_le {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ}
    (hzero : f 0 = 1) (hstep : ∀ p, f (p+1) = t*realBilinear f f p) :
    (∑' p, ‖f p‖ₑ) ≤ 1+(ENNReal.ofReal t/4)*((∑' p, ‖f p‖ₑ)*(∑' p, ‖f p‖ₑ)) := by
  rw [← parameterStep_sum]
  apply ENNReal.tsum_le_tsum
  intro p
  cases p with
  | zero => simp [hzero, parameterStep]
  | succ p =>
    rw [hstep, enorm_mul, Real.enorm_of_nonneg ht]
    simpa only [parameterStep, Nat.succ_ne_zero, ↓reduceIte, ← diskBilinear_self] using
      mul_le_mul (le_refl (ENNReal.ofReal t)) (realBilinear_enorm_le f f p) zero_le zero_le

theorem real_fixed_normMass_le {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hzero : f 0 = 1)
    (hstep : ∀ p, f (p+1) = t*realBilinear f f p) :
    (∑' p, ‖f p‖) ≤ 1+(t/4)*((∑' p, ‖f p‖)*(∑' p, ‖f p‖)) := by
  have h := real_fixed_enormMass_le ht hzero hstep
  rw [enormMass_eq hf] at h
  have h' := ENNReal.toReal_mono (show
    1+(ENNReal.ofReal t/4)*(ENNReal.ofReal (∑' p, ‖f p‖)*ENNReal.ofReal (∑' p, ‖f p‖)) ≠ ⊤
    by finiteness) h
  have hsum : 0 ≤ ∑' p, ‖f p‖ := tsum_nonneg (fun _ => norm_nonneg _)
  have hm : (ENNReal.ofReal t/4)*
      (ENNReal.ofReal (∑' p, ‖f p‖)*ENNReal.ofReal (∑' p, ‖f p‖)) ≠ ⊤ := by finiteness
  simpa only [ENNReal.toReal_add (by norm_num : (1 : ℝ≥0∞) ≠ ⊤) hm, ENNReal.toReal_one,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hsum] using h'

/-- Signed absolutely summable solutions of norm at most two are unique below
criticality. This also establishes positivity by comparison with a least solution. -/
theorem real_fixed_unique {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {f g : ℕ → ℝ}
    (hf : Summable (fun p => ‖f p‖)) (hg : Summable (fun p => ‖g p‖))
    (hmf : (∑' p, ‖f p‖) ≤ 2) (hmg : (∑' p, ‖g p‖) ≤ 2)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1)
    (hfs : ∀ p, f (p+1) = t*realBilinear f f p)
    (hgs : ∀ p, g (p+1) = t*realBilinear g g p) : f = g := by
  let a : ℕ → ℝ≥0∞ := fun p => ‖f p‖ₑ+‖g p‖ₑ
  let d : ℕ → ℝ≥0∞ := fun p => ‖f p-g p‖ₑ
  have ht : ENNReal.ofReal t < 1 := by
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ) < 1)).mpr ht1
  have ha : (∑' p, a p) ≤ 4 := by
    change (∑' p, (‖f p‖ₑ + ‖g p‖ₑ)) ≤ 4
    rw [ENNReal.tsum_add, enormMass_eq hf, enormMass_eq hg]
    have hhf : ENNReal.ofReal (∑' p, ‖f p‖) ≤ 2 := by
      simpa using ENNReal.ofReal_le_ofReal hmf
    have hhg : ENNReal.ofReal (∑' p, ‖g p‖) ≤ 2 := by
      simpa using ENNReal.ofReal_le_ofReal hmg
    calc
      _ ≤ 2+2 := add_le_add hhf hhg
      _ = (4 : ℝ≥0∞) := by norm_num
  have hd : (∑' p, d p) ≠ ⊤ := normMass_ne_top (summable_norm_sub hf hg)
  have hz : d 0 = 0 := by simp [d, hf0, hg0]
  have hstep (p : ℕ) : d (p+1) ≤ (ENNReal.ofReal t/2)*
      (diskBilinear a d p+diskBilinear d a p) := by
    have he : f (p+1)-g (p+1) = (t/2)*
        (realBilinear (fun i => f i+g i) (fun i => f i-g i) p +
         realBilinear (fun i => f i-g i) (fun i => f i+g i) p) := by
      rw [hfs, hgs, ← mul_sub, realBilinear_polarize hf hg]
      ring
    change ‖f (p+1)-g (p+1)‖ₑ ≤ _
    rw [he, enorm_mul, Real.enorm_of_nonneg (div_nonneg ht0 (by norm_num)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_ofNat]
    apply mul_le_mul le_rfl _ zero_le zero_le
    calc
      _ ≤ ‖realBilinear (fun i => f i+g i) (fun i => f i-g i) p‖ₑ +
          ‖realBilinear (fun i => f i-g i) (fun i => f i+g i) p‖ₑ := enorm_add_le _ _
      _ ≤ diskBilinear (fun i => ‖f i+g i‖ₑ) d p +
          diskBilinear d (fun i => ‖f i+g i‖ₑ) p :=
        add_le_add (realBilinear_enorm_le _ _ _) (realBilinear_enorm_le _ _ _)
      _ ≤ _ := add_le_add (diskBilinear_mono (fun _ => enorm_add_le _ _) le_rfl p)
        (diskBilinear_mono le_rfl (fun _ => enorm_add_le _ _) p)
  have he := bilinear_contraction_zero ht ha hd hz hstep
  funext p
  exact sub_eq_zero.mp (enorm_eq_zero.mp (he p))

end CriticalFK.P76
