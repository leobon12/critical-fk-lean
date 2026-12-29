import CriticalFK.P604Defs

/-! P851: the plateau function and its integral against the area law at 2. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P851
open S49 P604

/-- 1 on `[s, V]`, 0 outside `(s/2, 2V)`. -/
def pl (s V v : ℝ) : ℝ := max 0 (min 1 (min (2 * v / s - 1) (2 - v / V)))

variable {s V : ℝ}

theorem pl_cont (s V : ℝ) : Continuous (pl s V) := by unfold pl; fun_prop
theorem pl_mem (s V v : ℝ) : pl s V v ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem pl_one (hs : 0 < s) (hV : 0 < V) {v : ℝ} (h1 : s ≤ v) (h2 : v ≤ V) : pl s V v = 1 := by
  have a : 1 ≤ 2 * v / s - 1 := by have := (one_le_div hs).2 h1; rw [mul_div_assoc]; linarith
  have b : 1 ≤ 2 - v / V := by have := (div_le_one hV).2 h2; linarith
  unfold pl
  rw [min_eq_left (le_min a b), max_eq_right zero_le_one]
theorem pl_supp (hs : 0 < s) (hV : 0 < V) {v : ℝ} (h : pl s V v ≠ 0) : s / 2 < v ∧ v < 2 * V := by
  have h1 : 0 < min 1 (min (2 * v / s - 1) (2 - v / V)) := by
    by_contra hn; exact h (max_eq_left (not_lt.1 hn))
  obtain ⟨-, h2⟩ := lt_min_iff.1 h1
  obtain ⟨h3, h4⟩ := lt_min_iff.1 h2
  have h5 : 1 < 2 * v / s := by linarith
  have h6 : v / V < 2 := by linarith
  rw [lt_div_iff₀ hs] at h5; rw [div_lt_iff₀ hV] at h6
  exact ⟨by linarith, h6⟩
theorem pl_sub (hs : 0 < s) (hV : 0 < V) : tsupport (pl s V) ⊆ Icc (s / 2) (2 * V) :=
  closure_minimal (fun _ h => ⟨(pl_supp hs hV h).1.le, (pl_supp hs hV h).2.le⟩) isClosed_Icc
theorem pl_comp (hs : 0 < s) (hV : 0 < V) : HasCompactSupport (pl s V) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (pl_sub hs hV)
theorem pl_pos (hs : 0 < s) (hV : 0 < V) : tsupport (pl s V) ⊆ Ioi 0 := fun _ h => (half_pos hs).trans_le (pl_sub hs hV h).1

/-- The area density of the marked disk. -/
theorem dens {l v : ℝ} (hv : 0 < v) : ENNReal.ofReal v * S04.areaDensity 1 l v = ENNReal.ofReal (l ^ 2 * v⁻¹ * Real.exp (-(l ^ 2) / v)) := by
  unfold S04.areaDensity
  rw [ite_eq_left hv, ← ENNReal.ofReal_mul hv.le, Real.Gamma_one]
  congr 1
  have e1 : l ^ (2 * (1 : ℝ)) = l ^ 2 := by norm_num
  have e2 : v ^ (-1 - (1 : ℝ)) = (v ^ 2)⁻¹ := by
    rw [show (-1 - (1 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hv.le, Real.rpow_natCast]
  rw [e1, e2]
  field_simp

variable {l : ℝ} {Λ : Measure PField}

theorem area_int (h : AreaLaw l Λ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫⁻ k, ENNReal.ofReal (g (mass 2 k).toReal) ∂Λ = ∫⁻ v, ENNReal.ofReal v * S04.areaDensity 1 l v * ENNReal.ofReal (g v) := by
  have mg : Measurable fun v => ENNReal.ofReal (g v) := hg.measurable.ennreal_ofReal
  have md : Measurable fun v : ℝ => ENNReal.ofReal v * S04.areaDensity 1 l v := by
    refine ENNReal.measurable_ofReal.mul ?_
    unfold S04.areaDensity
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  rw [← lintegral_map' mg.aemeasurable h.1, h.2.2, lintegral_withDensity_eq_lintegral_mul _ md mg]
  rfl

theorem area_up (hs : 0 < s) (hV : 0 < V) (hsV : s ≤ 4 * V) (h : AreaLaw l Λ) :
    ∫⁻ k, ENNReal.ofReal (pl s V (mass 2 k).toReal) ∂Λ ≤ ENNReal.ofReal (l ^ 2 * Real.log (4 * V / s)) := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hle : s / 2 ≤ 2 * V := by linarith
  have pos : ∀ v ∈ Icc (s / 2) (2 * V), v ≠ 0 := fun v hv => (hs2.trans_le hv.1).ne'
  rw [area_int h (pl_cont s V)]
  calc _ ≤ ∫⁻ v, (Ioc (s / 2) (2 * V)).indicator (fun v => ENNReal.ofReal (l ^ 2 * v⁻¹)) v := by
        refine lintegral_mono fun v => ?_
        by_cases h0 : pl s V v = 0
        · simp [h0]
        · obtain ⟨h1, h2⟩ := pl_supp hs hV h0
          have hv := hs2.trans h1
          rw [indicator_of_mem (show v ∈ Ioc (s / 2) (2 * V) from ⟨h1, h2.le⟩), dens hv]
          have h3 : Real.exp (-(l ^ 2) / v) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg l)) hv.le)
          have h4 : 0 ≤ l ^ 2 * v⁻¹ := by positivity
          exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right h4 h3)) (ENNReal.ofReal_le_one.2 (pl_mem s V v).2)).trans (mul_one _).le
    _ = ∫⁻ v in Ioc (s / 2) (2 * V), ENNReal.ofReal (l ^ 2 * v⁻¹) := lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ v in Ioc (s / 2) (2 * V), l ^ 2 * v⁻¹) := by
        refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
        · exact ((continuousOn_const.mul (continuousOn_id.inv₀ pos)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 (hs2.trans hv.1).le)
    _ = _ := by
        rw [← intervalIntegral.integral_of_le hle, intervalIntegral.integral_const_mul, integral_inv_of_pos hs2 (by linarith)]
        congr 3; field_simp; ring

theorem area_low (hs : 0 < s) (h1s : s ≤ 1) (hV : 1 ≤ V) (h : AreaLaw l Λ) :
    ENNReal.ofReal (l ^ 2 * (Real.log V - l ^ 2)) ≤ ∫⁻ k, ENNReal.ofReal (pl s V (mass 2 k).toReal) ∂Λ := by
  have hV0 : 0 < V := one_pos.trans_le hV
  have pos : ∀ v ∈ Icc 1 V, v ≠ 0 := fun v hv => (one_pos.trans_le hv.1).ne'
  have ci : ContinuousOn (fun v : ℝ => l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹)) (Icc 1 V) :=
    continuousOn_const.mul ((continuousOn_id.inv₀ pos).sub (continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ fun v hv => pow_ne_zero 2 (pos v hv))))
  have key : ∫ v in (1 : ℝ)..V, l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹) = l ^ 2 * (Real.log V + l ^ 2 * V⁻¹) - l ^ 2 * (Real.log 1 + l ^ 2 * 1⁻¹) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => l ^ 2 * (Real.log v + l ^ 2 * v⁻¹)) (fun v hv => ?_) ?_
    · rw [uIcc_of_le hV] at hv
      have := ((Real.hasDerivAt_log (pos v hv)).add ((hasDerivAt_inv (pos v hv)).const_mul (l ^ 2))).const_mul (l ^ 2)
      exact this.congr_deriv (by ring)
    · exact ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hV])
  rw [area_int h (pl_cont s V)]
  calc _ ≤ ENNReal.ofReal (∫ v in Ioc 1 V, l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹)) := by
        rw [← intervalIntegral.integral_of_le hV, key]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ l ^ 2 * (l ^ 2 * V⁻¹) := by positivity
        rw [Real.log_one]; linarith
    _ ≤ ∫⁻ v in Ioc 1 V, ENNReal.ofReal (l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹)) := by
        by_cases h0 : 0 ≤ ∫ v in Ioc 1 V, l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹)
        · refine (ENNReal.ofReal_le_ofReal (integral_mono (ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self).pos_part fun v => le_max_left _ 0)).trans ?_
          rw [ofReal_integral_eq_lintegral_ofReal (ci.integrableOn_Icc.mono_set Ioc_subset_Icc_self).pos_part (.of_forall fun v => le_max_right _ _)]
          exact lintegral_mono fun v => by simp [ENNReal.ofReal_max]
        · rw [ENNReal.ofReal_of_nonpos (not_le.1 h0).le]; exact zero_le
    _ = ∫⁻ v, (Ioc 1 V).indicator (fun v => ENNReal.ofReal (l ^ 2 * (v⁻¹ - l ^ 2 * (v ^ 2)⁻¹))) v := (lintegral_indicator measurableSet_Ioc _).symm
    _ ≤ _ := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ Ioc 1 V
        · have v0 : 0 < v := one_pos.trans hv.1
          rw [indicator_of_mem hv, dens v0, pl_one hs hV0 (h1s.trans hv.1.le) hv.2, ENNReal.ofReal_one, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have := Real.add_one_le_exp (-(l ^ 2) / v)
          calc _ = l ^ 2 * v⁻¹ * (-(l ^ 2) / v + 1) := by field_simp; ring
            _ ≤ _ := by gcongr
        · rw [indicator_of_notMem hv]; exact zero_le

end CriticalFK.P851
