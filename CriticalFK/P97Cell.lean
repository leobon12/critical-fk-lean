import CriticalFK.P97Local
import CriticalFK.P97Surv

/-!
# P97: one Whitney cell

The global barrier is enlarged to survival at the center of the cell and at the coarse scales
only.  That event and the coarse average are independent of the scaled local field, so the
restricted moment of the cell factorizes.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04
open P95 (fold star_top)

/-- The center of the cell. -/
def ctr (n i : ℕ) : ℝ := -(1 / 2) + ((i : ℝ) + 1 / 2) * (2 : ℝ) ^ (-(n : ℤ))

/-- The last integer scale above the cell. -/
def lev (n : ℕ) : ℕ := ⌊((n : ℝ) - 1) * Real.log 2⌋₊

theorem lev_le {n : ℕ} (hn : 1 ≤ n) : (lev n : ℝ) ≤ ((n : ℝ) - 1) * Real.log 2 :=
  Nat.floor_le (mul_nonneg (by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith) (Real.log_nonneg (by norm_num)))

theorem lt_lev (n : ℕ) : ((n : ℝ) - 1) * Real.log 2 < lev n + 1 := Nat.lt_floor_add_one _

theorem one_le_lev {n : ℕ} (hn : 3 ≤ n) : 1 ≤ lev n := by
  refine Nat.le_floor ?_
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 := Real.log_two_gt_d9
  push_cast
  nlinarith

theorem two_zpow (n : ℕ) : (2 : ℝ) ^ (-(n : ℤ)) = Real.exp (-(n * Real.log 2)) := by
  rw [zpow_neg, zpow_natCast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num)]

theorem scale_lower {n : ℕ} (hn : 1 ≤ n) :
    2 * (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.exp (-(lev n : ℝ)) := by
  have h : 2 * (2 : ℝ) ^ (-(n : ℤ)) = Real.exp (-(((n : ℝ) - 1) * Real.log 2)) := by
    rw [two_zpow]
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add]
    rw [Real.exp_log (by norm_num)]
    congr 1; ring
  rw [h]
  exact Real.exp_le_exp.2 (neg_le_neg (lev_le hn))

theorem scale_upper (n : ℕ) :
    Real.exp (-(lev n : ℝ)) ≤ 6 * (2 : ℝ) ^ (-(n : ℤ)) := by
  have h : 2 * (2 : ℝ) ^ (-(n : ℤ)) = Real.exp (-(((n : ℝ) - 1) * Real.log 2)) := by
    rw [two_zpow]
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add]
    rw [Real.exp_log (by norm_num)]
    congr 1; ring
  have h1 : Real.exp (-(lev n : ℝ)) ≤ Real.exp 1 * (2 * (2 : ℝ) ^ (-(n : ℤ))) := by
    rw [h, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [lt_lev n])
  have h2 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h3 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  nlinarith

theorem ctr_abs {n i : ℕ} (hi : i < 2 ^ n) : |ctr n i| ≤ 1 / 2 := by
  have h1 : ((i : ℝ) + 1) ≤ (2 : ℝ) ^ n := by exact_mod_cast hi
  have h2 : (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
    rw [zpow_neg, zpow_natCast]; exact mul_inv_cancel₀ (by positivity)
  have h3 : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  have h4 := mul_le_mul_of_nonneg_right h1 h3.le
  have h5 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  unfold ctr
  rw [abs_le]
  constructor <;> nlinarith

/-- In the scaled chart the cell lies in the reference disk. -/
theorem cell_subset {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    aff (Real.exp (-(lev n : ℝ))) (ctr n i) ⁻¹' whitneyCell n i ⊆
      Metric.closedBall mid (49 / 100) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have l := scale_lower hn
  have u := scale_upper n
  rw [aff_re] at h1 h2
  rw [aff_im] at h3 h4
  have hd : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
    rw [show -((n + 1 : ℕ) : ℤ) = -(n : ℤ) - 1 by push_cast; ring, zpow_sub₀ (by norm_num)]
    simp
  rw [hd] at h3
  unfold ctr at h1 h2
  set d := (2 : ℝ) ^ (-(n : ℤ)) with hdd
  have hd0 : 0 < d := by positivity
  set s := Real.exp (-(lev n : ℝ))
  have hs : 0 < s := Real.exp_pos _
  have a1 : -(1 / 4) ≤ z.re := by by_contra h; push Not at h; nlinarith
  have a2 : z.re ≤ 1 / 4 := by by_contra h; push Not at h; nlinarith
  have a4 : z.im ≤ 1 / 2 := by by_contra h; push Not at h; nlinarith
  have a3 : 1 / 12 ≤ z.im := by by_contra h; push Not at h; nlinarith
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, mid, sub_zero]
  nlinarith

theorem measurableSet_cell (n i : ℕ) : MeasurableSet (whitneyCell n i) :=
  (measurableSet_le measurable_const Complex.measurable_re).inter
    ((measurableSet_le Complex.measurable_re measurable_const).inter
      ((measurableSet_le measurable_const Complex.measurable_im).inter
        (measurableSet_le Complex.measurable_im measurable_const)))

theorem measurable_half (γ : ℝ) : Measurable (halfAreaBelow γ) :=
  (P53.measurable_normalizedChaos γ hWin).comp (Lib.N2_3R.measurable_restrictField le_top)

theorem free_fold : IsFree hWin kerH S01.wholePlaneLaw fun h => restrictField hWin (fold h) := by
  have h1 := free_plane.shift (X := fun h : PlaneField => -LQGMetric.circleAvg h 4 0)
    (LQGMetric.measurable_circleAvg_left 4 0).neg.aemeasurable
  have h2 := (h1.even star_top le_rfl (ker_kerC ⊤) fun z w => by
    simp only [kerC, norm_star_sub]).restrict (V := hWin) le_top
  have e : (fun z w => kerC z w + kerC z (star w)) = kerH := by funext z w; rw [kerH_eq]
  rw [e] at h2
  exact h2

theorem measurable_rfold : Measurable fun h => restrictField hWin (fold h) :=
  (Lib.N2_3R.measurable_restrictField le_top).comp P95.measurable_fold

theorem good_fold {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ h ∂S01.wholePlaneLaw, Sk03.AreaGood γ (restrictField hWin (fold h)) :=
  ae_of_ae_map measurable_rfold.aemeasurable
    (S03A9A.area_good hγ (S03S2.loc_free .half free_fold))

/-- The mass of a cell, sample by sample. -/
theorem cell_mass {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ∀ᵐ h ∂S01.wholePlaneLaw, halfAreaBelow γ (fold h) (whitneyCell n i) ≤
      ENNReal.ofReal (Real.exp (γ * (semicircleAverage (fold h) (lev n) (ctr n i) -
        Q γ * lev n))) * locMass γ (Real.exp (-(lev n : ℝ))) (ctr n i) h := by
  have hs := Real.exp_pos (-(lev n : ℝ))
  filter_upwards [good_fold hγ, good_zoom hγ hs (ctr n i), P40.ae_planeCircleGood] with h h1 h2 h3
  rw [mass_zoom hγ hs (ctr n i) h1 (measurableSet_cell n i), locMass_eq h2,
    P95.average_fold h3, Real.log_exp]
  refine mul_le_mul' (le_of_eq ?_) (measure_mono (cell_subset hn i))
  congr 3
  ring

/-- **The restricted moment of one cell factorizes** after enlarging the barrier. -/
theorem cell_integral {γ p : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) (hp : 0 < p) {n i : ℕ} (hn : 1 ≤ n)
    (hi : i < 2 ^ n) (y : ℝ) :
    ∫⁻ h in barrier y, halfAreaBelow γ h (whitneyCell n i) ^ p ∂pinnedLaw ≤
      (∫⁻ h in surv (lev n) (ctr n i) y, ENNReal.ofReal (Real.exp (γ * p *
        (semicircleAverage h (lev n) (ctr n i) - Q γ * lev n))) ∂pinnedLaw) *
      ∫⁻ h, locMass γ (Real.exp (-(lev n : ℝ))) (ctr n i) h ^ p ∂S01.wholePlaneLaw := by
  set m := lev n
  set x := ctr n i
  set s := Real.exp (-(m : ℝ)) with hsd
  have hs : 0 < s := Real.exp_pos _
  have hx2 := ctr_abs hi
  have hx : |x| ≤ 1 := hx2.trans (by norm_num)
  have hS := measurableSet_surv m x y
  let F : (Fin (m + 1) → ℝ) → ℝ≥0∞ :=
    {v | ∀ j : Fin (m + 1), 1 ≤ (j : ℕ) → v j ≤ 2 * ((j : ℕ) : ℝ) + y}.indicator fun v =>
      ENNReal.ofReal (Real.exp (γ * p * (v (Fin.last m) - Q γ * m)))
  have hFs : MeasurableSet {v : Fin (m + 1) → ℝ |
      ∀ j : Fin (m + 1), 1 ≤ (j : ℕ) → v j ≤ 2 * ((j : ℕ) : ℝ) + y} := by
    have : {v : Fin (m + 1) → ℝ | ∀ j : Fin (m + 1), 1 ≤ (j : ℕ) → v j ≤ 2 * ((j : ℕ) : ℝ) + y} =
        ⋂ j : Fin (m + 1), ⋂ (_ : 1 ≤ (j : ℕ)), {v | v j ≤ 2 * ((j : ℕ) : ℝ) + y} := by
      ext v; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (measurable_pi_apply j) measurable_const
  have hF : Measurable F := by
    refine Measurable.indicator ?_ hFs
    have := measurable_pi_apply (X := fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    fun_prop
  let path : PlaneField → Fin (m + 1) → ℝ := fun h j => semicircleAverage h (j : ℕ) x
  have hpath : Measurable path := measurable_pi_iff.2 fun j => P95.measurable_average _ x
  have hFp : ∀ h, F (path h) = (surv m x y).indicator (fun h => ENNReal.ofReal (Real.exp
      (γ * p * (semicircleAverage h m x - Q γ * m)))) h := by
    intro h
    have hiff : path h ∈ {v : Fin (m + 1) → ℝ |
        ∀ j : Fin (m + 1), 1 ≤ (j : ℕ) → v j ≤ 2 * ((j : ℕ) : ℝ) + y} ↔ h ∈ surv m x y :=
      ⟨fun H j h1 h2 => H ⟨j, Nat.lt_succ_of_le h2⟩ h1,
        fun H j h1 => H j h1 (Nat.lt_succ_iff.1 j.2)⟩
    by_cases hh : h ∈ surv m x y
    · rw [indicator_of_mem hh]
      refine (indicator_of_mem (hiff.2 hh) _).trans ?_
      simp [path]
    · rw [indicator_of_notMem hh]
      exact indicator_of_notMem (fun H => hh (hiff.1 H)) _
  have hcell : Measurable fun h => halfAreaBelow γ h (whitneyCell n i) ^ p :=
    ((Measure.measurable_coe (measurableSet_cell n i)).comp (measurable_half γ)).pow_const p
  have hL := (measurable_locMass γ hs x).pow_const p
  calc ∫⁻ h in barrier y, halfAreaBelow γ h (whitneyCell n i) ^ p ∂pinnedLaw
      ≤ ∫⁻ h in surv m x y, halfAreaBelow γ h (whitneyCell n i) ^ p ∂pinnedLaw :=
        lintegral_mono_set (barrier_subset m (abs_le.1 hx) y)
    _ = ∫⁻ h, (surv m x y).indicator (fun h => halfAreaBelow γ h (whitneyCell n i) ^ p) (fold h)
          ∂S01.wholePlaneLaw := by
        rw [← lintegral_indicator hS, P95.pinnedLaw_eq,
          lintegral_map (hcell.indicator hS) P95.measurable_fold]
    _ ≤ ∫⁻ h, F (path (fold h)) * locMass γ s x h ^ p ∂S01.wholePlaneLaw := by
        refine lintegral_mono_ae ((cell_mass hγ hn i).mono fun h hh => ?_)
        rw [hFp]
        by_cases hm : fold h ∈ surv m x y
        · rw [indicator_of_mem hm, indicator_of_mem hm]
          refine (ENNReal.rpow_le_rpow hh hp.le).trans (le_of_eq ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
            ← Real.exp_mul]
          congr 3
          ring
        · rw [indicator_of_notMem hm]; exact zero_le
    _ = (∫⁻ h, F (path (fold h)) ∂S01.wholePlaneLaw) *
          ∫⁻ h, locMass γ s x h ^ p ∂S01.wholePlaneLaw := by
        have hind := (indep_path m hx).comp (φ := F)
          (ψ := fun T => S01.normalizedChaos γ T (Metric.closedBall mid (49 / 100)) ^ p) hF
          (((Measure.measurable_coe measurableSet_closedBall).comp
            (P53.measurable_normalizedChaos γ _)).pow_const p)
        exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (hF.comp (hpath.comp P95.measurable_fold)) hL hind
    _ = _ := by
        congr 1
        rw [← lintegral_indicator hS, P95.pinnedLaw_eq, lintegral_map _ P95.measurable_fold]
        · exact lintegral_congr fun h => hFp _
        · have := P95.measurable_average (m : ℝ) x
          exact Measurable.indicator (by fun_prop) hS

end CriticalFK.P97
