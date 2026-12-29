import CriticalFK.S05DefsStable
import MoT.S04J0

/-! The stable jump intensity on dyadic annuli: first and second moments of
the jumps of one sign with size in `(2^(-n-1), 2^(-n)]`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory CriticalFK.S05
open scoped ENNReal NNReal Classical
namespace CriticalFK.P102

def eps (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
def sg (b : Bool) : ℝ := if b then 1 else -1
def intensity (γ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod (signedLevyMeasure γ)
/-- size of a jump of sign `b` in the `n`-th annulus -/
def ann (b : Bool) (n : ℕ) (u : ℝ) : ℝ≥0∞ :=
  if eps (n + 1) < sg b * u ∧ sg b * u ≤ eps n then ENNReal.ofReal (sg b * u) else 0
def strip (b : Bool) (n : ℕ) (t : ℝ) (a : ℝ × ℝ) : ℝ≥0∞ :=
  if a.1 ≤ t then ann b n a.2 else 0
def rateA (γ : ℝ) (b : Bool) : ℝ :=
  jumpCoefficient γ b * ((2 : ℝ) ^ (index γ - 1) - 1) / (index γ - 1)
def rate (γ : ℝ) (b : Bool) (n : ℕ) : ℝ := rateA γ b * eps n ^ (1 - index γ)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity
theorem eps_succ (n : ℕ) : eps (n + 1) = eps n / 2 := by unfold eps; ring
theorem eps_lt (n : ℕ) : eps (n + 1) < eps n := by
  rw [eps_succ]; linarith [eps_pos n]

theorem index_gt {γ : ℝ} (h : Subcritical γ) : 1 < index γ := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold index kappa
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

theorem index_lt {γ : ℝ} (h : Subcritical γ) : index γ < 3 / 2 := by
  obtain ⟨h0, h1, h2⟩ := h
  unfold index kappa
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem jumpCoefficient_nonneg {γ : ℝ} (h : Subcritical γ) (b : Bool) :
    0 ≤ jumpCoefficient γ b := by
  have h1 := index_gt h
  have h2 := index_lt h
  cases b
  · simp [jumpCoefficient]
  · have : Real.cos (Real.pi * index γ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos])
    simp only [jumpCoefficient, ite_true]
    linarith

theorem rateA_nonneg {γ : ℝ} (h : Subcritical γ) (b : Bool) : 0 ≤ rateA γ b := by
  have h1 := index_gt h
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (index γ - 1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  unfold rateA
  exact div_nonneg (mul_nonneg (jumpCoefficient_nonneg h b) (by linarith)) (by linarith)

theorem rate_nonneg {γ : ℝ} (h : Subcritical γ) (b : Bool) (n : ℕ) : 0 ≤ rate γ b n :=
  mul_nonneg (rateA_nonneg h b) (Real.rpow_nonneg (eps_pos n).le _)

theorem measurable_signedDensity (γ : ℝ) : Measurable (signedDensity γ) := by
  unfold signedDensity
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  refine ENNReal.measurable_ofReal.comp ?_
  refine Measurable.mul ?_ (by fun_prop)
  have : Measurable fun u : ℝ => (decide (0 < u) : Bool) :=
    measurable_to_bool (by
      have : (fun u : ℝ => decide (0 < u)) ⁻¹' {true} = Ioi 0 := by ext; simp
      rw [this]; exact measurableSet_Ioi)
  exact (measurable_of_countable (jumpCoefficient γ)).comp this

theorem signedDensity_ne_top (γ u : ℝ) : signedDensity γ u ≠ ⊤ := by
  unfold signedDensity
  split_ifs
  · exact ENNReal.zero_ne_top
  · exact ENNReal.ofReal_ne_top

instance (γ : ℝ) : SigmaFinite (signedLevyMeasure γ) :=
  SigmaFinite.withDensity_of_ne_top (Eventually.of_forall (signedDensity_ne_top γ))

instance (γ : ℝ) : SigmaFinite (intensity γ) := by unfold intensity; infer_instance

theorem measurable_ann (b : Bool) (n : ℕ) : Measurable (ann b n) := by
  unfold ann
  have h : Measurable fun u : ℝ => sg b * u := measurable_const_mul _
  exact Measurable.ite ((measurableSet_lt measurable_const h).inter
    (measurableSet_le h measurable_const)) h.ennreal_ofReal measurable_const

theorem measurable_strip (b : Bool) (n : ℕ) (t : ℝ) : Measurable (strip b n t) := by
  unfold strip
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((measurable_ann b n).comp measurable_snd) measurable_const

theorem lintegral_sg (b : Bool) (G : ℝ → ℝ≥0∞) :
    ∫⁻ u, G u = ∫⁻ u, G (sg b * u) := by
  cases b
  · simp only [sg, Bool.false_eq_true, ite_false, neg_mul, one_mul]
    exact (lintegral_neg_eq_self (μ := volume) G).symm
  · simp [sg]

theorem signedDensity_sg (γ : ℝ) (b : Bool) {v : ℝ} (hv : 0 < v) :
    signedDensity γ (sg b * v) = ENNReal.ofReal (jumpCoefficient γ b * v ^ (-1 - index γ)) := by
  cases b
  · have h : ¬ (0 < -v) := by linarith
    have h' : ¬ (v < 0) := by linarith
    simp [signedDensity, sg, hv.ne', abs_of_pos hv, h']
  · simp [signedDensity, sg, hv.ne', abs_of_pos hv, hv]

theorem sg_sg (b : Bool) (v : ℝ) : sg b * (sg b * v) = v := by cases b <;> simp [sg]

theorem lintegral_ann {γ : ℝ} (h : Subcritical γ) (b : Bool) (n : ℕ) :
    ∫⁻ u, ann b n u ∂signedLevyMeasure γ = ENNReal.ofReal (rate γ b n) := by
  have h1 := index_gt h
  have hc := jumpCoefficient_nonneg h b
  have e0 := eps_pos (n + 1)
  have e1 := eps_pos n
  rw [signedLevyMeasure, lintegral_withDensity_eq_lintegral_mul _
    (measurable_signedDensity γ) (measurable_ann b n), lintegral_sg b]
  have : ∀ u, (signedDensity γ * ann b n) (sg b * u) =
      (Ioc (eps (n + 1)) (eps n)).indicator
        (fun v => ENNReal.ofReal (jumpCoefficient γ b * v ^ (-index γ))) u := by
    intro u
    simp only [Pi.mul_apply, ann, sg_sg, indicator, mem_Ioc]
    split_ifs with hu
    · have hu0 : 0 < u := e0.trans hu.1
      rw [signedDensity_sg γ b hu0, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      congr 2
      rw [← Real.rpow_add_one hu0.ne']
      congr 1; ring
    · simp
  simp_rw [this]
  rw [lintegral_indicator measurableSet_Ioc]
  have hn : (0 : ℝ) ∉ uIcc (eps (n + 1)) (eps n) := by
    rw [uIcc_of_le (eps_lt n).le]; exact fun h => absurd h.1 (not_le.2 e0)
  have hi : IntervalIntegrable (fun v : ℝ => jumpCoefficient γ b * v ^ (-index γ))
      volume (eps (n + 1)) (eps n) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (eps_lt n).le).1 hi) ?_]
  · rw [← intervalIntegral.integral_of_le (eps_lt n).le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, hn⟩)]
    congr 1
    rw [eps_succ, Real.div_rpow e1.le (by norm_num), rate, rateA]
    have e2 : (2 : ℝ) ^ (-index γ + 1) = ((2 : ℝ) ^ (index γ - 1))⁻¹ := by
      rw [← Real.rpow_neg (by norm_num)]; congr 1; ring
    have e3 : (2 : ℝ) ^ (index γ - 1) ≠ 0 := by positivity
    have e4 : -index γ + 1 ≠ 0 := by linarith
    have e5 : index γ - 1 ≠ 0 := by linarith
    have e6 : 1 - index γ = -index γ + 1 := by ring
    rw [e2, e6]
    have e7 : -index γ + 1 = -(index γ - 1) := by ring
    rw [show ∀ x y : ℝ, x / (-index γ + 1) = -x / (index γ - 1) from fun x _ => by
      rw [e7, div_neg, neg_div]]
    · field_simp
      ring
    · exact 0
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact mul_nonneg hc (Real.rpow_nonneg (e0.trans hv.1).le _)

theorem lintegral_strip {γ : ℝ} (h : Subcritical γ) (b : Bool) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ a, strip b n t a ∂intensity γ = ENNReal.ofReal (t * rate γ b n) := by
  have : ∀ a : ℝ × ℝ, strip b n t a = (Iic t).indicator 1 a.1 * ann b n a.2 := by
    intro a
    by_cases h : a.1 ≤ t <;> simp [strip, indicator, h]
  simp_rw [this]
  rw [intensity, lintegral_prod_mul ((measurable_one.indicator measurableSet_Iic).aemeasurable)
    (measurable_ann b n).aemeasurable, lintegral_ann h, lintegral_indicator_one measurableSet_Iic,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic, Real.volume_Ioc, sub_zero,
    ENNReal.ofReal_mul ht]

theorem lintegral_strip_sq {γ : ℝ} (h : Subcritical γ) (b : Bool) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ a, strip b n t a ^ 2 ∂intensity γ ≤ ENNReal.ofReal (eps n * (t * rate γ b n)) := by
  rw [ENNReal.ofReal_mul (eps_pos n).le, ← lintegral_strip h b n ht,
    ← lintegral_const_mul _ (measurable_strip b n t)]
  refine lintegral_mono fun a => ?_
  rw [sq]
  gcongr
  unfold strip ann
  split_ifs with h1 h2
  · exact ENNReal.ofReal_le_ofReal h2.2
  · exact zero_le
  · exact zero_le

/-- Finitely many jumps larger than a threshold up to a finite time. -/
theorem intensity_large {γ : ℝ} (h : Subcritical γ) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    intensity γ {a | a.1 ≤ t ∧ ε < |a.2|} ≠ ⊤ := by
  have h1 := index_gt h
  have key : signedLevyMeasure γ {u | ε < |u|} ≠ ⊤ := by
    have hs : ({u | ε < |u|} : Set ℝ) ⊆
        ⋃ b : Bool, {u | ε < sg b * u} := by
      intro u hu
      rcases lt_abs.1 (show ε < |u| from hu) with h | h
      · exact mem_iUnion.2 ⟨true, by simpa [sg] using h⟩
      · exact mem_iUnion.2 ⟨false, by simpa [sg] using h⟩
    refine ne_top_of_le_ne_top ?_ ((measure_mono hs).trans (measure_iUnion_fintype_le _ _))
    refine (ENNReal.sum_lt_top.2 fun b _ => ?_).ne
    have hm : MeasurableSet {u : ℝ | ε < sg b * u} :=
      measurableSet_lt measurable_const (by fun_prop)
    rw [signedLevyMeasure, withDensity_apply _ hm, ← lintegral_indicator hm, lintegral_sg b]
    have : ∀ u, ({u : ℝ | ε < sg b * u}).indicator (signedDensity γ) (sg b * u) =
        (Ioi ε).indicator
          (fun v => ENNReal.ofReal (jumpCoefficient γ b * v ^ (-1 - index γ))) u := by
      intro u
      simp only [indicator, mem_ofPred_eq, sg_sg, mem_Ioi]
      split_ifs with hu
      · exact signedDensity_sg γ b (hε.trans hu)
      · rfl
    simp_rw [this]
    rw [lintegral_indicator measurableSet_Ioi]
    exact ((integrableOn_Ioi_rpow_of_lt (by linarith) hε).const_mul _).lintegral_lt_top
  have hs : {a : ℝ × ℝ | a.1 ≤ t ∧ ε < |a.2|} = Iic t ×ˢ {u | ε < |u|} := by
    ext a; simp
  rw [hs, intensity, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic, inter_comm,
    Ioi_inter_Iic, Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top key

theorem isPoisson (γ : ℝ) :
    MoT.Lev.IsPoisson MoT.pointMeasure (intensity γ) (stableJumpsLaw γ) :=
  MoT.S04J0.isPoisson_poissonSeq (intensity γ)

end CriticalFK.P102
