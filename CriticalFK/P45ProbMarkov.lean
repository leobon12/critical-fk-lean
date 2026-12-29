import CriticalFK.P45ConstantLow

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

lemma measurable_section_prob {B : Set (ℝ × MoT.HalfPath)} (hB : MeasurableSet B) :
    Measurable (fun r => (brownLaw {w | (r,w) ∈ B}).toReal) :=
  (measurable_measure_prodMk_left hB).ennreal_toReal

lemma integrable_section_prob {B : Set (ℝ × MoT.HalfPath)} (hB : MeasurableSet B)
    {f : MoT.HalfPath → ℝ} (hf : Measurable f) :
    Integrable (fun w => (brownLaw {w' | (f w,w') ∈ B}).toReal) brownLaw := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_section_prob hB).comp hf).aestronglyMeasurable
  exact ae_of_all _ fun w => by
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one

lemma prob_survival_prefix {a u T R : ℝ} {A : Set MoT.HalfPath}
    (hau : a ≤ u) (huT : u ≤ T) (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath (u-a).toNNReal w ∈ A ↔ w ∈ A)
    (hsub : A ⊆ brownAlive 0 a u R) :
    (brownLaw (A ∩ brownAlive 0 a T R)).toReal =
      ∫ w in A, (brownLaw (brownAlive 0 u T (brownRho 0 a R w u))).toReal ∂brownLaw := by
  have he : A ∩ brownAlive 0 a T R = A ∩
      {w | (brownRho 0 a R w u, incr (u-a).toNNReal w) ∈
        {p : ℝ × MoT.HalfPath | p.2 ∈ brownAlive 0 u T p.1}} := by
    ext w
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [alive_split hau huT]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hsub h.1,h.2⟩⟩
  rw [he]
  exact prob_restart hA hstop (measurableSet_joint_alive 0 u T)

lemma simple_survival_bound (h : S31.B2_KilledDensity) {a T R : ℝ}
    (hT : a < T) (hR : 0 < R) :
    (brownLaw (brownAlive 0 a T R)).toReal ≤ 2*R / Real.sqrt (T-a) := by
  rw [alive_elapsed hT.le]
  have hb := survival_bound h (δ := 0) (by norm_num) (sub_pos.mpr hT) hR
  simp only [mul_zero, zero_mul, add_zero] at hb
  refine hb.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_gt_three, sub_pos.mpr hT]

lemma simple_constantLow_bound (h : S31.B2_KilledDensity) {a T K R : ℝ}
    (hT : a < T) (hK : 0 < K) (hR : 0 < R) :
    (brownLaw (constantLow a T K R)).toReal ≤ 2*K / Real.sqrt (T-a) := by
  refine (constantLow_bound h hT hK hR).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  apply Real.sqrt_le_sqrt
  nlinarith [Real.pi_gt_three, sub_pos.mpr hT]

lemma survival_prefix_bound (h : S31.B2_KilledDensity) {a u T R : ℝ}
    {A : Set MoT.HalfPath} (hau : a ≤ u) (huT : u < T) (hA : MeasurableSet A)
    (hstop : ∀ w, stopPath (u-a).toNNReal w ∈ A ↔ w ∈ A)
    (hsub : A ⊆ brownAlive 0 a u R) :
    (brownLaw (A ∩ brownAlive 0 a T R)).toReal ≤
      (∫ w in A, weight 0 (brownRho 0 a R w u) ∂brownLaw) / Real.sqrt (T-u) := by
  rw [prob_survival_prefix hau huT.le hA hstop hsub]
  have hi := integrable_section_prob (measurableSet_joint_alive 0 u T)
    (P41.measurable_rho 0 a R u)
  calc
    _ ≤ ∫ w in A, weight 0 (brownRho 0 a R w u) / Real.sqrt (T-u) ∂brownLaw := by
      apply setIntegral_mono_on hi.integrableOn
        ((P41.integrable_weight_rho 0 a R u).div_const _).integrableOn hA
      intro w hw
      simpa only [Set.mem_setOf_eq, Set.setOf_mem_eq, P41.weight_zero_drift] using
        simple_survival_bound h huT (hsub hw u ⟨hau,le_rfl⟩)
    _ = _ := by simp only [div_eq_mul_inv, integral_mul_const]

lemma late_constant_bound (h : S31.B2_KilledDensity) {a u T R K : ℝ}
    (hau : a < u) (huT : u < T) (hR : 0 < R) (hK : 0 < K) :
    (brownLaw (brownAlive 0 a u R ∩
      {w | incr (u-a).toNNReal w ∈ constantLow u T K (brownRho 0 a R w u)})).toReal ≤
      (2*K / Real.sqrt (T-u)) * (2*R / Real.sqrt (u-a)) := by
  have hh := prob_restart (δ := 0) (a := a) (u := u) (R := R)
    (P41.measurableSet_alive 0 a u R) (alive_stop le_rfl)
    (measurableSet_joint_constantLow u T K)
  simp only [Set.mem_setOf_eq] at hh
  rw [hh]
  have hi := integrable_section_prob (measurableSet_joint_constantLow u T K)
    (P41.measurable_rho 0 a R u)
  calc
    _ ≤ ∫ _w in brownAlive 0 a u R, 2*K / Real.sqrt (T-u) ∂brownLaw := by
      apply setIntegral_mono_on hi.integrableOn (integrable_const _).integrableOn
        (P41.measurableSet_alive _ _ _ _)
      intro w hw
      exact simple_constantLow_bound h huT hK (hw u ⟨hau.le,le_rfl⟩)
    _ = (2*K / Real.sqrt (T-u)) * (brownLaw (brownAlive 0 a u R)).toReal := by
      simp only [setIntegral_const, smul_eq_mul]
      exact mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (simple_survival_bound h hau hR) (by positivity)

end CriticalFK.P45
