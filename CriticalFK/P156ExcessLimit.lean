import CriticalFK.P156Excess

/-! Uniform bound and limit of the discrete drift. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04

variable {q η : ℝ}

/-! ### Uniform bound and limit -/

def K0 : ℝ := ∫ u : ℝ, 1 * min 1 (u ^ 2) / (2 * u ^ 2)

lemma quad_bound {δ : ℝ≥0} (hδ : 0 < δ) : ∫ u, min 1 (u ^ 2) ∂mu δ ≤ δ * K0 := by
  rw [Semigroup.integral_density hδ, K0, ← integral_const_mul]
  have hb : ∀ u : ℝ, |min 1 (u ^ 2)| ≤ 1 := fun u => by
    rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _
  refine integral_mono_ae (Semigroup.integrable_pdf_mul δ (by fun_prop) hb)
    ((integrable_env 1).const_mul _) ?_
  filter_upwards [KernelLimit.ae_ne_zero] with u hu
  have hu2 : 0 < u ^ 2 := by positivity
  have hm : 0 ≤ min 1 (u ^ 2) := le_min zero_le_one hu2.le
  simp only [cauchy_density, one_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ δ.2
  gcongr
  linarith [sq_nonneg (Real.pi / 2 * (δ : ℝ))]

lemma quad_bound2 {δ : ℝ≥0} (hδ : 0 < δ) :
    ∫ ξ : ℝ × ℝ, (min 1 (ξ.1 ^ 2) + min 1 (ξ.2 ^ 2)) ∂mu2 δ ≤ 2 * (δ * K0) := by
  have hb : ∀ u : ℝ, |min 1 (u ^ 2)| ≤ 1 := fun u => by
    rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]; exact min_le_left _ _
  have i1 : Integrable (fun ξ : ℝ × ℝ => min 1 (ξ.1 ^ 2)) (mu2 δ) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  have i2 : Integrable (fun ξ : ℝ × ℝ => min 1 (ξ.2 ^ 2)) (mu2 δ) :=
    .of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (.of_forall fun _ => hb _)
  rw [integral_add i1 i2, integral_fun_fst (fun u : ℝ => min 1 (u ^ 2)),
    integral_fun_snd (fun u : ℝ => min 1 (u ^ 2))]
  simp only [probReal_univ, one_smul]
  linarith [quad_bound hδ]

def Cb (q η : ℝ) : ℝ := η ^ q / η ^ 2 * (2 * K0) + Cr q η

lemma phi_measurable (q η : ℝ) (z : ℝ × ℝ) : Measurable (phi q η z) :=
  measurable_const.sub ((((measurable_GM q η).comp (measurable_const_add z)).add
    ((measurable_GM q η).comp (measurable_const_sub z))).div_const 2)

/-- Uniform bound of the discrete drift at distance `2η` from the axes. -/
theorem drift_bound (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1) {δ : ℝ≥0} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {z : ℝ × ℝ} (hz : z ∈ Bx η) : |drift q δ z| ≤ δ * Cb q η := by
  have r := rest_bound h0 hq h hδ hz
  have r0 : 0 ≤ ∫ ξ, (GG q (z + ξ) - GM q η (z + ξ)) ∂mu2 δ := integral_nonneg fun _ => rest_nonneg _
  have hi : Integrable (fun ξ : ℝ × ℝ => η ^ q / η ^ 2 * (min 1 (ξ.1 ^ 2) + min 1 (ξ.2 ^ 2))) (mu2 δ) := by
    refine Integrable.const_mul (.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 2
      (.of_forall fun ξ => ?_)) _
    rw [Real.norm_of_nonneg (add_nonneg (le_min zero_le_one (sq_nonneg _))
      (le_min zero_le_one (sq_nonneg _)))]
    linarith [min_le_left 1 (ξ.1 ^ 2), min_le_left 1 (ξ.2 ^ 2)]
  have p : |∫ ξ, phi q η z ξ ∂mu2 δ| ≤ η ^ q / η ^ 2 * (2 * (δ * K0)) := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono
      ((hi.mono' (phi_measurable q η z).aestronglyMeasurable
        (.of_forall fun ξ => phi_bound h0 hq h h1 hz ξ.1 ξ.2)).abs) hi
      (fun ξ => phi_bound h0 hq h h1 hz ξ.1 ξ.2)).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (quad_bound2 hδ) (by positivity)
  have hd1 : (δ : ℝ) ≤ 1 := hδ1
  have hd0 : (0 : ℝ) < δ := hδ
  have hc : 0 ≤ Cr q η := by
    have := r0.trans r.2; exact nonneg_of_mul_nonneg_right this (by positivity)
  have r2 : (δ : ℝ) ^ 2 * Cr q η ≤ δ * Cr q η := mul_le_mul_of_nonneg_right (by nlinarith) hc
  rw [drift_eq h0 hq h hδ hz, Cb]
  rw [abs_le] at p ⊢
  constructor <;> nlinarith [r.2, p.1, p.2]

lemma GG_cont (q : ℝ) {z : ℝ × ℝ} (h1 : z.1 ≠ 0) (h2 : 0 < z.2) : ContinuousAt (GG q) z := by
  rcases lt_or_gt_of_ne h1 with h | h
  · have : GG q =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h] with y hy
      exact ite_eq_right fun hp => lt_asymm hy hp.1
    exact continuousAt_const.congr this.symm
  · have ho : IsOpen positiveQuadrant := (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd)
    have : GG q =ᶠ[𝓝 z] fun z => (z.1 + z.2) ^ q := by
      filter_upwards [ho.mem_nhds ⟨h, h2⟩] with y hy
      exact ite_eq_left hy
    refine ContinuousAt.congr ?_ this.symm
    exact ContinuousAt.rpow_const (by fun_prop) (Or.inl (by linarith))

lemma GG_cont' (q : ℝ) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : z.2 ≠ 0) : ContinuousAt (GG q) z := by
  have : GG q = GG q ∘ Prod.swap := funext fun z => (GG_swap q z).symm
  rw [this]
  exact ContinuousAt.comp (GG_cont q (z := z.swap) h2 h1) continuous_swap.continuousAt

/-- The discrete drift converges to minus the killed generator. -/
theorem drift_limit (h0 : -1 < q) (hq : q ≤ 0) (h : 0 < η) (h1 : η ≤ 1) {δ : ℕ → ℝ≥0}
    (hδ : ∀ n, 0 < δ n) (hδ0 : Tendsto δ atTop (𝓝 0)) {y : ℕ → ℝ × ℝ} (hy : ∀ n, y n ∈ Bx η)
    {z : ℝ × ℝ} (hz : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => drift q (δ n) (y n) / δ n) atTop (𝓝 (Lam q z)) := by
  have hzB : z ∈ Bx η := (isClosed_Bx η).mem_of_tendsto hz (.of_forall hy)
  have hzx : 2 * η ≤ z.1 := hzB.1
  have hzy : 2 * η ≤ z.2 := hzB.2
  have hδr : Tendsto (fun n => (δ n : ℝ)) atTop (𝓝 0) := by simpa using NNReal.tendsto_coe.2 hδ0
  have hG : Tendsto (fun n => GG q (y n)) atTop (𝓝 (GG q z)) :=
    (GG_cont q (by linarith) (by linarith) : ContinuousAt (GG q) z).tendsto.comp hz
  have hGM : ∀ {s : ℕ → ℝ × ℝ} {w : ℝ × ℝ}, Tendsto s atTop (𝓝 w) → ContinuousAt (GG q) w →
      GM q η w = GG q w → Tendsto (fun n => GM q η (s n)) atTop (𝓝 (GG q w)) := fun hs hc hw => by
    rw [← hw]
    exact (Tendsto.min hc tendsto_const_nhds).comp hs
  have main := pair_limit hδ hδ0 (φ := fun n => phi q η (y n)) (fun n => phi_measurable q η _)
    (C := η ^ q / η ^ 2) (fun n u v => phi_bound h0 hq h h1 (hy n) u v)
    (a := dL q z) (b := dR q z) ?_ ?_
  · have rest : Tendsto (fun n => (∫ ξ, (GG q (y n + ξ) - GM q η (y n + ξ)) ∂mu2 (δ n)) / δ n)
        atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => δ n * Cr q η) (fun n => div_nonneg
        (integral_nonneg fun _ => rest_nonneg _) (δ n).2) (fun n => ?_)
        (by simpa using hδr.mul_const (Cr q η))
      have hd : (0 : ℝ) < δ n := hδ n
      rw [div_le_iff₀ hd]
      refine (rest_bound h0 hq h (hδ n) (hy n)).2.trans (le_of_eq (by ring))
    have := main.sub rest
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← sub_div, drift_eq h0 hq h (hδ n) (hy n)]
  · have e1 : ∀ᵐ u : ℝ, u ≠ z.1 := by simp [ae_iff]
    have e2 : ∀ᵐ u : ℝ, u ≠ -z.1 := by simp [ae_iff]
    filter_upwards [e1, e2] with u hu1 hu2 v
    have hv : Tendsto (fun n => ((u, δ n * v) : ℝ × ℝ)) atTop (𝓝 (u, 0)) :=
      tendsto_const_nhds.prodMk_nhds (by simpa using hδr.mul_const v)
    have a := hGM (hz.add hv) (GG_cont q (by simpa using fun h => hu2 (by linarith)) (by simp; linarith))
      (GM_eq2 hq h (by simpa using hzy))
    have b := hGM (hz.sub hv) (GG_cont q (by simpa using fun h => hu1 (by linarith)) (by simp; linarith))
      (GM_eq2 hq h (by simpa using hzy))
    exact hG.sub ((a.add b).div_const 2)
  · have e1 : ∀ᵐ u : ℝ, u ≠ z.2 := by simp [ae_iff]
    have e2 : ∀ᵐ u : ℝ, u ≠ -z.2 := by simp [ae_iff]
    filter_upwards [e1, e2] with v hv1 hv2 u
    have hv : Tendsto (fun n => ((δ n * u, v) : ℝ × ℝ)) atTop (𝓝 (0, v)) :=
      Tendsto.prodMk_nhds (by simpa using hδr.mul_const u) tendsto_const_nhds
    have a := hGM (hz.add hv) (GG_cont' q (by simp; linarith) (by simpa using fun h => hv2 (by linarith)))
      (GM_eq1 hq h (by simpa using hzx))
    have b := hGM (hz.sub hv) (GG_cont' q (by simp; linarith) (by simpa using fun h => hv1 (by linarith)))
      (GM_eq1 hq h (by simpa using hzx))
    exact hG.sub ((a.add b).div_const 2)

end CriticalFK.P156
