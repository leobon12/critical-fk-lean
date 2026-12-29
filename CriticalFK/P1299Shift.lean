import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! A Gaussian law is determined by its shifts. The densities and means which are used
in the convergence theorem of `P1299Limit`. The variance of coordinate i is 2 s_i. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1299

variable {ι : Type} [Fintype ι]

/-- The unnormalized Gaussian density with variances 2 s. -/
def dens (s z : ι → ℝ) : ℝ := Real.exp (-∑ i, z i ^ 2 / (4 * s i))

/-- The factor by which a shift by h changes the density. -/
def ratio (s h z : ι → ℝ) : ℝ := Real.exp (-∑ i, (2 * z i * h i + h i ^ 2) / (4 * s i))

theorem dens_pos (s z : ι → ℝ) : 0 < dens s z := Real.exp_pos _
theorem ratio_pos (s h z : ι → ℝ) : 0 < ratio s h z := Real.exp_pos _

theorem ratio_eq (s h z : ι → ℝ) : ratio s h z = dens s (z + h) / dens s z := by
  rw [ratio, dens, dens, ← Real.exp_sub]
  congr 1
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem ratio_neg_cancel (s h z : ι → ℝ) : ratio s h (z - h) * ratio s (-h) z = 1 := by
  rw [ratio_eq, ratio_eq, sub_add_cancel, ← sub_eq_add_neg]
  field_simp [(dens_pos s z).ne', (dens_pos s (z - h)).ne']

/-- Standard Gaussian weight and its total mass. -/
def std (ξ : ι → ℝ) : ℝ := Real.exp (-∑ i, ξ i ^ 2 / 2)

theorem std_pos (ξ : ι → ℝ) : 0 < std ξ := Real.exp_pos _

theorem gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : ι → ℝ => Real.exp (-∑ i, b * z i ^ 2)) := by
  have h := Integrable.fintype_prod (μ := fun _ : ι => (volume : Measure ℝ))
    (f := fun _ x => Real.exp (-b * x ^ 2)) (fun _ => integrable_exp_neg_mul_sq hb)
  refine h.congr (.of_forall fun z => ?_)
  simp only [← Real.exp_sum]
  congr 1
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem std_integrable : Integrable (std (ι := ι)) := by
  refine (gauss_integrable (ι := ι) (b := 1/2) (by norm_num)).congr (.of_forall fun z => ?_)
  simp only [std]
  congr 2
  exact Finset.sum_congr rfl fun i _ => by ring

variable (ι) in
def stdMass : ℝ := ∫ ξ : ι → ℝ, std ξ

theorem stdMass_pos : 0 < stdMass ι :=
  (integral_pos_iff_support_of_nonneg (fun ξ => (std_pos ξ).le) std_integrable).2 (by
    have : Function.support (std (ι := ι)) = univ := eq_univ_of_forall fun ξ => (std_pos ξ).ne'
    rw [this]
    exact isOpen_univ.measure_pos _ univ_nonempty)

/-- Diagonal scaling, with the convention √(2 s) = 0 for negative s. -/
def scale (s ξ : ι → ℝ) : ι → ℝ := fun i => Real.sqrt (2 * s i) * ξ i

omit [Fintype ι] in
theorem scale_continuous : Continuous fun p : (ι → ℝ) × (ι → ℝ) => scale p.1 p.2 := by
  unfold scale; fun_prop

theorem scaled_integral {s : ι → ℝ} (hs : ∀ i, 0 < s i) (g : (ι → ℝ) → ℝ) :
    ∫ z, g z = (∏ i, Real.sqrt (2 * s i)) * ∫ ξ, g (scale s ξ) := by
  classical
  have hd : ∀ i, 0 < Real.sqrt (2 * s i) := fun i => Real.sqrt_pos.2 (by linarith [hs i])
  have hp : 0 < ∏ i, Real.sqrt (2 * s i) := Finset.prod_pos fun i _ => hd i
  have hdet : (Matrix.diagonal fun i => Real.sqrt (2 * s i)).det ≠ 0 := by
    rw [Matrix.det_diagonal]; exact hp.ne'
  have h := Real.smul_map_diagonal_volume_pi hdet
  have he : (Matrix.toLin' (Matrix.diagonal fun i => Real.sqrt (2 * s i)) : (ι → ℝ) → ι → ℝ) =
      scale s := by
    funext ξ i
    simp [scale, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  rw [he, Matrix.det_diagonal, abs_of_pos hp] at h
  have hemb : MeasurableEmbedding (scale s) := by
    let e : (ι → ℝ) ≃ₜ (ι → ℝ) :=
      Homeomorph.piCongrRight fun i => Homeomorph.mulLeft₀ (Real.sqrt (2 * s i)) (hd i).ne'
    have : (e : (ι → ℝ) → ι → ℝ) = scale s := rfl
    rw [← this]
    exact e.measurableEmbedding
  conv_lhs => rw [← h]
  rw [integral_smul_measure, hemb.integral_map, ENNReal.toReal_ofReal hp.le, smul_eq_mul]

theorem dens_scale {s : ι → ℝ} (hs : ∀ i, 0 < s i) (ξ : ι → ℝ) :
    dens s (scale s ξ) = std ξ := by
  unfold dens std scale
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_pow, Real.sq_sqrt (by linarith [hs i])]
  have := (hs i).ne'
  field_simp
  ring

/-- The mean of f under the centred Gaussian law with variances 2 s. -/
def mean (s : ι → ℝ) (f : (ι → ℝ) → ℝ) : ℝ := (stdMass ι)⁻¹ * ∫ ξ, f (scale s ξ) * std ξ

theorem integral_dens {s : ι → ℝ} (hs : ∀ i, 0 < s i) (f : (ι → ℝ) → ℝ) :
    ∫ z, f z * dens s z = mean s f * ∫ z, dens s z := by
  rw [scaled_integral hs, scaled_integral hs (dens s)]
  simp only [dens_scale hs, mean]
  change _ = _ * (_ * stdMass ι)
  field_simp [(stdMass_pos (ι := ι)).ne']

theorem mean_const (s : ι → ℝ) (a : ℝ) : mean s (fun _ => a) = a := by
  unfold mean
  rw [integral_const_mul]
  change _ * (a * stdMass ι) = a
  field_simp [(stdMass_pos (ι := ι)).ne']

theorem dens_le {s : ι → ℝ} {K : ℝ} (hs : ∀ i, 0 < s i) (hK : ∀ i, s i ≤ K) (z : ι → ℝ) :
    dens s z ≤ Real.exp (-∑ i, (4 * K)⁻¹ * z i ^ 2) := by
  unfold dens
  refine Real.exp_le_exp.2 (neg_le_neg (Finset.sum_le_sum fun i _ => ?_))
  rw [div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact inv_anti₀ (by linarith [hs i]) (by linarith [hK i])

theorem dens_integrable {s : ι → ℝ} (hs : ∀ i, 0 < s i) : Integrable (dens s) := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ i, s i ≤ K := ⟨∑ i, s i, fun i =>
    Finset.single_le_sum (fun j _ => (hs j).le) (Finset.mem_univ i)⟩
  by_cases hι : Nonempty ι
  · obtain ⟨i⟩ := hι
    have hK0 : 0 < K := (hs i).trans_le (hK i)
    refine (gauss_integrable (ι := ι) (b := (4 * K)⁻¹) (by positivity)).mono'
      (Continuous.aestronglyMeasurable (by unfold dens; fun_prop)) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (dens_pos s z).le]
    exact dens_le hs hK z
  · have := not_nonempty_iff.1 hι
    refine (std_integrable (ι := ι)).congr (.of_forall fun z => ?_)
    simp [std, dens]

/-- The tail of the densities is small, uniformly for bounded variances. -/
theorem tail_small {K : ℝ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ s : ι → ℝ, (∀ i, 0 < s i) → (∀ i, s i ≤ K) →
      ∫ z in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, dens s z ≤ ε := by
  let G : (ι → ℝ) → ℝ := fun z => Real.exp (-∑ i, (4 * K)⁻¹ * z i ^ 2)
  have hG : Integrable G := gauss_integrable (by positivity)
  have hlim : Tendsto (fun n : ℕ => ∫ z in (Metric.closedBall (0 : ι → ℝ) n)ᶜ, G z) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := volume) (f := G)
      (s := fun n : ℕ => (Metric.closedBall (0 : ι → ℝ) n)ᶜ)
      (fun n => Metric.isClosed_closedBall.measurableSet.compl)
      (fun a b hab => compl_subset_compl.2 (Metric.closedBall_subset_closedBall (by exact_mod_cast hab)))
      ⟨0, hG.integrableOn⟩
    have h0 : ⋂ n : ℕ, (Metric.closedBall (0 : ι → ℝ) n)ᶜ = ∅ := by
      rw [← compl_iUnion, Metric.iUnion_closedBall_nat, compl_univ]
    rwa [h0, setIntegral_empty] at h
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n, fun R hR s hs hsK => ?_⟩
  refine le_trans ?_ hn.le
  calc ∫ z in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, dens s z
      ≤ ∫ z in (Metric.closedBall (0 : ι → ℝ) R)ᶜ, G z :=
        setIntegral_mono (dens_integrable hs).integrableOn hG.integrableOn fun z => dens_le hs hsK z
    _ ≤ ∫ z in (Metric.closedBall (0 : ι → ℝ) n)ᶜ, G z :=
        setIntegral_mono_set hG.integrableOn (.of_forall fun z => (Real.exp_pos _).le)
          (.of_forall (compl_subset_compl.2 (Metric.closedBall_subset_closedBall hR)))

theorem dens_continuous (s : ι → ℝ) : Continuous (dens s) := by unfold dens; fun_prop

/-- Bound of the shift factor when variances are not small and z is bounded. -/
theorem ratio_le {s h z : ι → ℝ} {K : ℝ} (hK : 0 < K) (hs : ∀ i, K⁻¹ ≤ s i)
    (hz : ∀ i, |z i| ≤ K) : ratio s h z ≤ Real.exp (∑ i, K * K * |h i|) := by
  unfold ratio
  rw [← Finset.sum_neg_distrib]
  refine Real.exp_le_exp.2 (Finset.sum_le_sum fun i _ => ?_)
  have h0 : 0 < s i := (inv_pos.2 hK).trans_le (hs i)
  have h1 : 1 ≤ K * s i := by
    have := mul_le_mul_of_nonneg_left (hs i) hK.le
    rwa [mul_inv_cancel₀ hK.ne'] at this
  have h2 : -(z i * h i) ≤ K * |h i| := by
    calc -(z i * h i) ≤ |z i * h i| := neg_le_abs _
      _ = |z i| * |h i| := abs_mul _ _
      _ ≤ K * |h i| := mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
  have h3 : 0 ≤ K * |h i| := by positivity
  rw [← neg_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (h i), mul_le_mul_of_nonneg_left h1 h3]

theorem dens_ge {s z : ι → ℝ} {K : ℝ} (hK : 0 < K) (hs : ∀ i, K⁻¹ ≤ s i)
    (hz : ∀ i, |z i| ≤ 1) : Real.exp (-(Fintype.card ι * K)) ≤ dens s z := by
  unfold dens
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  calc ∑ i, z i ^ 2 / (4 * s i) ≤ ∑ _i : ι, K := Finset.sum_le_sum fun i _ => by
        have h0 : 0 < s i := (inv_pos.2 hK).trans_le (hs i)
        have h1 : 1 ≤ K * s i := by
          have := mul_le_mul_of_nonneg_left (hs i) hK.le
          rwa [mul_inv_cancel₀ hK.ne'] at this
        have h2 : z i ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hz i)
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = _ := by simp

theorem mean_continuous {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {s : X → ι → ℝ} (hs : Continuous s)
    {f : X × (ι → ℝ) → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ p, |f p| ≤ C) :
    Continuous fun x => mean (s x) fun z => f (x, z) := by
  unfold mean
  have hc : Continuous fun p : X × (ι → ℝ) => f (p.1, scale (s p.1) p.2) :=
    hf.comp (continuous_fst.prodMk
      (scale_continuous.comp ((hs.comp continuous_fst).prodMk continuous_snd)))
  have hstd : Continuous (std (ι := ι)) := by unfold std; fun_prop
  refine continuous_const.mul (continuous_of_dominated (bound := fun ξ => C * std ξ)
    (fun x => ?_) (fun x => .of_forall fun ξ => ?_) (std_integrable.const_mul C)
    (.of_forall fun ξ => ?_))
  · exact ((hc.comp (Continuous.prodMk_right x)).mul hstd).aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (std_pos ξ).le]
    exact mul_le_mul_of_nonneg_right (hC _) (std_pos ξ).le
  · exact (hc.comp (Continuous.prodMk_left ξ)).mul continuous_const

theorem mean_abs_le (s : ι → ℝ) {f : (ι → ℝ) → ℝ} {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    |mean s f| ≤ C := by
  unfold mean
  have h : |∫ ξ, f (scale s ξ) * std ξ| ≤ C * stdMass ι := by
    rw [← Real.norm_eq_abs, stdMass, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((std_integrable (ι := ι)).const_mul C) (.of_forall fun ξ => ?_)
    rw [norm_mul, Real.norm_of_nonneg (std_pos ξ).le]
    exact mul_le_mul_of_nonneg_right (hC _) (std_pos ξ).le
  rw [abs_mul, abs_of_pos (inv_pos.2 (stdMass_pos (ι := ι))), inv_mul_le_iff₀ stdMass_pos,
    mul_comm (stdMass ι)]
  exact h

#print axioms tail_small
end CriticalFK.P1299
