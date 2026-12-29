import CriticalFK.S13StatementsReference
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! P310: affine lattice Gaussian sums (U7.4-gaussian and its ratio form).
A lattice sum is the integral of the summand composed with the cell map
`t ↦ ⌊P t⌋`; everything follows by dominated convergence. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace CriticalFK.P310
open CriticalFK.S13

variable {r d : ℕ}

/-- The lattice cell of `t`. -/
def cell (P : ℝ) (t : Fin r → ℝ) : Fin r → ℤ := fun i => ⌊P * t i⌋

/-- Corner of the lattice cell in the scaled coordinates. -/
def corner (P : ℝ) (t : Fin r → ℝ) : Fin r → ℝ := fun i => (cell P t i : ℝ) / P

theorem measurable_cell (P : ℝ) : Measurable (cell (r := r) P) := by
  unfold cell; fun_prop

theorem corner_dist {P : ℝ} (hP : 0 < P) (t : Fin r → ℝ) : ‖t - corner P t‖ ≤ 1 / P := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h1 := Int.floor_le (P * t i)
  have h2 := Int.lt_floor_add_one (P * t i)
  have e : (t - corner P t) i = (P * t i - (⌊P * t i⌋ : ℝ)) / P := by
    simp only [Pi.sub_apply, corner, cell]; field_simp
  rw [e, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hP.le)]
  exact div_le_div_of_nonneg_right (by linarith) hP.le

theorem map_cell {P : ℝ} (hP : 0 < P) :
    (volume : Measure (Fin r → ℝ)).map (cell P) =
      ENNReal.ofReal (P⁻¹ ^ r) • Measure.count := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply (measurable_cell P) (measurableSet_singleton k)]
  have e : cell P ⁻¹' {k} =
      Set.pi univ (fun i => Ico ((k i : ℝ) / P) (((k i : ℝ) + 1) / P)) := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_imp_iff, mem_Ico,
      funext_iff, cell, Int.floor_eq_iff, div_le_iff₀ hP, lt_div_iff₀ hP, mul_comm P]
  rw [e, volume_pi_pi]
  simp only [Real.volume_Ico, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
  have : ∀ i : Fin r, ((k i : ℝ) + 1) / P - (k i : ℝ) / P = P⁻¹ := by
    intro i; field_simp; ring
  simp only [this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

theorem cell_summable {P : ℝ} (hP : 0 < P) {F : (Fin r → ℤ) → ℝ}
    (hF : Integrable (fun t : Fin r → ℝ => F (cell P t))) : Summable F := by
  have h : Integrable F ((volume : Measure (Fin r → ℝ)).map (cell P)) :=
    (integrable_map_measure (Measurable.of_discrete).aestronglyMeasurable
      (measurable_cell P).aemeasurable).2 hF
  rw [map_cell hP, integrable_smul_measure
    (by simpa using pow_pos (inv_pos.2 hP) r) ENNReal.ofReal_ne_top] at h
  exact (integrable_count_iff.1 h).of_norm

/-- A scaled lattice sum is an integral over the cells. -/
theorem cell_integral {P : ℝ} (hP : 0 < P) {F : (Fin r → ℤ) → ℝ}
    (hF : Integrable (fun t : Fin r → ℝ => F (cell P t))) :
    ∫ t : Fin r → ℝ, F (cell P t) = P⁻¹ ^ r * ∑' k, F k := by
  have hs : Integrable F Measure.count := integrable_count_iff.2 (cell_summable hP hF).norm
  have h1 : ∫ t : Fin r → ℝ, F (cell P t) =
      ∫ k, F k ∂((volume : Measure (Fin r → ℝ)).map (cell P)) :=
    (integral_map (measurable_cell P).aemeasurable
      (Measurable.of_discrete).aestronglyMeasurable).symm
  have h2 : ∫ k, F k ∂(Measure.count : Measure (Fin r → ℤ)) = ∑' k, F k := by
    rw [integral_countable hs]
    refine tsum_congr fun k => ?_
    rw [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [h1, map_cell hP, integral_smul_measure, h2,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.2 hP.le) r), smul_eq_mul]

theorem gaussian_pos (m : Fin d → ℝ) (σ : ℝ) (x : Fin d → ℝ) : 0 < gaussian m σ x :=
  Real.exp_pos _

/-- A Gaussian majorant, uniform along convergent parameters and unit shifts. -/
theorem majorant (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    ∃ G : (Fin r → ℝ) → ℝ, Integrable G ∧ ∀ᶠ j in atTop, ∀ t y : Fin r → ℝ,
      ‖t - y‖ ≤ 1 → gaussian (m j) (σ j) (a j + L y) ≤ G t := by
  obtain ⟨K, hK, hA⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  have hK' : (0 : ℝ) < K := hK
  set N : ℝ := 1 + K * (‖m₀ - a₀‖ + 1) with hN
  set S : ℝ := 2 * σ₀ with hS
  have hSp : 0 < S := by positivity
  set b : ℝ := 1 / (4 * K ^ 2 * S ^ 2 * (r + 1)) with hb
  have hbp : 0 < b := by positivity
  refine ⟨fun t => Real.exp (N ^ 2 / (2 * K ^ 2 * S ^ 2)) * ∏ i, Real.exp (-b * t i ^ 2),
    (Integrable.fintype_prod (fun _ => integrable_exp_neg_mul_sq hbp)).const_mul _, ?_⟩
  have e1 : ∀ᶠ j in atTop, ‖m j - a j‖ < ‖m₀ - a₀‖ + 1 :=
    (hm.sub ha).norm.eventually (gt_mem_nhds (lt_add_one _))
  have e2 : ∀ᶠ j in atTop, σ j < S := hσ.eventually (gt_mem_nhds (by linarith))
  have e3 : ∀ᶠ j in atTop, 0 < σ j := hσ.eventually (lt_mem_nhds hσ₀)
  filter_upwards [e1, e2, e3] with j h1 h2 h3 t y hty
  set x := a j + L y with hx
  set Q := ∑ i, (x i - m j i) ^ 2 with hQ
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hq : ‖x - m j‖ ^ 2 ≤ Q := by
    have : ‖x - m j‖ ≤ Real.sqrt Q := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      refine Real.abs_le_sqrt ?_
      exact Finset.single_le_sum (f := fun i => (x i - m j i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
    calc _ ≤ Real.sqrt Q ^ 2 := by gcongr
      _ = Q := Real.sq_sqrt hQ0
  have hy : ‖y‖ ≤ K * ‖L y‖ := by
    simpa [dist_eq_norm] using hA.le_mul_dist y 0
  have hLy : ‖L y‖ ≤ ‖x - m j‖ + ‖m j - a j‖ := by
    have : L y = (x - m j) + (m j - a j) := by rw [hx]; abel
    rw [this]; exact norm_add_le _ _
  have ht : ‖t‖ ≤ N + K * ‖x - m j‖ := by
    have : ‖t‖ ≤ ‖t - y‖ + ‖y‖ := by simpa using norm_add_le (t - y) y
    have : (K : ℝ) * ‖L y‖ ≤ K * (‖x - m j‖ + (‖m₀ - a₀‖ + 1)) := by
      gcongr; linarith
    rw [hN]; nlinarith
  have ht2 : ‖t‖ ^ 2 ≤ 2 * N ^ 2 + 2 * K ^ 2 * Q := by
    have h0 : ‖t‖ ^ 2 ≤ (N + K * ‖x - m j‖) ^ 2 := by gcongr
    have h5 : (K : ℝ) ^ 2 * ‖x - m j‖ ^ 2 ≤ K ^ 2 * Q := by gcongr
    nlinarith [sq_nonneg (N - K * ‖x - m j‖)]
  have hsum : ∑ i, t i ^ 2 ≤ (r + 1) * ‖t‖ ^ 2 := by
    calc ∑ i, t i ^ 2 ≤ ∑ _i : Fin r, ‖t‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]; have := norm_le_pi_norm t i
          rw [Real.norm_eq_abs] at this; gcongr
      _ = r * ‖t‖ ^ 2 := by simp
      _ ≤ _ := by nlinarith [sq_nonneg ‖t‖]
  rw [← Real.exp_sum, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have k1 : Q / (2 * S ^ 2) ≤ Q / (2 * σ j ^ 2) := by gcongr
  have k2 : b * ∑ i, t i ^ 2 ≤ ‖t‖ ^ 2 / (4 * K ^ 2 * S ^ 2) := by
    calc _ ≤ b * ((r + 1) * ‖t‖ ^ 2) := by gcongr
      _ = _ := by rw [hb]; field_simp
  have k3 : ‖t‖ ^ 2 / (4 * K ^ 2 * S ^ 2) ≤
      N ^ 2 / (2 * K ^ 2 * S ^ 2) + Q / (2 * S ^ 2) := by
    calc _ ≤ (2 * N ^ 2 + 2 * K ^ 2 * Q) / (4 * K ^ 2 * S ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  have k4 : ∑ i, -b * t i ^ 2 = -(b * ∑ i, t i ^ 2) := by rw [← Finset.mul_sum]; ring
  rw [k4, neg_div]; linarith

theorem gaussian_tendsto {ι : Type*} {l : Filter ι} {m x : ι → Fin d → ℝ} {σ : ι → ℝ}
    {m₀ x₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hm : Tendsto m l (𝓝 m₀))
    (hσ : Tendsto σ l (𝓝 σ₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun j => gaussian (m j) (σ j) (x j)) l (𝓝 (gaussian m₀ σ₀ x₀)) := by
  refine (Real.continuous_exp.tendsto _).comp (Tendsto.div ?_ ?_ (by positivity))
  · exact (tendsto_finsetSum _ fun i _ =>
      ((tendsto_pi_nhds.1 hx i).sub (tendsto_pi_nhds.1 hm i)).pow 2).neg
  · exact (hσ.pow 2).const_mul 2

/-- Dominated convergence with a bounded continuous weight and moving nodes `y j t → t`. -/
theorem core (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀))
    {h : (Fin d → ℝ) → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ x, |h x| ≤ C)
    {y : ℕ → (Fin r → ℝ) → Fin r → ℝ} (hym : ∀ j, Measurable (y j))
    (hy1 : ∀ᶠ j in atTop, ∀ t, ‖t - y j t‖ ≤ 1)
    (hy : ∀ t, Tendsto (fun j => y j t) atTop (𝓝 t)) :
    (∀ᶠ j in atTop, Integrable fun t =>
      h (a j + L (y j t)) * gaussian (m j) (σ j) (a j + L (y j t))) ∧
    Tendsto (fun j => ∫ t, h (a j + L (y j t)) * gaussian (m j) (σ j) (a j + L (y j t))) atTop
      (𝓝 (∫ t, h (a₀ + L t) * gaussian m₀ σ₀ (a₀ + L t))) := by
  obtain ⟨G, hG, hle⟩ := majorant L hL hσ₀ ha hm hσ
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hgc : ∀ (m : Fin d → ℝ) (σ : ℝ), Continuous (gaussian m σ) := by
    intro m σ; unfold gaussian; fun_prop
  have hmeas : ∀ j, AEStronglyMeasurable (fun t =>
      h (a j + L (y j t)) * gaussian (m j) (σ j) (a j + L (y j t))) volume := fun j =>
    (((hc.mul (hgc (m j) (σ j))).comp (continuous_const.add hLc)).measurable.comp
      (hym j)).aestronglyMeasurable
  have hbd : ∀ᶠ j in atTop, ∀ t,
      ‖h (a j + L (y j t)) * gaussian (m j) (σ j) (a j + L (y j t))‖ ≤ C * G t := by
    filter_upwards [hle, hy1] with j h1 h2 t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (gaussian_pos _ _ _)]
    exact mul_le_mul (hC _) (h1 t _ (h2 t)) (gaussian_pos _ _ _).le ((abs_nonneg _).trans (hC 0))
  refine ⟨hbd.mono fun j hj => (hG.const_mul C).mono' (hmeas j) (ae_of_all _ hj), ?_⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun t => C * G t)
    (Eventually.of_forall hmeas) (hbd.mono fun j hj => ae_of_all _ hj) (hG.const_mul C)
    (ae_of_all _ fun t => ?_)
  have hx : Tendsto (fun j => a j + L (y j t)) atTop (𝓝 (a₀ + L t)) :=
    ha.add ((hLc.tendsto t).comp (hy t))
  exact ((hc.tendsto _).comp hx).mul (gaussian_tendsto hσ₀ hm hσ hx)

theorem corner_props {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) :
    (∀ j, Measurable (corner (r := r) (P j))) ∧
    (∀ᶠ j in atTop, ∀ t : Fin r → ℝ, ‖t - corner (P j) t‖ ≤ 1) ∧
    (∀ t : Fin r → ℝ, Tendsto (fun j => corner (P j) t) atTop (𝓝 t)) := by
  refine ⟨fun j => ?_, ?_, fun t => ?_⟩
  · unfold corner cell; fun_prop
  · filter_upwards [hP.eventually_ge_atTop 1] with j hj t
    exact (corner_dist (by linarith) t).trans ((div_le_one (by linarith)).2 hj)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ?_ (tendsto_const_nhds.div_atTop hP : Tendsto (fun j => 1 / P j) atTop (𝓝 0))
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    rw [norm_sub_rev]; exact corner_dist hj t

/-- Riemann convergence of weighted lattice Gaussian sums along sequences. -/
theorem sum_tendsto (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀))
    {h : (Fin d → ℝ) → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) :
    (∀ᶠ j in atTop, Summable fun k : Fin r → ℤ =>
      h (a j + L (fun i => (k i : ℝ) / P j)) *
        gaussian (m j) (σ j) (a j + L (fun i => (k i : ℝ) / P j))) ∧
    Tendsto (fun j => (P j)⁻¹ ^ r * ∑' k : Fin r → ℤ,
      h (a j + L (fun i => (k i : ℝ) / P j)) *
        gaussian (m j) (σ j) (a j + L (fun i => (k i : ℝ) / P j))) atTop
      (𝓝 (∫ t, h (a₀ + L t) * gaussian m₀ σ₀ (a₀ + L t))) := by
  obtain ⟨p1, p2, p3⟩ := corner_props (r := r) hP
  obtain ⟨hi, ht⟩ := core L hL hσ₀ ha hm hσ hc hC p1 p2 p3
  constructor
  · filter_upwards [hi, hP.eventually_gt_atTop 0] with j h1 h2
    exact cell_summable h2 h1
  · refine ht.congr' ?_
    filter_upwards [hi, hP.eventually_gt_atTop 0] with j h1 h2
    exact cell_integral h2 (F := fun k : Fin r → ℤ =>
      h (a j + L (fun i => (k i : ℝ) / P j)) *
        gaussian (m j) (σ j) (a j + L (fun i => (k i : ℝ) / P j))) h1

theorem affineSum_tendsto (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {P : ℕ → ℝ} (hP : Tendsto P atTop atTop)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    Tendsto (fun j => affineGaussianSum L (P j) (a j) (m j) (σ j)) atTop
      (𝓝 (gaussianNormalizer L a₀ m₀ σ₀)) := by
  simpa [affineGaussianSum, gaussianNormalizer] using
    (sum_tendsto L hL hP hσ₀ ha hm hσ (h := fun _ => 1) continuous_const (C := 1) (by simp)).2

theorem normalizer_tendsto (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    {a m : ℕ → Fin d → ℝ} {σ : ℕ → ℝ} {a₀ m₀ : Fin d → ℝ} {σ₀ : ℝ} (hσ₀ : 0 < σ₀)
    (ha : Tendsto a atTop (𝓝 a₀)) (hm : Tendsto m atTop (𝓝 m₀))
    (hσ : Tendsto σ atTop (𝓝 σ₀)) :
    Tendsto (fun j => gaussianNormalizer L (a j) (m j) (σ j)) atTop
      (𝓝 (gaussianNormalizer L a₀ m₀ σ₀)) := by
  simpa [gaussianNormalizer] using
    (core L hL hσ₀ ha hm hσ (h := fun _ => 1) continuous_const (C := 1) (by simp)
      (y := fun _ t => t) (fun _ => measurable_id) (by simp) (fun _ => tendsto_const_nhds)).2

theorem gaussian_integrable (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    (a m : Fin d → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable fun t => gaussian m σ (a + L t) := by
  obtain ⟨_, h⟩ := (core L hL (a := fun _ => a) (m := fun _ => m) (σ := fun _ => σ) hσ
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (h := fun _ => 1)
    continuous_const (C := 1) (by simp) (y := fun _ t => t) (fun _ => measurable_id)
    (by simp) (fun _ => tendsto_const_nhds)).1.exists
  simpa using h

theorem normalizer_pos (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    (a m : Fin d → ℝ) {σ : ℝ} (hσ : 0 < σ) : 0 < gaussianNormalizer L a m σ := by
  refine (integral_pos_iff_support_of_nonneg (fun t => (gaussian_pos m σ _).le)
    (gaussian_integrable L hL a m hσ)).2 ?_
  have : Function.support (fun t => gaussian m σ (a + L t)) = univ :=
    eq_univ_of_forall fun t => (gaussian_pos m σ _).ne'
  rw [this]; exact isOpen_univ.measure_pos _ univ_nonempty

end CriticalFK.P310
