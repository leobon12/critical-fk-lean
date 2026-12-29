import CriticalFK.P201Cut
import CriticalFK.P201Moment

/-! P201: the part of a Gaussian field outside a cell, as an almost sure limit along cutoffs. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped ENNReal NNReal

namespace CriticalFK.P201

variable {U V W : Window} {χ : ℕ → ℂ → ℝ}

/-- The part of the test near the cell `V` and the remainder. -/
def near (h : Cut V χ) (φ : Test U) (j : ℕ) : Test U := mulT (χ j) (h.smooth j) φ
def rem (h : Cut V χ) (φ : Test U) (j : ℕ) : Test U := φ - near h φ j

theorem near_apply (h : Cut V χ) (φ : Test U) (j : ℕ) (z : ℂ) : near h φ j z = χ j z * φ z := rfl
theorem rem_apply (h : Cut V χ) (φ : Test U) (j : ℕ) (z : ℂ) :
    rem h φ j z = φ z - χ j z * φ z := rfl
theorem rem_add_near (h : Cut V χ) (φ : Test U) (j : ℕ) : rem h φ j + near h φ j = φ := by
  simp [rem]

/-- The near part as a test on the cell. -/
def nearV (h : Cut V χ) (φ : Test U) (j : ℕ) : Test V :=
  ⟨fun z => χ j z * φ z, (h.smooth j).mul φ.contDiff, φ.hasCompactSupport.mul_left,
    (tsupport_mul_subset_left).trans (h.supp j)⟩

theorem cut_off (h : Cut V χ) (j : ℕ) {z : ℂ} (hz : z ∉ (V : Set ℂ)) : χ j z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hh => hz (h.supp j hh)

theorem rem_off (h : Cut V χ) (φ : Test U) (j : ℕ) {z : ℂ} (hz : z ∉ (V : Set ℂ)) :
    rem h φ j z = φ z := by rw [rem_apply, cut_off h j hz]; ring

theorem abs_near_le (h : Cut V χ) (φ : Test U) (j : ℕ) (z : ℂ) : |near h φ j z| ≤ |φ z| := by
  rw [near_apply, abs_mul, abs_of_nonneg (h.nonneg j z)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h.le_one j z)

theorem abs_rem_le (h : Cut V χ) (φ : Test U) (j : ℕ) (z : ℂ) : |rem h φ j z| ≤ |φ z| := by
  have e : rem h φ j z = (1 - χ j z) * φ z := by rw [rem_apply]; ring
  rw [e, abs_mul, abs_of_nonneg (by linarith [h.le_one j z])]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [h.nonneg j z])

theorem test_int (φ : Test U) : Integrable (fun z => φ z) :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem mul_int {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B) (φ : Test U) :
    Integrable fun z => m z * φ z :=
  (test_int φ).bdd_mul hm.aestronglyMeasurable (ae_of_all _ fun z => hB z)

theorem cut_sq (h : Cut V χ) (φ : Test U) :
    Tendsto (fun j => ∫ z in (V : Set ℂ), rem h φ j z ^ 2) atTop (𝓝 0) := by
  have : Tendsto (fun j => ∫ z in (V : Set ℂ), rem h φ j z ^ 2) atTop
      (𝓝 (∫ z in (V : Set ℂ), (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun j => ((rem h φ j).continuous.pow 2).aestronglyMeasurable)
      (sq_int φ.continuous φ.hasCompactSupport).integrableOn
      (fun j => ae_of_all _ fun z => ?_) ?_
    · rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_rem_le h φ j z) 2).trans_eq (sq_abs _)
    · filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h.event z hz] with j hj
      rw [rem_apply, hj]; ring
  simpa using this

theorem near_lim (h : Cut V χ) (φ : Test U) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) : Tendsto (fun j => ∫ z, m z * near h φ j z) atTop
      (𝓝 (∫ z, (V : Set ℂ).indicator (fun z => m z * φ z) z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => B * |φ z|)
    (fun j => (hm.mul (near h φ j).continuous.measurable).aestronglyMeasurable)
    ((test_int φ).abs.const_mul _) (fun j => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB z) (abs_near_le h φ j z) (abs_nonneg _) ((abs_nonneg _).trans (hB z))
  · refine tendsto_const_nhds.congr' ?_
    by_cases hz : z ∈ (V : Set ℂ)
    · filter_upwards [h.event z hz] with j hj
      rw [indicator_of_mem hz, near_apply, hj, one_mul]
    · filter_upwards with j
      rw [indicator_of_notMem hz, near_apply, cut_off h j hz]; ring

theorem rem_lim (h : Cut V χ) (φ : Test U) {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ}
    (hB : ∀ z, |m z| ≤ B) : Tendsto (fun j => ∫ z, m z * rem h φ j z) atTop
      (𝓝 (∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z)) := by
  have h1 := (tendsto_const_nhds (x := ∫ z, m z * φ z)).sub (near_lim h φ hm hB)
  have hi := mul_int hm hB φ
  have e : ∫ z, (V : Set ℂ)ᶜ.indicator (fun z => m z * φ z) z =
      (∫ z, m z * φ z) - ∫ z, (V : Set ℂ).indicator (fun z => m z * φ z) z := by
    rw [integral_indicator V.isOpen.measurableSet, integral_indicator V.isOpen.measurableSet.compl]
    linarith [integral_add_compl V.isOpen.measurableSet hi]
  rw [e]
  refine h1.congr fun j => ?_
  rw [← integral_sub hi (mul_int hm hB _)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [rem_apply, near_apply]; ring)

section
variable (hU : Bornology.IsBounded (points U))
include hU

theorem gv_rem (h : Cut V χ) (φ : Test U) (hV : V ≤ U) {A : Window} (hA : A ≤ V) :
    Tendsto (fun j => gv (A : Set ℂ) (rem h φ j)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := gv_le_l2 hU
  have h1 := (cut_sq h φ).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => gv_nonneg hU (hA.trans hV) _) (fun j => ?_) h1
  exact (gv_mono hU hA hV _).trans (hP V hV _)

theorem gv_near (h : Cut V χ) (φ : Test U) (hV : V ≤ U) {A : Window} (hA : A ≤ V) :
    Tendsto (fun j => gv (A : Set ℂ) (near h φ j)) atTop (𝓝 (gv (A : Set ℂ) φ)) := by
  have h1 : Tendsto (fun j => gv (A : Set ℂ) (-rem h φ j)) atTop (𝓝 0) := by
    simpa only [gv_neg] using gv_rem hU h φ hV hA
  refine (gv_tendsto hU (hA.trans hV) φ h1).congr fun j => ?_
  congr 1; simp [rem]

/-- **The remainder converges almost surely**, for a suitable choice of the cutoffs. -/
theorem exists_limit {κ : Measure (Fld U)} [IsProbabilityMeasure κ] (hW : W ≤ U) (hVW : V ≤ W)
    {m : ℂ → ℝ} (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B)
    (hκ : ∀ φ : Test U, ∫ T, cis (T φ) ∂κ = charGaussian (∫ z, m z * φ z) (gv (W : Set ℂ) φ))
    (φ : Test U) : ∃ (χ : ℕ → ℂ → ℝ) (h : Cut V χ) (X : Fld U → ℝ), Measurable X ∧
      ∀ᵐ T ∂κ, Tendsto (fun j => T (rem h φ j)) atTop (𝓝 (X T)) := by
  obtain ⟨χ, h⟩ := exists_cut V
  have hV : V ≤ U := hVW.trans hW
  have hmom : ∀ ψ : Test U, MemLp (fun T : Fld U => T ψ) 2 κ ∧
      ∫ T : Fld U, T ψ ^ 2 ∂κ = gv (W : Set ℂ) ψ + (∫ z, m z * ψ z) ^ 2 := fun ψ => by
    refine second_moment (meas_ev ψ) (gv_nonneg hU hW ψ) fun t => ?_
    have h1 := hκ (t • ψ)
    rw [gv_smul] at h1
    have e : ∫ z, m z * (t • ψ : Test U) z = t * ∫ z, m z * ψ z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by
        show m z * (t * ψ z) = _; ring)
    rw [e] at h1
    rw [← h1]
    exact integral_congr_ae (ae_of_all _ fun T => by simp)
  obtain ⟨C, hC, hP⟩ := gv_le_l2 hU
  let Y : ℕ → Lp ℝ 2 κ := fun j => (hmom (rem h φ j)).1.toLp _
  set e : ℕ → ℝ := fun j => ∫ z in (V : Set ℂ), rem h φ j z ^ 2
  set a : ℕ → ℝ := fun j => ∫ z, m z * rem h φ j z
  have ha : CauchySeq a := (rem_lim h φ hm hB).cauchySeq
  have hnorm : ∀ i j, ‖Y i - Y j‖ ^ 2 ≤ 2 * C * (e i + e j) + (a i - a j) ^ 2 := by
    intro i j
    set δ : Test U := rem h φ i - rem h φ j with hδ
    have h1 : Y i - Y j = (hmom δ).1.toLp _ := by
      rw [← MemLp.toLp_sub]
      refine MemLp.toLp_congr _ _ (ae_of_all _ fun T => ?_)
      show T _ - T _ = T δ
      rw [hδ, map_sub]
    have h2 : ‖(hmom δ).1.toLp _‖ ^ 2 = ∫ T : Fld U, T δ ^ 2 ∂κ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hmom δ).1.coeFn_toLp] with T hT
      rw [hT]; simp [sq]
    rw [h1, h2, (hmom δ).2]
    have h3 : ∫ z, m z * δ z = a i - a j := by
      rw [← integral_sub (mul_int hm hB _) (mul_int hm hB _)]
      exact integral_congr_ae (ae_of_all _ fun z => by
        show m z * (rem h φ i z - rem h φ j z) = _; ring)
    rw [h3]
    have hV' := V.isOpen.measurableSet
    have h4 : gv (W : Set ℂ) δ ≤ C * ∫ z in (V : Set ℂ), δ z ^ 2 := by
      refine (hP W hW δ).trans_eq ?_
      congr 1
      refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero W.isOpen.measurableSet hVW fun z hz => ?_)
      show (rem h φ i z - rem h φ j z) ^ 2 = 0
      rw [rem_off h φ i hz.2, rem_off h φ j hz.2]; ring
    have hi : ∀ j, IntegrableOn (fun z => rem h φ j z ^ 2) (V : Set ℂ) := fun j =>
      (sq_int (rem h φ j).continuous (rem h φ j).hasCompactSupport).integrableOn
    have h5 : ∫ z in (V : Set ℂ), δ z ^ 2 ≤ 2 * (e i + e j) := by
      rw [← integral_add (hi i) (hi j), ← integral_const_mul]
      refine integral_mono (sq_int δ.continuous δ.hasCompactSupport).integrableOn
        (((hi i).add (hi j)).const_mul 2) fun z => ?_
      show (rem h φ i z - rem h φ j z) ^ 2 ≤ 2 * (rem h φ i z ^ 2 + rem h φ j z ^ 2)
      nlinarith [sq_nonneg (rem h φ i z + rem h φ j z)]
    nlinarith [mul_le_mul_of_nonneg_left h5 hC.le]
  have hY : CauchySeq Y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have he : Tendsto e atTop (𝓝 0) := cut_sq h φ
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (he.eventually_lt_const
      (show (0 : ℝ) < ε ^ 2 / (16 * C) by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 ha (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun i hi j hj => ?_⟩
    have b1 := hN₁ i ((le_max_left _ _).trans hi)
    have b2 := hN₁ j ((le_max_left _ _).trans hj)
    have b3 := hN₂ i ((le_max_right _ _).trans hi) j ((le_max_right _ _).trans hj)
    rw [Real.dist_eq] at b3
    have b4 : (a i - a j) ^ 2 < (ε / 2) ^ 2 := sq_lt_sq' (by linarith [(abs_lt.1 b3).1]) (abs_lt.1 b3).2
    rw [dist_eq_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hnorm i j).trans_lt ?_)
    rw [lt_div_iff₀ (by positivity)] at b1 b2
    nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hY
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have h' : Cut V fun j => χ (ns j) :=
    ⟨fun j => h.smooth _, fun j => h.supp _, fun j => h.nonneg _, fun j => h.le_one _,
      fun z hz => hns.tendsto_atTop.eventually (h.event z hz)⟩
  refine ⟨_, h', (Lp.aestronglyMeasurable L).aemeasurable.mk _,
    (Lp.aestronglyMeasurable L).aemeasurable.measurable_mk, ?_⟩
  have h6 : ∀ᵐ T ∂κ, ∀ j, Y (ns j) T = T (rem h φ (ns j)) :=
    ae_all_iff.2 fun j => (hmom (rem h φ (ns j))).1.coeFn_toLp
  filter_upwards [hae, h6, (Lp.aestronglyMeasurable L).aemeasurable.ae_eq_mk] with T h1 h2 h3
  rw [← h3]
  exact h1.congr fun j => h2 j

end
end CriticalFK.P201
