import CriticalFK.P1143Green
import CriticalFK.P201Splice

/-! P1143: the remainder off a cell converges almost surely, on an admissible window; as in
P201Limit, with the square integral bound on the support of the test. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one map_eq_gff)
open scoped ENNReal NNReal

namespace CriticalFK.P1143
open P201 (gv Cut near rem nearV near_apply rem_apply rem_add_near cut_off rem_off sq_int mul_int
  cut_sq near_lim rem_lim abs_rem_le gv_neg gv_smul gv_congr second_moment meas_ev exists_cut
  Chars Reveals coe_up res_ap res_meas res_near charG_cont charG_add cis_add factor_all norm_charG
  meas_eq)
open P201.Adm (gv_nonneg gv_mono)

variable {U V W D : Window} {χ : ℕ → ℂ → ℝ}

theorem rem_zero (h : Cut V χ) (φ : Test U) (j : ℕ) {z : ℂ} (hz : z ∉ tsupport (φ : ℂ → ℝ)) :
    rem h φ j z = 0 := by
  rw [rem_apply, image_eq_zero_of_notMem_tsupport hz]; ring

section
variable (hU : LQGMetric.ZBAdmissible U)
include hU

theorem gv_rem (h : Cut V χ) (φ : Test U) (hV : V ≤ U) {A : Window} (hA : A ≤ V) :
    Tendsto (fun j => gv (A : Set ℂ) (rem h φ j)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hP⟩ := gv_le_l2 hU φ.hasCompactSupport.isCompact
  have h1 := (cut_sq h φ).const_mul C
  rw [mul_zero] at h1
  refine squeeze_zero (fun j => gv_nonneg hU (hA.trans hV) _) (fun j => ?_) h1
  exact (gv_mono hU hA hV _).trans (hP V hV _ fun z hz => rem_zero h φ j hz)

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
  obtain ⟨C, hC, hP⟩ := gv_le_l2 hU φ.hasCompactSupport.isCompact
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
      refine (hP W hW δ fun z hz => by
        show rem h φ i z - rem h φ j z = 0
        rw [rem_zero h φ i hz, rem_zero h φ j hz, sub_zero]).trans_eq ?_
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
end CriticalFK.P1143
