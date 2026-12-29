import CriticalFK.P618Green
import CriticalFK.P38CellTransfer
import CriticalFK.P202OneLayer

/-! P618: the exponential identity for one layer with heights `c ± π`, for a bump at 0. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open InteractingSLE.GFF
open scoped ENNReal

namespace CriticalFK.P618
open S10

/-- The bump at 0 with total mass `t`. -/
def tb {U : Window} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall 0 δ ⊆ points U) (t : ℝ) : Test U :=
  (t / (δ ^ 2 * bumpMass)) • (bumpTest (D := U) 0 hδ hB)

section
variable {U : Window} {δ : ℝ} (hδ : 0 < δ) (hB : closedBall 0 δ ⊆ points U) (t : ℝ)

theorem mass_pos (hδ : 0 < δ) : 0 < δ ^ 2 * bumpMass := mul_pos (by positivity) bumpMass_pos

theorem tb_apply (w : ℂ) : tb hδ hB t w = t / (δ ^ 2 * bumpMass) * bumpFun 0 δ w := rfl

theorem tb_nonneg (ht : 0 ≤ t) (w : ℂ) : 0 ≤ tb hδ hB t w := by
  rw [tb_apply]
  exact mul_nonneg (div_nonneg ht (mass_pos hδ).le) (bumpFun_nonneg _ _ _)

theorem integral_tb : ∫ w, tb hδ hB t w = t := by
  simp only [tb_apply]
  rw [integral_const_mul, integral_bumpFun hδ, div_mul_cancel₀ _ (mass_pos hδ).ne']

/-- Normalized variance of the bump on a subset. -/
def nv (δ : ℝ) (O : Set ℂ) : ℝ := greenCov O (bumpFun 0 δ) (bumpFun 0 δ) / (δ ^ 2 * bumpMass) ^ 2

theorem cov_tb (hU : LQGMetric.ZBAdmissible U) {W : Window} (hW : W ≤ U) :
    greenCov (points W) (tb hδ hB t) (tb hδ hB t) = t ^ 2 * nv δ (points W) := by
  have h := Lib.N30_2AmbientCov.ambient_cov_smul_self hU hW (t / (δ ^ 2 * bumpMass)) (bumpTest (D := U) 0 hδ hB)
  refine h.trans ?_
  unfold nv
  rw [div_pow]
  show t ^ 2 / _ * greenCov (points W) (bumpFun 0 δ) (bumpFun 0 δ) = _
  ring

end

/-- Loss of variance through the layer. -/
def loss (U : Window) (δ : ℝ) (A : Layer) : ℝ := nv δ (points U) - nv δ (points U \ A.trace)

theorem loss_nonneg {U : Window} (hU : Bornology.IsBounded (points U)) {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall 0 δ ⊆ points U) (A : Layer) : 0 ≤ loss U δ A := by
  have h := P201.gv_mono hU (P202.offL_le U A) le_rfl (bumpTest (D := U) 0 hδ hB)
  have e : points (P202.offL U A) = points U \ A.trace := P202.points_offL U A
  unfold loss nv
  rw [← sub_div]
  refine div_nonneg (sub_nonneg.2 ?_) (by positivity)
  rw [← e]; exact h

/-- The integrand. -/
def ker (U : Window) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall 0 δ ⊆ points U) (t : ℝ) (A : Layer) : ℝ :=
  Real.exp (t ^ 2 / 2 * loss U δ A) * Real.cos ((∫ w, layerMean U A w * tb hδ hB t w) - c * t)

variable {U : Window} (hU : Bornology.IsBounded (points U)) {c : ℝ} {P : Measure (Fld U × Layer)}
  (hP : TwoValuedCoupling U c Real.pi Real.pi P) {δ : ℝ} (hδ : 0 < δ) (hB : closedBall 0 δ ⊆ points U)
include hU hP

/-- **The exponential identity.** -/
theorem ker_integral (t : ℝ) :
    Integrable (fun x => ker U c hδ hB t x.2) P ∧ ∫ x, ker U c hδ hB t x.2 ∂P = 1 := by
  obtain ⟨hprob, hfst, hae, hchar⟩ := hP
  have hUa := P201.adm hU
  set φ := tb hδ hB t with hφ
  set G := greenCov (points U) φ φ with hG
  let M : Fld U × Layer → ℝ := fun x => ∫ w, layerMean U x.2 w * φ w
  let V : Fld U × Layer → ℝ := fun x => greenCov (points U \ x.2.trace) φ φ
  have h1 : ∫ x, charGaussian (M x) (V x) ∂P = charGaussian (c * t) G := by
    have h := hchar univ MeasurableSet.univ φ
    simp only [preimage_univ, Measure.restrict_univ] at h
    rw [← h, hG]
    have h' := P202.gff_char_const hUa c φ
    rw [integral_tb] at h'
    rw [← h', ← hfst]
    exact (integral_map measurable_fst.aemeasurable
      (Lib.N27_1Fin.cis_cont.comp_aestronglyMeasurable
        (LQGMetric.measurable_distOn_apply φ).aestronglyMeasurable)).symm
  have hcne : charGaussian (c * t) G ≠ 0 := Complex.exp_ne_zero _
  have hi : Integrable (fun x => charGaussian (M x) (V x)) P := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact hcne h1.symm
  have hge : ∀ x, Real.exp (G / 2) * (cis (-(c * t)) * charGaussian (M x) (V x)).re = ker U c hδ hB t x.2 := by
    intro x
    rw [P202.re_shift, ← mul_assoc, ← Real.exp_add]
    unfold ker
    congr 2
    have e1 : G = t ^ 2 * nv δ (points U) := cov_tb hδ hB t hUa le_rfl
    have e2 : V x = t ^ 2 * nv δ (points U \ x.2.trace) := by
      have := cov_tb hδ hB t hUa (P202.offL_le U x.2)
      rwa [P202.points_offL] at this
    rw [e1, e2, loss]; ring
  have hi2 := hi.const_mul (cis (-(c * t)))
  constructor
  · exact (hi2.re.const_mul (Real.exp (G / 2))).congr (ae_of_all _ hge)
  · have e1 : ∫ x, (cis (-(c * t)) * charGaussian (M x) (V x)).re ∂P = Real.exp (-(G / 2)) := by
      have h := Complex.reCLM.integral_comp_comm hi2
      refine Eq.trans h ?_
      show (∫ x, cis (-(c * t)) * charGaussian (M x) (V x) ∂P).re = _
      rw [integral_const_mul, h1, P202.re_shift, sub_self, Real.cos_zero, mul_one]
    calc ∫ x, ker U c hδ hB t x.2 ∂P
        = ∫ x, Real.exp (G / 2) * (cis (-(c * t)) * charGaussian (M x) (V x)).re ∂P :=
          integral_congr_ae (ae_of_all _ fun x => (hge x).symm)
      _ = 1 := by rw [integral_const_mul, e1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

omit hU in
/-- The cosine is at least `cos (π t)`. -/
theorem ker_ge {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∀ᵐ x ∂P, Real.cos (Real.pi * t) * Real.exp (t ^ 2 / 2 * loss U δ x.2) ≤ ker U c hδ hB t x.2 := by
  filter_upwards [hP.2.2.1] with x hx
  have h := P202.abs_mean_sub_le (m := Real.pi) (abs_of_pos Real.pi_pos).le (abs_of_pos Real.pi_pos).le hx.2.2.2 hx.2.1
    (tb_nonneg hδ hB t ht) (integral_tb hδ hB t)
  unfold ker
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.cos_abs ((∫ w, layerMean U x.2 w * tb hδ hB t w) - c * t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [Real.pi_pos]) h

theorem ker_nonneg {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1 / 2) : ∀ᵐ x ∂P, 0 ≤ ker U c hδ hB t x.2 := by
  filter_upwards [ker_ge hP hδ hB ht (by linarith)] with x hx
  refine le_trans (mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (Real.exp_pos _).le) hx <;>
    nlinarith [Real.pi_pos]

/-- 0 is not on the layer. -/
theorem zero_notMem (h0 : (0 : ℂ) ∈ points U) : ∀ᵐ x ∂P, (0 : ℂ) ∉ x.2.trace := by
  have := hP.1
  have hUa := P201.adm hU
  have hne : points U ≠ univ := fun e => by
    rw [e] at hU
    exact NoncompactSpace.noncompact_univ (X := ℂ) (isCompact_of_isClosed_isBounded isClosed_univ hU)
  obtain ⟨R, hR, hRB⟩ := nhds_basis_closedBall.mem_iff.1 (U.isOpen.mem_nhds h0)
  suffices hz : P {x | (0 : ℂ) ∈ x.2.trace} = 0 from measure_eq_zero_iff_ae_notMem.1 hz
  set C := 2 * Real.exp (P202.upC / (2 * Real.pi ^ 2)) with hC
  set g : ℝ → ℝ := fun r => C * Real.exp (-(Real.log (R / (4 * r)) / (128 * Real.pi ^ 2))) with hg
  have h1 : ∀ r, 0 < r → 4 * r < R → P.real {x | (0 : ℂ) ∈ x.2.trace} ≤ g r := by
    intro r hr hrR
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (P202.coupling_hit_le hUa Real.pi_pos
      (abs_of_pos Real.pi_pos).le (abs_of_pos Real.pi_pos).le hP hr hrR hRB hne)
    intro x hx
    exact ⟨0, hx, by simpa using hr⟩
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (C * 0)) := by
    refine Tendsto.const_mul _ (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
    refine Tendsto.atTop_div_const (by positivity) (Real.tendsto_log_atTop.comp ?_)
    refine Tendsto.const_mul_atTop hR (tendsto_inv_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r (hr : (0 : ℝ) < r) => ?_⟩
    · have : Tendsto (fun r : ℝ => 4 * r) (𝓝 0) (𝓝 (4 * 0)) := (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · show (0 : ℝ) < 4 * r; positivity
  rw [mul_zero] at h2
  have h3 : P.real {x | (0 : ℂ) ∈ x.2.trace} ≤ 0 := by
    refine ge_of_tendsto h2 ?_
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show 0 < R / 4 by positivity))]
      with r hr hr'
    exact h1 r hr (by linarith)
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 (le_antisymm h3 measureReal_nonneg)

#print axioms ker_integral
#print axioms ker_ge
#print axioms zero_notMem
end CriticalFK.P618
