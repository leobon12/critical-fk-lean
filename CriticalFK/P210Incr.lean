import CriticalFK.P210Couple
import CriticalFK.P210Meas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! P210 (Lemma 6.5): the means of depth `n` have orthogonal increments, so for almost every
sample and almost every point the increments tend to zero. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N4_5K (gCF)

/-- A mean read from characteristic functions near zero. -/
theorem mean_of_char {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X m g : Ω → ℝ} (hX : Integrable X P) {a b : ℝ}
    (hm : ∀ᵐ ω ∂P, |m ω| ≤ a) (hg : ∀ᵐ ω ∂P, |g ω| ≤ b)
    (hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun ω => Complex.exp (Complex.I * ((t * m ω : ℝ) : ℂ) - ((1 / 2 * (t ^ 2 * g ω) : ℝ) : ℂ))) P)
    (h : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) ∂P = ∫ ω, Complex.exp (Complex.I * ((t * m ω : ℝ) : ℂ) - ((1 / 2 * (t ^ 2 * g ω) : ℝ) : ℂ)) ∂P) :
    ∫ ω, X ω ∂P = ∫ ω, m ω ∂P := by
  let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : ∀ k, 0 < t k := fun k => by show 0 < 1 / ((k : ℝ) + 1); positivity
  have ht1 : ∀ k, t k ≤ 1 := fun k => by show 1 / ((k : ℝ) + 1) ≤ 1; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have htn : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun k => (ht0 k).ne'⟩
  have lim : ∀ x y : ℝ, Tendsto (fun k => ((t k : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t k * x : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * y) : ℝ) : ℂ)) - 1)) atTop (𝓝 (Complex.I * (x : ℂ))) := by
    intro x y
    have hd : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((s * x : ℝ) : ℂ) - ((1 / 2 * (s ^ 2 * y) : ℝ) : ℂ))) (Complex.I * (x : ℂ)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => ((s * x : ℝ) : ℂ)) (x : ℂ) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const x).ofReal_comp; simpa using this
      have h2 : HasDerivAt (fun s : ℝ => ((1 / 2 * (s ^ 2 * y) : ℝ) : ℂ)) 0 0 := by
        have := (((hasDerivAt_pow 2 (0 : ℝ)).mul_const y).const_mul (1 / 2)).ofReal_comp; simpa using this
      have h3 := ((h1.const_mul Complex.I).sub h2).cexp
      simpa using h3
    have h4 := hd.tendsto_slope_zero.comp htn
    refine h4.congr fun k => ?_
    simp [Complex.real_smul]
  have l1 : Tendsto (fun k => ∫ ω, ((t k : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t k * X ω : ℝ) : ℂ)) - 1) ∂P) atTop (𝓝 (∫ ω, Complex.I * (X ω : ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => ‖X ω‖) (fun k => ?_) hX.norm (fun k => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · have h1 : AEStronglyMeasurable (fun ω => ((t k * X ω : ℝ) : ℂ)) P := Complex.continuous_ofReal.comp_aestronglyMeasurable (hX.1.const_mul _)
      exact ((Complex.continuous_exp.comp_aestronglyMeasurable (h1.const_mul _)).sub aestronglyMeasurable_const).const_mul _
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht0 k).le]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t k * X ω)
      rw [norm_mul, Real.norm_of_nonneg (ht0 k).le] at this
      rw [inv_mul_le_iff₀ (ht0 k)]; exact this
    · simpa using lim (X ω) 0
  have l2 : Tendsto (fun k => ∫ ω, ((t k : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t k * m ω : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * g ω) : ℝ) : ℂ)) - 1) ∂P) atTop (𝓝 (∫ ω, Complex.I * (m ω : ℂ) ∂P)) := by
    have hev : ∀ᶠ k in atTop, t k * (|a| + |b|) ≤ 1 := by
      have := ht.mul_const (|a| + |b|); rw [zero_mul] at this
      exact this.eventually (eventually_le_nhds one_pos)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * (|a| + |b|)) (Eventually.of_forall fun k => ((hmeas _).sub aestronglyMeasurable_const).const_mul _)
      (hev.mono fun k hk => ?_) (integrable_const _) (ae_of_all _ fun ω => lim _ _)
    filter_upwards [hm, hg] with ω h1 h2
    have h3 : ‖Complex.I * ((t k * m ω : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * g ω) : ℝ) : ℂ)‖ ≤ t k * (|a| + |b|) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (ht0 k),
        abs_of_nonneg (sq_nonneg (t k)), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have a1 := h1.trans (le_abs_self a)
      have a2 := h2.trans (le_abs_self b)
      have a3 : t k ^ 2 ≤ t k := by nlinarith [ht0 k, ht1 k]
      have a4 : t k ^ 2 * |g ω| ≤ t k * |b| := mul_le_mul a3 a2 (abs_nonneg _) (ht0 k).le
      have a5 : t k * |m ω| ≤ t k * |a| := mul_le_mul_of_nonneg_left a1 (ht0 k).le
      nlinarith [mul_nonneg (sq_nonneg (t k)) (abs_nonneg (g ω)), mul_nonneg (ht0 k).le (abs_nonneg b)]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (ht0 k).le, inv_mul_le_iff₀ (ht0 k)]
    refine (Complex.norm_exp_sub_one_le (h3.trans hk)).trans ?_
    linarith
  have e : ∀ k, (∫ ω, ((t k : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t k * X ω : ℝ) : ℂ)) - 1) ∂P) =
      ∫ ω, ((t k : ℝ) : ℂ)⁻¹ * (Complex.exp (Complex.I * ((t k * m ω : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * g ω) : ℝ) : ℂ)) - 1) ∂P := fun k => by
    have i1 : Integrable (fun ω => Complex.exp (Complex.I * ((t k * X ω : ℝ) : ℂ))) P := by
      refine Integrable.of_bound (C := 1) (Complex.continuous_exp.comp_aestronglyMeasurable ((Complex.continuous_ofReal.comp_aestronglyMeasurable (hX.1.const_mul _)).const_mul _))
        (ae_of_all _ fun ω => ?_)
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have i2 : Integrable (fun ω => Complex.exp (Complex.I * ((t k * m ω : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * g ω) : ℝ) : ℂ))) P := by
      refine Integrable.of_bound (C := Real.exp (1 / 2 * (t k ^ 2 * |b|))) (hmeas _) (hg.mono fun ω h2 => ?_)
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have : (Complex.I * ((t k * m ω : ℝ) : ℂ) - ((1 / 2 * (t k ^ 2 * g ω) : ℝ) : ℂ)).re = -(1 / 2 * (t k ^ 2 * g ω)) := by
        rw [Complex.sub_re, Complex.ofReal_re, mul_comm, Complex.re_ofReal_mul, Complex.I_re]; ring
      rw [this]
      have h3 := neg_abs_le (g ω)
      have h4 := h2.trans (le_abs_self b)
      nlinarith [sq_nonneg (t k)]
    rw [integral_const_mul, integral_const_mul, integral_sub i1 (integrable_const _), integral_sub i2 (integrable_const _), h]
  have h5 := tendsto_nhds_unique l1 (l2.congr fun k => (e k).symm)
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, integral_complex_ofReal] at h5
  exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h5

theorem past_cut {ω : Smp} {n : ℕ} : ∀ j < n, cv ω j = past n ω j := fun _ h => (past_at ω h).symm

/-- The means as functions on the sample space times the plane. -/
def E (n : ℕ) (p : Smp × ℂ) : ℝ := mnS n (cv p.1, p.2)

theorem measurable_cvs : Measurable cv := measurable_pi_iff.2 fun n => measurable_cv n

theorem measurable_E (n : ℕ) : Measurable (E n) :=
  (measurable_mnS n).comp ((measurable_cvs.comp measurable_fst).prodMk measurable_snd)

theorem abs_E (n : ℕ) (p : Smp × ℂ) : |E n p| ≤ lam 4 := by
  unfold E mnS
  split_ifs
  · exact abs_mn_le _ _ _
  · rw [abs_zero]; exact Ty.lam_pos.le

theorem E_past (n : ℕ) (p : Smp × ℂ) : E n p = mnS n (past n p.1, p.2) := by
  unfold E mnS
  simp only [Sm_past, mn_congr past_cut]

theorem root_int (Φ : HTest) : Integrable (fun ω : Smp => ω 0 () Φ) smp := by
  obtain ⟨-, -, hZ⟩ := N25_2.gff_gffLaw N4_1.hWin_adm' (Ty.mean_loc .root)
  have hP : IsProbabilityMeasure (gffLaw hWin Ty.root.mean) := inferInstanceAs (IsProbabilityMeasure Ty.root.law)
  have h1 : Integrable (fun T : HField => T Φ) (gffLaw hWin Ty.root.mean) := by
    have h2 := (hZ.gaussian.hasGaussianLaw_eval Φ).integrable
    have h3 := h2.add (integrable_const (∫ z, Ty.root.mean z * Φ z))
    refine h3.congr (ae_of_all _ fun T => ?_)
    simp
  have h4 : smp.map (fun ω : Smp => ω 0 ()) = gffLaw hWin Ty.root.mean := fd_law 0 ()
  rw [← h4] at h1
  exact h1.comp_measurable ((measurable_pi_apply _).comp (measurable_pi_apply 0))

theorem green_nonneg {V : Set ℂ} (h1 : IsOpen V) (h2 : V ⊆ H) (Φ : HTest) : 0 ≤ greenCov V Φ Φ := by
  have := InteractingSLE.LocalExt.zeroGFFTestCov_self_eq_norm_sq h1 h2 Φ
  exact (sq_nonneg _).trans_eq this.symm

theorem green_bdd (Φ : HTest) : ∃ b : ℝ, 0 ≤ b ∧ ∀ V : Set ℂ, IsOpen V → V ⊆ H → |greenCov V Φ Φ| ≤ b * ∫ z in V, Φ z ^ 2 := by
  obtain ⟨r, hr⟩ := Φ.hasCompactSupport.isCompact.isBounded.subset_ball 0
  obtain ⟨C, hC, hcov⟩ := N4_1Field.cov_le_sq r
  refine ⟨C, hC, fun V h1 h2 => ?_⟩
  rw [abs_of_nonneg (green_nonneg h1 h2 Φ)]
  exact hcov V h1 h2 Φ ((subset_tsupport _).trans hr)

theorem sq_int (Φ : HTest) : Integrable fun z => Φ z ^ 2 :=
  MemLp.integrable_sq (Φ.continuous.memLp_of_hasCompactSupport Φ.hasCompactSupport)

/-- **The mean of the root field** on the events of the curves of depth smaller than `n`. -/
theorem mean_id (n : ℕ) (Φ : HTest) {B : Set Cvs} (hB : MeasurableSet B) :
    ∫ ω in past n ⁻¹' B, ω 0 () Φ ∂smp = ∫ ω in past n ⁻¹' B, (∫ w, mn (cv ω) n w * Φ w) ∂smp := by
  obtain ⟨C, hC, hcov⟩ := green_bdd Φ
  have hΦ : Integrable Φ := Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport
  have hfin : ∀ᵐ ω ∂smp.restrict (past n ⁻¹' B), Fine (cv ω) n := ae_restrict_of_ae (ae_fine.mono fun ω h => h n)
  have hchr : ∀ᵐ ω ∂smp.restrict (past n ⁻¹' B), ∀ t : ℝ, chr n (t • Φ) ω =
      Complex.exp (Complex.I * ((t * ∫ w, mn (cv ω) n w * Φ w : ℝ) : ℂ) - ((1 / 2 * (t ^ 2 * greenCov (out (cv ω) n) Φ Φ) : ℝ) : ℂ)) := by
    filter_upwards [hfin] with ω hω t
    have h1 : ∫ w, mn (cv ω) n w * (t • Φ) w = t * ∫ w, mn (cv ω) n w * Φ w := by
      rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show mn (cv ω) n w * (t * Φ w) = _; ring
    have h2 : QuantumZipper.zeroGFFTestCov (outW (cv ω) n : Set ℂ) (t • Φ : HTest) (t • Φ : HTest) = t ^ 2 * greenCov (out (cv ω) n) Φ Φ := by
      rw [coe_outW hω]; exact InteractingSLE.LocalSets.zeroGFFTestCov_smul_self (isOpen_out hω) (out_sub hω) t Φ
    unfold chr gCF
    rw [h1, h2]
  refine mean_of_char (P := smp.restrict (past n ⁻¹' B)) (g := fun ω => greenCov (out (cv ω) n) Φ Φ) (root_int Φ).integrableOn (a := ∫ w, lam 4 * |Φ w|) (b := C * ∫ z, Φ z ^ 2) (ae_of_all _ fun ω => ?_) ?_ (fun t => ?_) fun t => ?_
  · refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hΦ.abs.const_mul _) (ae_of_all _ fun w => ?_))
    show |_ * _| ≤ _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_mn_le _ _ _) (abs_nonneg _)
  · filter_upwards [hfin] with ω hω
    exact (hcov _ (isOpen_out hω) (out_sub hω)).trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (sq_int Φ) (ae_of_all _ fun _ => sq_nonneg _)) hC)
  · exact ((depth_char n (t • Φ)).1.restrict).congr (hchr.mono fun ω h => h t)
  · have h1 := (depth_char n (t • Φ)).2 hB
    rw [integral_congr_ae (hchr.mono fun ω h => h t)] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)) h1
    show _ = Complex.exp (Complex.I * ((ω 0 () (t • Φ) : ℝ) : ℂ))
    rw [map_smul, smul_eq_mul]

end CriticalFK.P210
