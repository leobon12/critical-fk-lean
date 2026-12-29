import CriticalFK.P1074Plan
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Gaussian rigidity on a retained subevent (`P1074.Gap2`).

`joint_law`: conditional characters on all recorded events determine the joint law
of the record and the variable. `tilt`: hence every exponential tilt by a recorded
function can be computed with the Gaussian kernel (lower integrals, so that no
integrability is needed). `exp_bound`: `∫_C exp (u (n - m)) ≤ P A` for every real `u`.
-/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1129

/-- Equal characters on every recorded event give the joint law with the record. -/
theorem joint_law {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (Q : Measure Ω) [IsFiniteMeasure Q] {r : Ω → S} (hr : Measurable r)
    {X : Ω → ℝ} (hX : Measurable X) (κ : Kernel S ℝ) [IsMarkovKernel κ]
    (h : ∀ E : Set S, MeasurableSet E → ∀ t : ℝ,
      ∫ ω in r ⁻¹' E, Complex.exp (t * X ω * Complex.I) ∂Q =
        ∫ ω in r ⁻¹' E, charFun (κ (r ω)) t ∂Q) :
    Q.map (fun ω => (r ω, X ω)) = (Q.map r) ⊗ₘ κ := by
  refine Measure.ext_prod fun {E B} hE hB => ?_
  have hc (t : ℝ) : Continuous fun x : ℝ => Complex.exp (t * x * Complex.I) := by fun_prop
  have key : (Q.restrict (r ⁻¹' E)).map X =
      (((Q.map r).restrict E) ⊗ₘ κ).map Prod.snd := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, charFun_apply_real,
      integral_map hX.aemeasurable (hc t).aestronglyMeasurable, h E hE t,
      integral_map measurable_snd.aemeasurable (hc t).aestronglyMeasurable,
      Measure.integral_compProd, Measure.restrict_map hr hE, integral_map hr.aemeasurable]
    · simp only [charFun_apply_real]
    · exact (StronglyMeasurable.integral_kernel_prod_right (κ := κ)
        (f := fun _ x => Complex.exp (t * x * Complex.I))
        (((hc t).measurable.comp measurable_snd).stronglyMeasurable)).aestronglyMeasurable
    · refine Integrable.of_bound
        ((hc t).measurable.comp measurable_snd).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
      have := Complex.norm_exp_ofReal_mul_I (t * x.2)
      push_cast at this
      exact this.le
  have h2 := congrArg (fun μ : Measure ℝ => μ B) key
  rw [Measure.map_apply hX hB, Measure.map_apply measurable_snd hB,
    Measure.restrict_apply (hX hB), ← univ_prod,
    Measure.compProd_apply_prod .univ hB, Measure.restrict_univ] at h2
  rw [Measure.map_apply (hr.prodMk hX) (hE.prod hB), Measure.compProd_apply_prod hE hB, ← h2]
  congr 1
  ext ω
  simp [and_comm]

/-- The Gaussian kernel with recorded mean and variance. -/
def gk {S : Type} [MeasurableSpace S] (m v : S → ℝ) (hm : Measurable m) (hv : Measurable v) :
    Kernel S ℝ :=
  ⟨fun s => gaussianReal (m s) (v s).toNNReal,
    measurable_gaussianReal.comp (hm.prodMk hv.real_toNNReal)⟩

instance {S : Type} [MeasurableSpace S] (m v : S → ℝ) (hm : Measurable m) (hv : Measurable v) :
    IsMarkovKernel (gk m v hm hv) :=
  ⟨fun s => inferInstanceAs (IsProbabilityMeasure (gaussianReal (m s) (v s).toNNReal))⟩

theorem charFun_gk {S : Type} [MeasurableSpace S] (m v : S → ℝ) (hm : Measurable m)
    (hv : Measurable v) (s : S) (h : 0 ≤ v s) (t : ℝ) :
    charFun (gk m v hm hv s) t = charGaussian (t * m s) (t ^ 2 * v s) := by
  change charFun (gaussianReal (m s) (v s).toNNReal) t = _
  rw [charFun_gaussianReal, charGaussian]
  have : (((v s).toNNReal : ℝ) : ℂ) = v s := by rw [Real.coe_toNNReal _ h]
  rw [this]
  congr 1
  push_cast
  ring

/-- Lower exponential moment of a Gaussian, with a constant removed. -/
theorem lintegral_exp (a u c : ℝ) (v : ℝ≥0) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (u * x - c)) ∂(gaussianReal a v) =
      ENNReal.ofReal (Real.exp (u * a + u ^ 2 * v / 2 - c)) := by
  have hi : Integrable (fun x => Real.exp (u * x - c)) (gaussianReal a v) := by
    simp only [Real.exp_sub]
    exact (integrable_exp_mul_gaussianReal u).div_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  simp only [Real.exp_sub]
  rw [integral_div]
  congr 1
  have := congrFun (mgf_id_gaussianReal (μ := a) (v := v)) u
  simp only [mgf, id] at this
  rw [this]
  congr 1
  ring

/-- Exponential tilts by recorded functions are computed with the Gaussian kernel. -/
theorem tilt {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : Measure Ω) [IsFiniteMeasure P] {r : Ω → S} (hr : Measurable r)
    {X : Ω → ℝ} (hX : Measurable X) {A : Set S} (hA : MeasurableSet A)
    {m v g : S → ℝ} (hm : Measurable m) (hv : Measurable v) (hg : Measurable g)
    (h0 : ∀ᵐ ω ∂P, r ω ∈ A → 0 ≤ v (r ω))
    (h : ∀ E : Set S, MeasurableSet E → E ⊆ A → ∀ t : ℝ,
      (∫ ω in r ⁻¹' E, cis (t * X ω) ∂P) =
        ∫ ω in r ⁻¹' E, charGaussian (t * m (r ω)) (t ^ 2 * v (r ω)) ∂P) (u : ℝ) :
    ∫⁻ ω in r ⁻¹' A, ENNReal.ofReal (Real.exp (u * X ω - g (r ω))) ∂P =
      ∫⁻ ω in r ⁻¹' A, ENNReal.ofReal
        (Real.exp (u * m (r ω) + u ^ 2 * v (r ω) / 2 - g (r ω))) ∂P := by
  have h0' : ∀ᵐ ω ∂(P.restrict (r ⁻¹' A)), 0 ≤ v (r ω) := (ae_restrict_iff' (hr hA)).2 h0
  have hj := joint_law (P.restrict (r ⁻¹' A)) hr hX (gk m v hm hv) fun E hE t => by
    have he := h (E ∩ A) (hE.inter hA) inter_subset_right t
    rw [preimage_inter] at he
    rw [Measure.restrict_restrict (hr hE)]
    have h3 : ∀ᵐ ω ∂(P.restrict (r ⁻¹' E ∩ r ⁻¹' A)), 0 ≤ v (r ω) :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl) h0'
    rw [integral_congr_ae (h3.mono fun ω hω => charFun_gk m v hm hv (r ω) hω t), ← he]
    simp [cis]
  have hF : Measurable fun p : S × ℝ => ENNReal.ofReal (Real.exp (u * p.2 - g p.1)) := by
    fun_prop
  have e1 := lintegral_map (μ := P.restrict (r ⁻¹' A)) hF (hr.prodMk hX)
  rw [← e1, hj, Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' hr]
  refine lintegral_congr_ae (h0'.mono fun ω hω => ?_)
  change ∫⁻ x, _ ∂(gaussianReal (m (r ω)) (v (r ω)).toNNReal) = _
  have := lintegral_exp (m (r ω)) u (g (r ω)) (v (r ω)).toNNReal
  rw [Real.coe_toNNReal _ hω] at this
  exact this

/-- A function whose exponential moments of all positive orders are at most one is
nonpositive. -/
theorem ae_nonpos_of_exp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {f : Ω → ℝ}
    (hf : Measurable f)
    (h : ∀ u : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (u * f ω)) ∂μ ≤ 1) : ∀ᵐ ω ∂μ, f ω ≤ 0 := by
  have hk (k : ℕ) : μ {ω | 1 / ((k : ℝ) + 1) ≤ f ω} = 0 := by
    have hd : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set d := 1 / ((k : ℝ) + 1) with hd'
    have hb (N : ℕ) : μ {ω | d ≤ f ω} ≤ ENNReal.ofReal (Real.exp (-(N * d))) := by
      have h1 := (mul_meas_ge_le_lintegral (μ := μ)
        (f := fun ω => ENNReal.ofReal (Real.exp (N * f ω))) (by fun_prop)
        (ENNReal.ofReal (Real.exp (N * d)))).trans (h N)
      have h2 : μ {ω | d ≤ f ω} ≤
          μ {ω | ENNReal.ofReal (Real.exp (N * d)) ≤ ENNReal.ofReal (Real.exp (N * f ω))} :=
        measure_mono fun ω hω => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω N.cast_nonneg))
      have h3 := (mul_le_mul_right h2 (ENNReal.ofReal (Real.exp (N * d)))).trans h1
      rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      rw [mul_comm] at h3
      exact ENNReal.le_inv_iff_mul_le.2 h3
    have hl : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(N * d)))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hd))
    exact le_antisymm (ge_of_tendsto' hl hb) zero_le
  have ha : ∀ᵐ ω ∂μ, ∀ k : ℕ, ¬ 1 / ((k : ℝ) + 1) ≤ f ω :=
    ae_all_iff.2 fun k => by simpa [ae_iff] using hk k
  filter_upwards [ha] with ω hω
  by_contra hp
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (not_le.1 hp)
  exact hω k hk.le

theorem Gap2_of : CriticalFK.P1074.Gap2 := by
  intro Ω 𝒜 ℬ mΩ P _ hAB hB A C X Y m n v hA hC hCA hX hY hm hn hv h0 hLA hLC hXY
  have hCm := hB _ hC
  have hm' : Measurable[ℬ] m := hm.mono hAB le_rfl
  have hv' : Measurable[ℬ] v := hv.mono hAB le_rfl
  have hbound (u : ℝ) :
      ∫⁻ ω in C, ENNReal.ofReal (Real.exp (u * (n ω - m ω))) ∂P ≤ 1 := by
    have e1 := @tilt Ω Ω mΩ 𝒜 P _ id (measurable_id'' (hAB.trans hB)) X hX A hA m v
      (fun ω => u * m ω + u ^ 2 * v ω / 2) hm hv
      (by exact ((hm.const_mul u).add ((hv.const_mul (u ^ 2)).div_const 2))) h0 hLA u
    have e2 := @tilt Ω Ω mΩ ℬ P _ id (measurable_id'' hB) Y hY C hC n v
      (fun ω => u * m ω + u ^ 2 * v ω / 2) hn hv'
      (by exact ((hm'.const_mul u).add ((hv'.const_mul (u ^ 2)).div_const 2)))
      (h0.mono fun ω h hω => h (hCA hω)) hLC u
    simp only [id, preimage_id, sub_self, Real.exp_zero, ENNReal.ofReal_one] at e1 e2
    calc _ = ∫⁻ ω in C, ENNReal.ofReal (Real.exp
            (u * n ω + u ^ 2 * v ω / 2 - (u * m ω + u ^ 2 * v ω / 2))) ∂P := by
          congr 1; funext ω; congr 2; ring
      _ = _ := e2.symm
      _ = ∫⁻ ω in C, ENNReal.ofReal (Real.exp
            (u * X ω - (u * m ω + u ^ 2 * v ω / 2))) ∂P :=
          setLIntegral_congr_fun_ae hCm (hXY.mono fun ω h hω => by simp only [h hω])
      _ ≤ _ := lintegral_mono_set hCA
      _ = _ := e1
      _ ≤ 1 := by rw [lintegral_one, Measure.restrict_apply_univ]; exact prob_le_one
  have hmm := hm'.mono hB le_rfl
  have hnm := hn.mono hB le_rfl
  have h1 := ae_nonpos_of_exp (P.restrict C) (hnm.sub hmm) hbound
  have h2 := ae_nonpos_of_exp (P.restrict C) (hmm.sub hnm) fun u => by
    refine le_of_eq_of_le ?_ (hbound (-u))
    congr 1; funext ω; congr 2; simp only [Pi.sub_apply]; ring
  filter_upwards [(ae_restrict_iff' hCm).1 h1, (ae_restrict_iff' hCm).1 h2] with ω a b hω
  have := a hω; have := b hω
  simp only [Pi.sub_apply] at *
  linarith

end CriticalFK.P1129
