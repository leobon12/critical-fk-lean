import CriticalFK.P1210Green
import CriticalFK.P1183Mean
import IGBlueprint.Lib.N4_1FieldLimit
import InteractingSLE.Spec.Sec7.Aux125Kernel
import LBMHigherDim.GMC.Ident.Sigma

/-! P1211, 2: a plane field with constant full mean and the variance of `U` is determined,
up to null sets, by its restriction to `U`; and a change of the conditioning sigma-algebra. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin
open LQGMetric (AEDeterminedSigma CondIndepEv)
namespace CriticalFK.P1211

/-- Tests supported in the window which exhaust a plane test there. -/
theorem exists_inner {U : Window} (hU : Anch U) (hne : (U : Set ℂ).Nonempty) (φ : PlaneTest) :
    ∃ χ : ℕ → PlaneTest, (∀ n, tsupport (χ n) ⊆ points U) ∧
      Tendsto (fun n => greenCov (points U) (φ - χ n : PlaneTest) (φ - χ n : PlaneTest)) atTop (𝓝 0) := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := N4_1Field.exists_cutoffs U
  let χ : ℕ → PlaneTest := fun n => ⟨fun z => ρ n z * φ z, (h1 n).mul φ.contDiff,
    φ.hasCompactSupport.mul_left, fun _ _ => trivial⟩
  have hχ : ∀ n z, χ n z = ρ n z * φ z := fun _ _ => rfl
  refine ⟨χ, fun n => tsupport_mul_subset_left.trans (h2 n), ?_⟩
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall 0
  obtain ⟨C, hC, hCb⟩ := hU.local_bound R
  set B : Set ℂ := Metric.closedBall (0 : ℂ) R with hB
  have hBc : IsCompact B := isCompact_closedBall 0 R
  have hUm : MeasurableSet (U : Set ℂ) := U.isOpen.measurableSet
  have hφ0 : ∀ z ∉ B, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hR h)
  let D : ℕ → ℝ := fun n => ∫ z in B, ((U : Set ℂ).indicator (fun z => φ z - χ n z) z) ^ 2
  have hD : Tendsto D atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ in B, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun n => ((((φ.continuous.sub (χ n).continuous).measurable.indicator hUm).pow_const
        2).aestronglyMeasurable))
      ((φ.continuous.pow 2).continuousOn.integrableOn_compact hBc) (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_pow, ← sq_abs (φ z)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      by_cases hz : z ∈ (U : Set ℂ)
      · rw [indicator_of_mem hz, hχ, show φ z - ρ n z * φ z = (1 - ρ n z) * φ z by ring, abs_mul]
        have := h3 n z
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [indicator_of_notMem hz, abs_zero]; exact abs_nonneg _
    · by_cases hz : z ∈ (U : Set ℂ)
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [h4 z hz] with n hn
        rw [indicator_of_mem hz, hχ, hn]; ring
      · simp only [indicator_of_notMem hz]; simp
  have hle : ∀ n, greenCov (points U) (φ - χ n : PlaneTest) (φ - χ n : PlaneTest) ≤ C * D n := by
    intro n
    set d : PlaneTest := φ - χ n with hd
    have hdv : ∀ z, d z = φ z - χ n z := fun _ => rfl
    have hD0 : 0 ≤ D n := integral_nonneg fun _ => sq_nonneg _
    refine gc_le hU hne (mul_nonneg hC hD0) fun f => ?_
    have hfc : Continuous f.1 := f.2.1.continuous
    have e1 : ∫ z, f.1 z * d z =
        ∫ z in B, f.1 z * (U : Set ℂ).indicator (fun z => φ z - χ n z) z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B)
        (f := fun z => f.1 z * d z) fun z hz => by
          rw [hdv, hχ, hφ0 z hz]; ring]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ (U : Set ℂ)
      · simp only [indicator_of_mem hz, hdv]
      · have : f.1 z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (f.2.2.2 h)
        simp only [this, zero_mul]
    have hbd : ∃ M : ℝ, ∀ z, ‖(U : Set ℂ).indicator (fun z => φ z - χ n z) z‖ ≤ M := by
      obtain ⟨M, hM⟩ := (φ - χ n : PlaneTest).hasCompactSupport.exists_bound_of_continuous
        (φ - χ n : PlaneTest).continuous
      refine ⟨M, fun z => ?_⟩
      by_cases hz : z ∈ (U : Set ℂ)
      · rw [indicator_of_mem hz]; exact hM z
      · rw [indicator_of_notMem hz, norm_zero]; exact (norm_nonneg _).trans (hM z)
    obtain ⟨M, hM⟩ := hbd
    have hmi : Measurable ((U : Set ℂ).indicator (fun z => φ z - χ n z)) :=
      (φ.continuous.sub (χ n).continuous).measurable.indicator hUm
    have hfin : volume B ≠ ⊤ := hBc.measure_lt_top.ne
    have i2 : IntegrableOn (fun z => (U : Set ℂ).indicator (fun z => φ z - χ n z) z ^ 2) B :=
      Measure.integrableOn_of_bounded (M := M ^ 2) hfin (hmi.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z) 2)
    have i3 : IntegrableOn (fun z => f.1 z * (U : Set ℂ).indicator (fun z => φ z - χ n z) z) B := by
      exact Integrable.mul_bdd (c := M) (hfc.continuousOn.integrableOn_compact hBc)
        hmi.aestronglyMeasurable (ae_of_all _ hM)
    have h5 := LQGMetric.MarkovVer2.sq_integral_mul_le (μ := volume.restrict B)
      ((hfc.pow 2).continuousOn.integrableOn_compact hBc) i2 i3
    rw [e1]
    calc _ ≤ _ := h5
      _ ≤ (C * En U f.1) * D n := mul_le_mul_of_nonneg_right (hCb f.1 f.2) hD0
      _ = C * D n * En U f.1 := by ring
  exact squeeze_zero (fun n => P1210.green_nonneg hU _) hle (by simpa using hD.const_mul C)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The almost sure limit of variables of `m` is a variable of `m`, up to null sets. -/
theorem limit_version {Ω : Type} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    {Y : ℕ → Ω → ℝ} (hY : ∀ n, Measurable[m] (Y n))
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (X ω))) :
    ∃ Z : Ω → ℝ, Measurable[m] Z ∧ X =ᵐ[P] Z := by
  refine ⟨fun ω => limsup (fun n => Y n ω) atTop, ?_, ?_⟩
  · let _ : MeasurableSpace Ω := m
    exact Measurable.limsup hY
  · filter_upwards [h] with ω hω
    exact hω.limsup_eq.symm

/-- A field is determined when each of its values is. -/
theorem det_of_tests {Ω : Type} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} {V : Window}
    {X : Ω → Fld V} (h : ∀ φ : Test V, ∃ Z : Ω → ℝ, Measurable[m] Z ∧ (fun ω => X ω φ) =ᵐ[P] Z) :
    AEDeterminedSigma (MeasurableSpace.comap X inferInstance) m P := by
  have key : Measurable[InteractingSLE.Sec7.Aux125Kernel.aeClosure m P] X := by
    let _ : MeasurableSpace Ω := InteractingSLE.Sec7.Aux125Kernel.aeClosure m P
    refine LQGMetric.measurable_distOn_iff.2 fun φ B hB => ?_
    obtain ⟨Z, hZ, he⟩ := h φ
    refine ⟨Z ⁻¹' B, hZ hB, ?_⟩
    filter_upwards [he] with ω hω
    exact congrArg (· ∈ B) hω
  exact key.comap_le

/-- Two conditioning records which agree up to null sets have the same conditional laws. -/
theorem condExp_change {Ω : Type} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) (hG' : G' ≤ mΩ)
    (h1 : AEDeterminedSigma G G' P) (h2 : AEDeterminedSigma G' G P) {f : Ω → ℝ}
    (hf : Integrable f P) : P[f | G] =ᵐ[P] P[f | G'] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq hG' hf
    (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_) ?_
  · obtain ⟨t, ht, hst⟩ := h2 s hs
    rw [setIntegral_congr_set hst, setIntegral_congr_set hst]
    exact setIntegral_condExp hG hf ht
  · refine LBMHigherDim.aestronglyMeasurable_of_measurable_aeSigma ?_
    have hm : Measurable[G] (P[f | G]) := stronglyMeasurable_condExp.measurable
    exact hm.mono h1 le_rfl

theorem condIndep_change {Ω : Type} {G G' A B : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hG : G ≤ mΩ) (hG' : G' ≤ mΩ) (hA : A ≤ mΩ)
    (hB : B ≤ mΩ) (h1 : AEDeterminedSigma G G' P) (h2 : AEDeterminedSigma G' G P)
    (h : CondIndepEv G A B P) : CondIndepEv G' A B P := by
  intro a b ha hb
  have hi : ∀ s : Set Ω, MeasurableSet s → Integrable (s.indicator fun _ => (1 : ℝ)) P :=
    fun s hs => (integrable_const _).indicator hs
  filter_upwards [h a b ha hb, condExp_change hG hG' h1 h2 (hi _ ((hA _ ha).inter (hB _ hb))),
    condExp_change hG hG' h1 h2 (hi _ (hA _ ha)), condExp_change hG hG' h1 h2 (hi _ (hB _ hb))]
    with ω e1 e2 e3 e4
  rw [← e2, e1, Pi.mul_apply, Pi.mul_apply, e3, e4]

/-- **The field is determined by its restriction.** -/
theorem determined {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Window} (hU : Anch U) (hne : (U : Set ℂ).Nonempty) {K : Ω → PlaneField}
    (hK : Measurable K) (m : PlaneField)
    (hc : ∀ φ : PlaneTest, ∫ ω, cis (K ω φ) ∂P =
      charGaussian (m φ) (greenCov (points U) φ φ)) :
    AEDeterminedSigma (MeasurableSpace.comap K inferInstance)
      (MeasurableSpace.comap (fun ω => restrictField U (K ω)) inferInstance) P := by
  refine det_of_tests (mΩ := mΩ) fun φ => ?_
  obtain ⟨χ, h1, h2⟩ := exists_inner hU hne φ
  have hKφ : ∀ ψ : PlaneTest, Measurable fun ω => K ω ψ := fun ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp hK
  have hsm : ∀ (t : ℝ) (ψ : PlaneTest), greenCov (points U) (t • ψ : PlaneTest) (t • ψ : PlaneTest) =
      t ^ 2 * greenCov (points U) ψ ψ := fun t ψ => by
    have e1 : greenCov (points U) (t • ψ : PlaneTest) (t • ψ : PlaneTest) = _ := gc_self hU _
    have e2 : greenCov (points U) ψ ψ = _ := gc_self hU ψ
    rw [e1, e2, rz_smul hU hne, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlaw : ∀ ψ : PlaneTest, P.map (fun ω => K ω ψ - m ψ) =
      gaussianReal 0 (greenCov (points U) ψ ψ).toNNReal := by
    intro ψ
    have hm : Measurable fun ω => K ω ψ - m ψ := (hKφ ψ).sub_const _
    have : IsProbabilityMeasure (P.map fun ω => K ω ψ - m ψ) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
    have h3 := hc (t • ψ)
    rw [hsm] at h3
    have e : ∀ T : PlaneField, T (t • ψ) = t * T ψ := fun T => by rw [map_smul]; rfl
    simp only [e] at h3
    have e4 : ∀ ω, Complex.exp (t * ((K ω ψ - m ψ : ℝ) : ℂ) * Complex.I) =
        cis (t * K ω ψ) * cis (-(t * m ψ)) := fun ω => by
      rw [cis, cis, ← Complex.exp_add]; congr 1; push_cast; ring
    simp only [e4]
    rw [integral_mul_const, h3, charGaussian, cis, ← Complex.exp_add]
    have h5 : ((greenCov (points U) ψ ψ).toNNReal : ℝ) = greenCov (points U) ψ ψ :=
      Real.coe_toNNReal _ (P1210.green_nonneg hU ψ)
    congr 1
    rw [show (((greenCov (points U) ψ ψ).toNNReal : NNReal) : ℂ) =
      ((greenCov (points U) ψ ψ : ℝ) : ℂ) by rw [← h5]; simp]
    push_cast; ring
  obtain ⟨ns, -, hns⟩ := (N21_2.centered_gaussian_tendstoInMeasure (P := P)
    (fun n => ((hKφ (φ - χ n)).sub_const (m (φ - χ n))).aemeasurable)
    (fun n => P1210.green_nonneg hU _) (fun n => hlaw _) h2).exists_seq_tendsto_ae
  refine limit_version (mΩ := mΩ) (Y := fun k ω => K ω (χ (ns k)) + m (φ - χ (ns k))) (fun k => ?_) ?_
  · have e1 : ∀ ω, K ω (χ (ns k)) = restrictField U (K ω) (asTest U (χ (ns k))) := fun ω => by
      rw [N4_7.restrictField_apply le_top]
      congr 1
      ext z
      rw [N4_7.asTest_apply le_top, N2_3.coe_asTest _ (h1 _)]
    simp only [e1]
    let _ : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω => restrictField U (K ω)) inferInstance
    exact ((LQGMetric.measurable_distOn_apply _).comp (comap_measurable _)).add_const _
  · filter_upwards [hns] with ω hω
    have := (tendsto_const_nhds (x := K ω φ)).sub hω
    simp only [Pi.zero_apply, sub_zero] at this
    refine this.congr fun k => ?_
    rw [map_sub]; ring

end CriticalFK.P1211
