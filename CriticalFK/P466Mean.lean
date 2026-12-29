import IGBlueprint.Lib.N29_8FibGraph
import IGBlueprint.Lib.ExtYuMean

/-!
# The mean of a field given a record is the force mean of the path

The field has a Gaussian law given a record `J'` and, for tests off the path, a Gaussian law of the same variance given the past of the path
alone. So the mean given `J'` is known from the path. The end is copied from `IGBlueprint.Lib.ExtYu.isMeanGiven_of_char`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Real NNReal

namespace CriticalFK.P466
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_8Fin IGBlueprint.Lib.N29_4Fin
open InteractingSLE.WangWu (ratPt)
open InteractingSLE.LocalSets
local notation "QH" => QuantumZipper.H

theorem cis_exp (x : ℝ) : cis x = Complex.exp (Complex.I * (x : ℂ)) := by unfold cis; rw [mul_comm]

/-- Two conditional Gaussian values of the same variance, given nested records, agree. -/
theorem eq_char {Ω : Type} {m 𝒢 mΩ : MeasurableSpace Ω} {κ : Measure Ω} [IsProbabilityMeasure κ] (h₁ : m ≤ 𝒢) (h𝒢 : 𝒢 ≤ mΩ)
    {f : Ω → ℂ} (hf : Integrable f κ) {E : Set Ω} (hE : MeasurableSet[m] E) {G n c : Ω → ℝ}
    (hA : ∀ᵐ ω ∂κ, ω ∈ E → (κ[f|𝒢]) ω = charGaussian (G ω) (c ω))
    (hB : ∀ᵐ ω ∂κ, ω ∈ E → (κ[f|m]) ω = charGaussian (n ω) (c ω)) : ∀ᵐ ω ∂κ, ω ∈ E → Real.cos (G ω - n ω) = 1 := by
  have e : ∀ x v : ℝ, charGaussian x v = Complex.exp (Complex.I * (x : ℂ)) * ((Real.exp (-v / 2) : ℝ) : ℂ) := fun x v => by
    unfold charGaussian
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hm : Measurable[m] fun ω => Complex.arg ((κ[f|m]) ω) :=
    Complex.measurable_arg.comp stronglyMeasurable_condExp.measurable
  have h1 := IGBlueprint.Lib.ExtYu.ae_cos_eq_one (P := κ) h₁ h𝒢 hf hE (n := fun ω => Complex.arg ((κ[f|m]) ω)) (G := G)
    (D := fun ω => Real.exp (-c ω / 2)) hm (fun ω => Real.exp_pos _) (hA.mono fun ω h hω => by rw [h hω, e]) (hB.mono fun ω h hω => by
      have h2 : ‖(κ[f|m]) ω‖ = Real.exp (-c ω / 2) := by
        rw [h hω, e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      rw [← h2, mul_comm, mul_comm Complex.I]
      exact (Complex.norm_mul_exp_arg_mul_I _).symm)
  filter_upwards [h1, hB] with ω h2 h3 hω
  have h4 := h2 hω
  have h5 := h3 hω
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h4
  have h6 : Complex.exp (((Complex.arg ((κ[f|m]) ω) : ℝ) : ℂ) * Complex.I) = Complex.exp (((n ω : ℝ) : ℂ) * Complex.I) := by
    have h7 := Complex.norm_mul_exp_arg_mul_I ((κ[f|m]) ω)
    have h8 : ‖(κ[f|m]) ω‖ = Real.exp (-c ω / 2) := by
      rw [h5, e, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [h8] at h7
    have h9 : ((Real.exp (-c ω / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
    refine mul_left_cancel₀ h9 (h7.trans ?_)
    rw [h5, e, mul_comm Complex.I]; ring
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1 h6
  have h10 : Complex.arg ((κ[f|m]) ω) = n ω + j * (2 * π) := by
    have h11 : ((Complex.arg ((κ[f|m]) ω) : ℝ) : ℂ) * Complex.I = ((n ω + j * (2 * π) : ℝ) : ℂ) * Complex.I := by
      rw [hj]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h11
  rw [Real.cos_eq_one_iff]
  exact ⟨k + j, by push_cast; linarith⟩

/-- A conditional value on an event, from the integrals over the known events. -/
theorem cond_of_tow {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] (hm : m ≤ mΩ)
    {f k v : Ω → ℂ} (hf : Integrable f κ) {E : Set Ω} (hE : MeasurableSet[m] E) (hv : StronglyMeasurable[m] v)
    (hvb : ∀ᵐ ω ∂κ, ω ∈ E → ‖v ω‖ ≤ 1) (hk : ∀ᵐ ω ∂κ, ω ∈ E → k ω = v ω)
    (ht : ∀ C, MeasurableSet[m] C → ∫ ω in C, f ω ∂κ = ∫ ω in C, k ω ∂κ) : ∀ᵐ ω ∂κ, ω ∈ E → (κ[f|m]) ω = v ω := by
  have hvi : Integrable (E.indicator v) κ := by
    refine Integrable.of_bound ((hv.indicator hE).mono hm).aestronglyMeasurable 1 ?_
    filter_upwards [hvb] with ω h
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]; exact h hω
    · rw [indicator_of_notMem hω, norm_zero]; exact zero_le_one
  have h1 : E.indicator v =ᵐ[κ] κ[E.indicator f|m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (hf.indicator (hm _ hE)) (fun s _ _ => hvi.integrableOn) (fun C hC _ => ?_)
      (hv.indicator hE).aestronglyMeasurable
    rw [setIntegral_indicator (hm _ hE), setIntegral_indicator (hm _ hE), ht _ (hC.inter hE)]
    refine setIntegral_congr_ae ((hm _ hC).inter (hm _ hE)) ?_
    filter_upwards [hk] with ω h hω
    exact (h hω.2).symm
  filter_upwards [h1, condExp_indicator hf hE] with ω h2 h3 hω
  rw [h3, indicator_of_mem hω, indicator_of_mem hω] at h2
  exact h2.symm

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] {J : ℚ → MeasurableSpace Ω}
  {I : Ω → Set ℝ} {Z : Ω → ℝ → ℂ} {f M : Ω → HField} {q b : ℝ} {w : Word} {W : Ω → ℝ≥0 → ℝ}

omit mΩ [IsProbabilityMeasure κ] in
theorem mean_of {J' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {κ : Measure Ω} [IsProbabilityMeasure κ] (hO : Obs κ J I Z)
    (hf : Measurable f) {t : ℚ} (h1 : J t ≤ J') (h2 : J' ≤ mΩ)
    (hlaw : ∀ φ : HTest, ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → condExp J' κ (fun ω => cis (f ω φ)) ω =
      charGaussian (M ω φ) (greenCov (IGBlueprint.H \ (pth I Z ω).track (ckt I Z t ω)) φ φ))
    (hharm : ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → HarmonicDist (M ω) (IGBlueprint.H \ (pth I Z ω).track (ckt I Z t ω)))
    (hch : ∀ φ : HTest, ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → (pth I Z ω).survives φ (ckt I Z t ω) →
      condExp (J t) κ (fun ω => cis (f ω φ)) ω = chr (pth I Z ω) q w b (W ω) φ (ckt I Z t ω)) :
    ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → ∀ φ : HTest, (pth I Z ω).survives φ (ckt I Z t ω) →
      M ω φ = ∫ z, (pth I Z ω).forceMean q w b (ckt I Z t ω) (W ω (ckt I Z t ω)) 0 z * φ z := by
  set N : Ω → ℂ → ℝ := fun ω z => (pth I Z ω).forceMean q w b (ckt I Z t ω) (W ω (ckt I Z t ω)) 0 z with hN
  set A : Ω → Set ℂ := fun ω => (pth I Z ω).exterior (ckt I Z t ω) with hA
  have hval := pth_valid hO
  have cosine : ∀ ψ : HTest, ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → tsupport ψ ⊆ A ω → Real.cos (M ω ψ - ∫ z, N ω z * ψ z) = 1 := by
    intro ψ
    have hYi : Integrable (fun ω => cis (f ω ψ)) κ :=
      Integrable.of_bound (cisf_meas hf ψ).aestronglyMeasurable 1 (ae_of_all _ fun ω => (N29_8Fin.norm_cis _).le)
    have h3 := eq_char (κ := κ) h1 h2 hYi (live_meas hO t ψ) (G := fun ω => M ω ψ) (n := fun ω => ∫ z, N ω z * ψ z)
      (c := fun ω => greenCov (A ω) ψ ψ) (by
        filter_upwards [hlaw ψ] with ω h4 ⟨h5, h6, h7⟩
        rw [h4 h5 h6, green_ext (hval ω) h7]) (by
        filter_upwards [hch ψ] with ω h4 ⟨h5, h6, h7⟩
        rw [h4 h5 h6 h7]; rfl)
    filter_upwards [h3] with ω h4 h5 h6 h7
    exact h4 ⟨h5, h6, h7⟩
  have key : ∀ (z : ℂ) (r : ℝ) (hr : 0 < r) (hB : closedBall z r ⊆ QH), ∀ᵐ ω ∂κ, (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → closedBall z r ⊆ A ω →
      M ω (InteractingSLE.GFF.bumpTest z hr hB) = ∫ y, N ω y * InteractingSLE.GFF.bumpTest (D := InteractingSLE.upperHalfPlaneOpens) z hr hB y := by
    intro z r hr hB
    set φ : HTest := InteractingSLE.GFF.bumpTest z hr hB with hφ
    have hsupp : ∀ a : ℝ, tsupport (a • φ : HTest) ⊆ closedBall z r := fun a =>
      (closure_mono (Function.support_const_smul_subset a φ)).trans (InteractingSLE.GFF.tsupport_bumpFun_subset hr)
    filter_upwards [ae_all_iff.2 fun n : ℕ => cosine ((1 / ((n : ℝ) + 1)) • φ)] with ω h3 h4 h5 h6
    refine sub_eq_zero.1 (IGBlueprint.Lib.ExtYu.eq_of_forall_cos fun n => ?_)
    refine (congrArg Real.cos ?_).trans (h3 n h4 h5 ((hsupp _).trans h6))
    rw [show M ω ((1 / ((n : ℝ) + 1)) • φ) = (1 / ((n : ℝ) + 1)) * M ω φ from (M ω).map_smul _ _, mul_sub, ← integral_const_mul]
    refine congrArg (fun r : ℝ => (1 / ((n : ℝ) + 1)) * M ω φ - r) ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show 1 / ((n : ℝ) + 1) * (N ω y * φ y) = N ω y * ((1 / ((n : ℝ) + 1)) * φ y)
    ring
  have hall : ∀ᵐ ω ∂κ, ∀ p : (ℚ × ℚ) × ℚ, ∀ (hr : 0 < (p.2 : ℝ)) (hB : closedBall (ratPt p.1.1 p.1.2) (p.2 : ℝ) ⊆ QH),
      (t : ℝ) ∈ I ω → Z ω t ∈ IGBlueprint.H → closedBall (ratPt p.1.1 p.1.2) (p.2 : ℝ) ⊆ A ω →
      M ω (InteractingSLE.GFF.bumpTest _ hr hB) = ∫ y, N ω y * InteractingSLE.GFF.bumpFun (ratPt p.1.1 p.1.2) (p.2 : ℝ) y :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun hr => ae_all_iff.2 fun hB => key _ _ hr hB
  filter_upwards [hall, hharm] with ω h3 h4 h5 h6 φ hφ
  obtain ⟨v, hv, hvrep⟩ := h4 h5 h6
  have hO' : IsOpen (A ω) := ext_open (hval ω) _
  have hAt : A ω ⊆ IGBlueprint.H \ (pth I Z ω).track (ckt I Z t ω) := (ext_clopen (hval ω) _).1
  have hAH : A ω ⊆ QH := hAt.trans sdiff_subset
  have hv' : InnerProductSpace.HarmonicOnNhd v (A ω) := fun z hz => hv z (hAt hz)
  have hw' : InnerProductSpace.HarmonicOnNhd (N ω) (A ω) := harmonic_mean (hval ω) q w b _ _
  have hcont : ∀ {f : ℂ → ℝ} {V : Set ℂ}, InnerProductSpace.HarmonicOnNhd f V → ContinuousOn f V :=
    fun hf z hz => (hf z hz).1.continuousAt.continuousWithinAt
  have heq : EqOn v (N ω) (A ω) := by
    have hrat : EqOn v (N ω) (A ω ∩ range fun p : ℚ × ℚ => ratPt p.1 p.2) := by
      rintro _ ⟨hz, p, rfl⟩
      change ratPt p.1 p.2 ∈ _ at hz
      change v (ratPt p.1 p.2) = N ω (ratPt p.1 p.2)
      obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO' _ hz
      obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
      have hr : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      have hB : closedBall (ratPt p.1 p.2) (r : ℝ) ⊆ A ω := (closedBall_subset_ball hrε).trans hεO
      have hBH : closedBall (ratPt p.1 p.2) (r : ℝ) ⊆ QH := hB.trans hAH
      have e : M ω (InteractingSLE.GFF.bumpTest (ratPt p.1 p.2) hr hBH) = ∫ y, N ω y * InteractingSLE.GFF.bumpFun (ratPt p.1 p.2) (r : ℝ) y := h3 (p, r) hr hBH h5 h6 hB
      have e' : M ω (InteractingSLE.GFF.bumpTest (ratPt p.1 p.2) hr hBH) = ∫ y, v y * InteractingSLE.GFF.bumpFun (ratPt p.1 p.2) (r : ℝ) y :=
        hvrep _ ((InteractingSLE.GFF.tsupport_bumpFun_subset hr).trans (hB.trans hAt))
      rw [e', InteractingSLE.GFF.integral_mul_bumpFun_of_harmonic hO' hv' hr hB, InteractingSLE.GFF.integral_mul_bumpFun_of_harmonic hO' hw' hr hB] at e
      have hpos : 0 < (r : ℝ) ^ 2 * InteractingSLE.GFF.bumpMass := by have := InteractingSLE.GFF.bumpMass_pos; positivity
      exact mul_right_cancel₀ hpos.ne' e
    exact EqOn.of_subset_closure hrat (hcont hv') (hcont hw') inter_subset_left
      (InteractingSLE.WangWu.denseRange_ratPt.open_subset_closure_inter hO')
  rw [hvrep φ (hφ.trans hAt)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ tsupport φ
  · simp only; rw [heq (hφ hz)]
  · simp [image_eq_zero_of_notMem_tsupport hz]

end CriticalFK.P466
