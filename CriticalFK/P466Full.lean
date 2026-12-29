import CriticalFK.P466Pull
import IGBlueprint.Lib.ExtYuTower

/-!
# The conditional law for all tests at once, and its record along a path

`ae_full_kernel`: a Gaussian conditional law, stated for each test, holds for almost every sample for all tests at once
(`IGBlueprint.Lib.ExtYu.ae_forall_integral_kernel` does this for the tests in one component).
`law_in`: under a measure `κ` for which the kernels `K'` average over the record of the path, this is the clause `law` of `Fbd`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open LQGMetric (DistOn TestOn)
open scoped NNReal ENNReal

namespace CriticalFK.P466
open InteractingSLE InteractingSLE.LocalSets InteractingSLE.Restart.DomainMarkov IGBlueprint IGBlueprint.Lib.ExtYu
open QuantumZipper (zeroGFFTestCov)
local notation "QH" => QuantumZipper.H

section Full
variable {Ω : Type*} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem ae_full_kernel (h𝒢 : 𝒢 ≤ mΩ) {X : Ω → DistOn upperHalfPlaneOpens}
    (hX : Measurable X) {A : Ω → Set ℂ} (hA : ∀ᵐ ω ∂P, IsOpen (QH \ A ω)) (M : Ω → DistOn upperHalfPlaneOpens)
    (hcond : ∀ φ : TestOn upperHalfPlaneOpens, ∀ᵐ ω ∂P,
      P[fun ω' => Complex.exp (Complex.I * (X ω' φ : ℂ)) | 𝒢] ω =
        Complex.exp (Complex.I * (M ω φ : ℂ)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov (QH \ A ω) φ φ) : ℝ) : ℂ)) :
    ∀ᵐ ω ∂P, ∀ φ : TestOn upperHalfPlaneOpens,
      ∫ ω', Complex.exp (Complex.I * (X ω' φ : ℂ)) ∂(condExpKernel P 𝒢 ω) =
        Complex.exp (Complex.I * (M ω φ : ℂ)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov (QH \ A ω) φ φ) : ℝ) : ℂ) := by
  have hm : ∀ φ : TestOn upperHalfPlaneOpens,
      Measurable fun u : DistOn upperHalfPlaneOpens => Complex.exp (Complex.I * (u φ : ℂ)) := fun φ =>
    GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply φ)
  have hi : ∀ φ : TestOn upperHalfPlaneOpens,
      Integrable (fun ω => Complex.exp (Complex.I * (X ω φ : ℂ))) P := fun φ =>
    GFF.integrable_exp_I_mul ((LQGMetric.measurable_distOn_apply φ).comp hX)
  have hall : ∀ᵐ ω ∂P, ∀ p : RatIdx,
      ∫ ω', Complex.exp (Complex.I * (X ω' (ratTest upperHalfPlaneOpens p) : ℂ)) ∂(condExpKernel P 𝒢 ω) =
        Complex.exp (Complex.I * (M ω (ratTest upperHalfPlaneOpens p) : ℂ)) * ((Real.exp (-(1 / 2) *
          zeroGFFTestCov (QH \ A ω) (ratTest upperHalfPlaneOpens p) (ratTest upperHalfPlaneOpens p)) : ℝ) : ℂ) :=
    ae_all_iff.2 fun p => by
      filter_upwards [hcond (ratTest upperHalfPlaneOpens p),
        condExp_ae_eq_integral_condExpKernel h𝒢 (hi (ratTest upperHalfPlaneOpens p))] with ω h1 h2
      rw [← h1, h2]
  filter_upwards [hall, hA] with ω hω hAω φ
  set C : Set ℂ := QH \ A ω with hC
  have hCH : C ⊆ QH := sdiff_subset
  obtain ⟨F, hF, hφF, hFC⟩ := RandomTest.exists_basisUnion φ.hasCompactSupport.isCompact QuantumZipper.isOpen_H φ.tsupport_subset
  set R : Opens ℂ := RandomTest.basisUnion F with hR
  have hle : R ≤ upperHalfPlaneOpens := fun x hx => hFC hx
  obtain ⟨μ, hμP, hμ⟩ := RandomTest.exists_gaussExtLaw (U := ⟨C, hAω⟩) hCH (M ω)
  have hμ' : ∀ ψ : TestOn upperHalfPlaneOpens, ∫ u, Complex.exp (Complex.I * (u ψ : ℂ)) ∂μ =
      Complex.exp (Complex.I * (M ω ψ : ℂ)) * ((Real.exp (-(1 / 2) * zeroGFFTestCov C ψ ψ) : ℝ) : ℂ) := by
    intro ψ
    rw [hμ ψ, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    rfl
  set ν : Measure (DistOn upperHalfPlaneOpens) := (condExpKernel P 𝒢 ω).map X with hν
  have hνi : ∀ ψ : TestOn upperHalfPlaneOpens, ∫ u, Complex.exp (Complex.I * (u ψ : ℂ)) ∂ν =
      ∫ ω', Complex.exp (Complex.I * (X ω' ψ : ℂ)) ∂(condExpKernel P 𝒢 ω) := fun ψ => by
    rw [hν, integral_map hX.aemeasurable (hm ψ).aestronglyMeasurable]
  have hνP : IsProbabilityMeasure ν := inferInstance
  have hmap : ∀ (ν : Measure (DistOn upperHalfPlaneOpens)) (ψ : TestOn R),
      ∫ v, Complex.exp (Complex.I * (v ψ : ℂ)) ∂(ν.map (GFF.restrictDist R)) =
        ∫ u, Complex.exp (Complex.I * (u (GFF.testIncl R upperHalfPlaneOpens ψ) : ℂ)) ∂ν := fun ν ψ => by
    rw [integral_map (GFF.measurable_restrictDist R).aemeasurable
      (GFF.measurable_exp_I_mul (LQGMetric.measurable_distOn_apply ψ)).aestronglyMeasurable]
    rfl
  have heq : ν.map (GFF.restrictDist R) = μ.map (GFF.restrictDist R) := by
    refine RandomTest.ext_of_integral_cexp_rat fun s q => ?_
    have h1 := hω ⟨⟨F, hF⟩, ⟨s, q⟩⟩
    rw [← hνi, ← hμ'] at h1
    rw [hmap, hmap]
    exact h1
  set TR : TestOn R := ⟨φ, φ.contDiff, φ.hasCompactSupport, hφF⟩ with hTR
  have hTe : GFF.testIncl R upperHalfPlaneOpens TR = φ := by
    ext z
    rw [GFF.coe_testIncl hle]
    rfl
  rw [← hνi, ← hμ', ← hTe, ← hmap, ← hmap, heq]

end Full

section Read
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- The past of a continuous path is the closure of its record. -/
theorem closure_xs {γ : Ω → ℝ≥0 → ℂ} {ω : Ω} (hc : Continuous (γ ω)) (t : ℚ) :
    closure (range (xs γ t ω)) = γ ω '' Icc 0 (t : ℝ).toNNReal := by
  set f : ℝ → ℂ := fun s => γ ω (min s t).toNNReal with hf
  have hfc : Continuous f := hc.comp (continuous_real_toNNReal.comp (continuous_id.min continuous_const))
  have e1 : range (xs γ t ω) = f '' range ((↑) : ℚ → ℝ) := by
    rw [← range_comp]
    congr 1; funext s
    simp only [xs, hf, Function.comp_apply, Rat.cast_min]
  have e2 : range f = γ ω '' Icc 0 (t : ℝ).toNNReal := by
    ext z; constructor
    · rintro ⟨s, rfl⟩; exact ⟨_, ⟨zero_le, Real.toNNReal_le_toNNReal (min_le_right _ _)⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨u, ?_⟩
      show γ ω _ = _
      congr 1
      rcases le_total (0 : ℝ) t with h | h
      · have h2 : (u : ℝ) ≤ t := (NNReal.coe_le_coe.2 hu.2).trans_eq (Real.coe_toNNReal _ h)
        rw [min_eq_left h2, Real.toNNReal_coe]
      · have h0 : u = 0 := le_antisymm (hu.2.trans_eq (Real.toNNReal_of_nonpos h)) zero_le
        rw [h0, NNReal.coe_zero, min_eq_right h, Real.toNNReal_of_nonpos h]
  rw [e1]
  refine Subset.antisymm (closure_minimal ?_ (isCompact_Icc.image hc).isClosed) ?_
  · rw [← e2]; exact image_subset_range _ _
  · rw [← e2, ← image_univ, ← Rat.denseRange_cast.closure_range]
    exact image_closure_subset_closure_image hfc

/-- The Green form off the record is measurable in the record. -/
theorem green_read {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QH) (ψ : HTest) :
    Measurable fun c : ℚ → ℂ => greenCov (D \ closure (range c)) ψ ψ := by
  have h1 := measurable_zeroGFFTestCov_compl ψ ψ
  have h2 : Measurable[_, hittingSigma] fun c : ℚ → ℂ => range c ∪ (QH \ D) := by
    refine measurable_generateFrom ?_
    rintro _ ⟨U, hU, hUH, rfl⟩
    have e : (fun c : ℚ → ℂ => range c ∪ (QH \ D)) ⁻¹' {A | (A ∩ U).Nonempty} =
        (⋃ s : ℚ, {c | c s ∈ U}) ∪ {_c | ((QH \ D) ∩ U).Nonempty} := by
      ext c
      simp only [mem_preimage, mem_setOf_eq, union_inter_distrib_right, union_nonempty, mem_union, mem_iUnion]
      exact or_congr ⟨fun ⟨_, ⟨s, rfl⟩, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨_, ⟨s, rfl⟩, h⟩⟩ Iff.rfl
    rw [e]
    exact (MeasurableSet.iUnion fun s => measurable_pi_apply s hU.measurableSet).union (MeasurableSet.const _)
  have e : (fun c : ℚ → ℂ => greenCov (D \ closure (range c)) ψ ψ) =
      fun c => zeroGFFTestCov (QH \ relClosureH (range c ∪ (QH \ D))) ψ ψ := by
    funext c
    show zeroGFFTestCov _ _ _ = _
    congr 1
    ext z
    have hcl : z ∈ D → (z ∈ closure ((range c ∪ (QH \ D)) ∩ QH) ↔ z ∈ closure (range c)) := fun hz => by
      rw [mem_closure_iff, mem_closure_iff]
      constructor
      · intro h O hO hzO
        obtain ⟨y, hy, hy'⟩ := h (O ∩ D) (hO.inter hD) ⟨hzO, hz⟩
        exact ⟨y, hy.1, hy'.1.resolve_right fun h => h.2 hy.2⟩
      · intro h O hO hzO
        obtain ⟨y, hy, hy'⟩ := h (O ∩ D) (hO.inter hD) ⟨hzO, hz⟩
        exact ⟨y, hy.1, Or.inl hy', hDH hy.2⟩
    simp only [relClosureH, Set.mem_sdiff, mem_inter_iff]
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨hDH h4, fun h6 => h5 ((hcl h4).1 h6.2)⟩
    · rintro ⟨h4, h5⟩
      have h6 : z ∈ D := by
        by_contra h
        exact h5 ⟨h4, subset_closure ⟨Or.inr ⟨h4, h⟩, h4⟩⟩
      exact ⟨h6, fun h7 => h5 ⟨h4, (hcl h6).2 h7⟩⟩
  rw [e]
  exact h1.comp h2

/-- **The clause `law` of `Fbd`.** -/
theorem law_in {κ : Measure Ω} [IsProbabilityMeasure κ] {γ : Ω → ℝ≥0 → ℂ} {t : ℚ} {g h : Ω → HField} {K : Ω → Measure Ω} {D : Set ℂ}
    (hD : IsOpen D) (hDH : D ⊆ QH) (hγ : ∀ s, Measurable fun ω => γ ω s) (hg : Measurable g) (hh : Measurable h)
    (hc : ∀ᵐ ω ∂κ, Continuous (γ ω))
    (hpt : ∀ᵐ ω ∂κ, ∀ ψ : HTest, tsupport ψ ⊆ D →
      ∫ ω', cis (h ω' ψ) ∂K ω = charGaussian (g ω ψ) (greenCov (D \ γ ω '' Icc 0 (t : ℝ).toNNReal) ψ ψ))
    (tow : ∀ C, MeasurableSet[observed fun ω => (xs γ t ω, g ω)] C → ∀ f : Ω → ℂ, Measurable f → (∀ ω, ‖f ω‖ ≤ 1) →
      ∫ x in C, f x ∂κ = ∫ x in C, (∫ y, f y ∂K x) ∂κ) (ψ : HTest) (hψ : tsupport ψ ⊆ D) :
    condExp (observed fun ω => (xs γ t ω, g ω)) κ (fun ω => cis (h ω ψ)) =ᵐ[κ] fun ω =>
      charGaussian (g ω ψ) (greenCov (D \ γ ω '' Icc 0 (t : ℝ).toNNReal) ψ ψ) := by
  have hYm : Measurable fun ω => (xs γ t ω, g ω) := (xs_meas hγ t).prodMk hg
  have hle : (observed fun ω => (xs γ t ω, g ω)) ≤ mΩ := hYm.comap_le
  have hfm : Measurable fun ω => cis (h ω ψ) := IGBlueprint.Lib.N29_8Fin.cisf_meas hh ψ
  have hint : Integrable (fun ω => cis (h ω ψ)) κ :=
    Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ fun ω => (IGBlueprint.Lib.N29_8Fin.norm_cis _).le)
  let R : (ℚ → ℂ) × HField → ℂ := fun p => charGaussian (p.2 ψ) (greenCov (D \ closure (range p.1)) ψ ψ)
  have hR : Measurable R := by
    have h1 : Measurable fun p : (ℚ → ℂ) × HField => greenCov (D \ closure (range p.1)) ψ ψ := (green_read hD hDH ψ).comp measurable_fst
    have h2 : Measurable fun p : (ℚ → ℂ) × HField => p.2 ψ := (LQGMetric.measurable_distOn_apply ψ).comp measurable_snd
    show Measurable fun p : (ℚ → ℂ) × HField => Complex.exp _
    exact Complex.measurable_exp.comp (((Complex.measurable_ofReal.comp h2).const_mul _).sub ((Complex.measurable_ofReal.comp h1).div_const _))
  have hRe : ∀ᵐ ω ∂κ, R (xs γ t ω, g ω) = ∫ ω', cis (h ω' ψ) ∂K ω := by
    filter_upwards [hc, hpt] with ω h1 h2
    rw [h2 ψ hψ, ← closure_xs h1 t]
  have hRb : ∀ᵐ ω ∂κ, ‖R (xs γ t ω, g ω)‖ ≤ 1 := ae_of_all _ fun ω => by
    have h3 : 0 ≤ greenCov (D \ closure (range (xs γ t ω))) ψ ψ :=
      zeroGFFTestCov_self_nonneg (hD.sdiff isClosed_closure) (sdiff_subset.trans hDH) ψ
    show ‖Complex.exp _‖ ≤ 1
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re]
    rw [Complex.div_ofNat_re, Complex.ofReal_re]
    linarith
  have key : (fun ω => R (xs γ t ω, g ω)) =ᵐ[κ] condExp (observed fun ω => (xs γ t ω, g ω)) κ (fun ω => cis (h ω ψ)) := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hle hint (fun s _ _ => (Integrable.of_bound (hR.comp hYm).aestronglyMeasurable 1 hRb).integrableOn)
      (fun s hs _ => ?_) ?_
    · rw [tow s hs _ hfm fun ω => (IGBlueprint.Lib.N29_8Fin.norm_cis _).le]
      exact setIntegral_congr_ae (hle s hs) (hRe.mono fun ω h1 _ => h1)
    · exact (hR.comp (comap_measurable _)).aestronglyMeasurable
  filter_upwards [key, hc] with ω h1 h2
  rw [← h1, ← closure_xs h2 t]

end Read
end CriticalFK.P466
