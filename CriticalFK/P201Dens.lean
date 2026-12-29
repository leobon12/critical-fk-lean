import CriticalFK.P201Moment
import IGBlueprint.Lib.N79_1LwcWin

/-! P201: a countable family of tests determines everything: every test is a limit of tests of the
family, seen by all distributions; the Green variance follows; sets of a countable π-system. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint IGBlueprint.Lib.N79_1Field
  IGBlueprint.Lib.N79_1Lwc
open scoped Classical Distributions

namespace CriticalFK.P201

/-- **Density.** -/
theorem exists_tst {U : Window} (φ : Test U) :
    ∃ c : ℕ → Comb, ∀ h : Fld U, Tendsto (fun n => h (tst (c n) U)) atTop (𝓝 (h φ)) := by
  obtain ⟨l, hl, hlU⟩ := exists_block U.isOpen φ.hasCompactSupport.isCompact φ.tsupport_subset
  let ψ : 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hl h)⟩
  have hψ : TestFunction.ofSupportedIn hlU ψ = φ := by ext; rfl
  have hfc : FirstCountableTopology 𝓓^{⊤}_{block l}(ℂ, ℝ) :=
    (ContDiffMapSupportedIn.withSeminorms ℝ ℂ ℝ ⊤ (block l)).firstCountableTopology
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 ((denseRange_seq l) ψ)
  choose k hk using hu
  refine ⟨fun n => ⟨{(l, k n)}, fun _ => 1⟩, fun h => ?_⟩
  have hc : Continuous fun χ : 𝓓^{⊤}_{block l}(ℂ, ℝ) => h (TestFunction.ofSupportedIn hlU χ) :=
    (map_continuous h).comp (TestFunction.ofSupportedInCLM ℝ hlU).continuous
  have h1 := (hc.tendsto ψ).comp hlim
  rw [hψ] at h1
  refine h1.congr fun n => ?_
  show h (TestFunction.ofSupportedIn hlU (u n)) = _
  congr 1
  rw [← hk n]
  unfold tst
  rw [Finset.univ_unique, Finset.sum_singleton]
  have e : ((default : ({(l, k n)} : Finset Index)) : Index) = (l, k n) :=
    Finset.mem_singleton.1 (default : ({(l, k n)} : Finset Index)).2
  have key : ∀ i : Index, i = (l, k n) → (if h : (block i.1 : Set ℂ) ⊆ U then
      ((1 : ℚ) : ℝ) • TestFunction.ofSupportedIn h (seq i.1 i.2) else 0) =
        TestFunction.ofSupportedIn hlU (seq l (k n)) := by
    rintro _ rfl
    rw [dite_eq_left hlU, Rat.cast_one, one_smul]
  exact (key _ e).symm

theorem cis_meas : Measurable cis := by unfold cis; fun_prop
theorem cis_cont : Continuous cis := by unfold cis; fun_prop
theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := by unfold cis; rw [Complex.norm_exp_ofReal_mul_I]

/-- The Green variances follow, on every open subset of an admissible window. -/
theorem gv_tst_lim {U W : Window} (hU : LQGMetric.ZBAdmissible U) (hW : W ≤ U) {φ : Test U}
    {ψ : ℕ → Test U} (h : ∀ k : Fld U, Tendsto (fun n => k (ψ n)) atTop (𝓝 (k φ))) :
    Tendsto (fun n => gv (W : Set ℂ) (ψ n)) atTop (𝓝 (gv (W : Set ℂ) φ)) := by
  have hG := Lib.N25_2.gff_gffLaw hU (m := fun _ => 0) (locallyIntegrableOn_const _)
  have hP : IsProbabilityMeasure (gffLaw U fun _ => 0) := hG.1
  -- the variance of the difference tends to zero
  have h0 : Tendsto (fun n => gv (U : Set ℂ) (φ - ψ n)) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫ k, cis (k (φ - ψ n)) ∂gffLaw U (fun _ => 0) =
        charGaussian 0 (gv (U : Set ℂ) (φ - ψ n)) := fun n => by
      have := Lib.N26_1Fin.gff_char hU hG (φ - ψ n)
      simpa using! this
    have h2 : Tendsto (fun n => ∫ k, cis (k (φ - ψ n)) ∂gffLaw U (fun _ => 0)) atTop
        (𝓝 (∫ _k, (1 : ℂ) ∂gffLaw U (fun _ => 0))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun n => (cis_meas.comp (meas_ev _)).aestronglyMeasurable) (integrable_const _)
        (fun n => Eventually.of_forall fun k => (norm_cis _).le) (Eventually.of_forall fun k => ?_)
      have h3 : Tendsto (fun n => k (φ - ψ n)) atTop (𝓝 0) := by
        have := (h k).const_sub (k φ)
        simpa only [map_sub, sub_self] using this
      have := (cis_cont.tendsto 0).comp h3
      rwa [show cis 0 = 1 by simp [cis]] at this
    rw [integral_const, probReal_univ, one_smul] at h2
    simp only [h1] at h2
    have h3 : ∀ v : ℝ, ‖charGaussian 0 v‖ = Real.exp (-v / 2) := fun v => by
      unfold charGaussian
      rw [Complex.norm_exp]; congr 1; simp; ring
    have h4 := h2.norm
    simp only [h3, norm_one] at h4
    have h5 := (Real.continuousAt_log one_ne_zero).tendsto.comp h4
    simp only [Function.comp_def, Real.log_exp, Real.log_one] at h5
    have := h5.const_mul (-2)
    simpa [mul_div_assoc] using this.congr fun n => by ring
  have hn : ∀ χ : Test U, gv (W : Set ℂ) χ = ‖IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W χ‖ ^ 2 := fun χ => by
    rw [← real_inner_self_eq_norm_sq]; exact Lib.N26_1Fin.greenCov_eq hU hW χ χ
  have h1 : Tendsto (fun n => gv (W : Set ℂ) (φ - ψ n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => Lib.N26_1Fin.greenCov_nonneg hU hW _)
      (fun n => Lib.N26_1Fin.greenCov_le hU hW _) h0
  have h2 : Tendsto (fun n => ‖IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W (φ - ψ n)‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    refine this.congr fun n => ?_
    show √(gv (W : Set ℂ) (φ - ψ n)) = _
    rw [hn, Real.sqrt_sq (norm_nonneg _)]
  have h3 : ∀ n, IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W (ψ n) =
      IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W φ - IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W (φ - ψ n) := fun n => by
    have := Lib.N26_1Fin.ambientRiesz_add hU hW (φ - ψ n) (ψ n)
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_left]
  have h4 := (tendsto_const_nhds (x := IGBlueprint.Lib.N30_2AmbientCov.ambientRiesz W φ)).sub (tendsto_zero_iff_norm_tendsto_zero.2 h2)
  rw [sub_zero] at h4
  simp only [hn, h3]
  exact (h4.norm).pow 2

/-! ### A countable π-system -/

/-- Finite intersections of a generating sequence. -/
def gset (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] (s : Finset ℕ) : Set Y :=
  ⋂ i ∈ s, MeasurableSpace.natGeneratingSequence Y i

theorem meas_gset (Y : Type) [MeasurableSpace Y] [MeasurableSpace.CountablyGenerated Y] (s : Finset ℕ) :
    MeasurableSet (gset Y s) :=
  Finset.measurableSet_biInter _ fun i _ => MeasurableSpace.measurableSet_natGeneratingSequence i

theorem set_ext {Z Y : Type} [MeasurableSpace Z] [mY : MeasurableSpace Y]
    [MeasurableSpace.CountablyGenerated Y] {ν : Measure Z} {g : Z → Y} (hg : Measurable g)
    {f₁ f₂ : Z → ℂ} (h1 : Integrable f₁ ν) (h2 : Integrable f₂ ν)
    (h : ∀ s : Finset ℕ, ∫ z in g ⁻¹' gset Y s, f₁ z ∂ν = ∫ z in g ⁻¹' gset Y s, f₂ z ∂ν) {B : Set Y}
    (hB : MeasurableSet B) : ∫ z in g ⁻¹' B, f₁ z ∂ν = ∫ z in g ⁻¹' B, f₂ z ∂ν := by
  have huniv : ∫ z, f₁ z ∂ν = ∫ z, f₂ z ∂ν := by
    have := h ∅
    simpa [gset] using this
  have hgen : mY = MeasurableSpace.generateFrom (range (gset Y)) := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · conv_lhs => rw [← MeasurableSpace.generateFrom_natGeneratingSequence Y]
      refine MeasurableSpace.generateFrom_mono ?_
      rintro _ ⟨n, rfl⟩
      exact ⟨{n}, by simp [gset]⟩
    · rintro _ ⟨s, rfl⟩; exact meas_gset Y s
  have hpi : IsPiSystem (range (gset Y)) := by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
    refine ⟨s ∪ t, ?_⟩
    ext y; simp only [gset, mem_iInter, mem_inter_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => ∫ z in g ⁻¹' B, f₁ z ∂ν = ∫ z in g ⁻¹' B, f₂ z ∂ν) hgen hpi ?_ ?_ ?_ ?_ B hB
  · simp
  · rintro _ ⟨s, rfl⟩; exact h s
  · intro A hA ih
    have e1 := integral_add_compl (hg hA) h1
    have e2 := integral_add_compl (hg hA) h2
    rw [preimage_compl]
    rw [ih] at e1
    exact add_left_cancel (e1.trans (huniv.trans e2.symm))
  · intro A hd hA ih
    rw [preimage_iUnion, integral_iUnion (fun i => hg (hA i))
      (fun i j hij => (hd hij).preimage g) h1.integrableOn, integral_iUnion (fun i => hg (hA i))
      (fun i j hij => (hd hij).preimage g) h2.integrableOn]
    simp only [ih]

end CriticalFK.P201
