import CriticalFK.P211FreshLaw
import IGBlueprint.Lib.CondKernelAe
import IGBlueprint.Lib.N25_1Positive
import IGBlueprint.Lib.N26_1FinPlate
import IGBlueprint.Lib.N34_2_SelectedProjection

/-! P211: the conditional law of the field given a past, in the random windows of the past. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U : Window} {ι Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- A countable family of random windows with constant means, seen from the past `𝒢`. On `alive i`
the window `D i` belongs to the family. -/
structure Past (U : Window) (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (alive : ι → Set Ω)
    (D : ι → Ω → Window) (μ : ι → Ω → ℝ) : Prop where
  le : 𝒢 ≤ mΩ
  malive : ∀ i, MeasurableSet[𝒢] (alive i)
  mD : ∀ i, Measurable[𝒢] (D i)
  mμ : ∀ i, Measurable[𝒢] (μ i)
  sub : ∀ i h, D i h ≤ U
  disj : ∀ i j, i ≠ j → ∀ h ∈ alive i ∩ alive j, Disjoint (points (D i h)) (points (D j h))

/-- The joint Gaussian identity, for deterministic tests carried by the surviving windows. -/
def FreshId (P : Measure Ω) (𝒢 : MeasurableSpace Ω) (X : Ω → Fld U) (alive : ι → Set Ω)
    (D : ι → Ω → Window) (μ : ι → Ω → ℝ) : Prop :=
  ∀ m : ℕ, ∀ a : Fin m → ι, Function.Injective a → ∀ E : Set Ω, MeasurableSet[𝒢] E →
    ∀ φ : Fin m → Test U, (∀ h ∈ E, ∀ i, h ∈ alive (a i) ∧ tsupport (φ i) ⊆ points (D (a i) h)) →
      (∫ h in E, cis (∑ i, X h (φ i)) ∂P) =
        ∫ h in E, charGaussian (∑ i, μ (a i) h * mass (φ i))
          (∑ i, greenCov (points (D (a i) h)) (φ i) (φ i)) ∂P

theorem meas_sub_window {K : Set ℂ} (hK : IsCompact K) : MeasurableSet {W : Window | K ⊆ points W} :=
  Lib.N34_2.measurableSet_window_subset hK

theorem meas_green {P : Measure Ω} (h𝒢 : 𝒢 ≤ mΩ) [IsFiniteMeasure P]
    {D : Ω → Window} (hD : Measurable[𝒢] D) (hDU : ∀ h, D h ≤ U) (φ : Test U) :
    AEStronglyMeasurable[𝒢] (fun h => greenCov (points (D h)) φ φ) P := by
  have h1 : AEMeasurable (fun W : Window => greenCov (points W) φ φ) (@Measure.map _ _ 𝒢 _ D (P.trim h𝒢)) :=
    Lib.N25_1.aemeasurable_greenCov_window
      ((ae_map_iff hD.aemeasurable (Lib.N25_1.measurableSet_le_window U)).2 (ae_of_all _ hDU)) φ
  obtain ⟨g, hg, he⟩ := h1.comp_measurable hD
  exact ⟨g, hg.stronglyMeasurable, ae_eq_of_ae_eq_trim he⟩

theorem norm_charG_le (a : ℝ) {v : ℝ} (hv : 0 ≤ v) : ‖charGaussian a v‖ ≤ 1 := by
  rw [charG_eq, Complex.norm_exp]
  refine Real.exp_le_one_iff.2 ?_
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_self, zero_sub]
  have : ((v : ℂ) / 2).re = v / 2 := by
    rw [show ((v : ℂ) / 2) = ((v / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [this]; linarith

variable [Countable ι] {P : Measure Ω} {alive : ι → Set Ω}
  {D : ι → Ω → Window} {μ : ι → Ω → ℝ} {X : Ω → Fld U}

omit [Countable ι] in
theorem meas_G [IsFiniteMeasure P] (H : Past U 𝒢 alive D μ) {m : ℕ} (a : Fin m → ι) (φ : Fin m → Test U) :
    AEStronglyMeasurable[𝒢] (fun h => charGaussian (∑ i, μ (a i) h * mass (φ i))
      (∑ i, greenCov (points (D (a i) h)) (φ i) (φ i))) P := by
  choose g hg he using fun i => meas_green (P := P) H.le (H.mD (a i)) (H.sub (a i)) (φ i)
  have h1 : Measurable[𝒢] (fun h => ∑ i, μ (a i) h * mass (φ i)) :=
    Finset.measurable_sum _ fun i _ => (H.mμ _).mul_const _
  have h2 : Measurable[𝒢] (fun h => ∑ i, g i h) :=
    Finset.measurable_sum _ fun i _ => (hg i).measurable
  have hc : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact this.measurable
  refine ⟨fun h => charGaussian (∑ i, μ (a i) h * mass (φ i)) (∑ i, g i h),
    (hc.comp (h1.prodMk h2)).stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.2 he] with h hh
  simp only [hh]

/-- **Given the past, the field in the surviving windows is free.** -/
theorem fresh_kernel [IsProbabilityMeasure P] [StandardBorelSpace Ω] (hU : ZBAdmissible U)
    (hX : Measurable X) (H : Past U 𝒢 alive D μ) (hF : FreshId P 𝒢 X alive D μ) :
    ∀ᵐ h₀ ∂P, ∀ m : ℕ, ∀ a : Fin m → ι, Function.Injective a → (∀ i, h₀ ∈ alive (a i)) →
      ((condExpKernel P 𝒢 h₀).map X).map (restrictField (un fun i => D (a i) h₀)) =
        gffLaw (un fun i => D (a i) h₀) (pw (fun i => D (a i) h₀) fun i => μ (a i) h₀) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨W, hW⟩ := Lib.N80_5FinGrf.exists_windows
  have key : ∀ᵐ h₀ ∂P, ∀ m : ℕ, ∀ a : Fin m → ι, Function.Injective a → ∀ n : Fin m → ℕ,
      ∀ c : Fin m → CoordJ, (∀ i, h₀ ∈ alive (a i) ∧
        tsupport (tst W U (n i) (c i)) ⊆ points (D (a i) h₀)) →
      ∫ T, cis (∑ i, X T (tst W U (n i) (c i))) ∂condExpKernel P 𝒢 h₀ =
        charGaussian (∑ i, μ (a i) h₀ * mass (tst W U (n i) (c i)))
          (∑ i, greenCov (points (D (a i) h₀)) (tst W U (n i) (c i)) (tst W U (n i) (c i))) := by
    refine ae_all_iff.2 fun m => ae_all_iff.2 fun a => ?_
    by_cases ha : Function.Injective a
    swap; · exact ae_of_all _ fun h₀ h => absurd h ha
    refine Eventually.mono (ae_all_iff.2 fun n => ae_all_iff.2 fun c => ?_) fun h₀ h _ => h
    set φ : Fin m → Test U := fun i => tst W U (n i) (c i) with hφ
    set A : Set Ω := {h | ∀ i, h ∈ alive (a i) ∧ tsupport (φ i) ⊆ points (D (a i) h)}
    have hA : MeasurableSet[𝒢] A := by
      have e : A = ⋂ i, (alive (a i) ∩ D (a i) ⁻¹' {V : Window | tsupport (φ i) ⊆ points V}) := by
        ext h; simp only [A, mem_iInter]; rfl
      rw [e]
      exact MeasurableSet.iInter fun i => (H.malive _).inter
        (H.mD _ (meas_sub_window (φ i).hasCompactSupport.isCompact))
    set f : Ω → ℂ := fun T => cis (∑ i, X T (φ i))
    have hfm : Measurable f := meas_cis.comp
      (Finset.measurable_sum _ fun i _ => (measurable_distOn_apply (φ i)).comp hX)
    have hf1 : ∀ T, ‖f T‖ ≤ 1 := fun T => (Lib.N22_1Fin.norm_cis _).le
    have hfi : Integrable f P := Integrable.of_bound hfm.aestronglyMeasurable 1 (ae_of_all _ hf1)
    set G : Ω → ℂ := fun h => charGaussian (∑ i, μ (a i) h * mass (φ i))
      (∑ i, greenCov (points (D (a i) h)) (φ i) (φ i))
    have hGm : AEStronglyMeasurable[𝒢] G P := meas_G H a φ
    have hG1 : ∀ h, ‖G h‖ ≤ 1 := fun h => norm_charG_le _
      (Finset.sum_nonneg fun i _ => Lib.N26_1Fin.greenCov_nonneg hU (H.sub _ _) _)
    have hce : P[A.indicator f | 𝒢] =ᵐ[P] A.indicator G := by
      have hGi : Integrable G P := Integrable.of_bound (hGm.mono H.le) 1 (ae_of_all _ hG1)
      have hGi' : AEStronglyMeasurable[𝒢] (A.indicator G) P := by
        obtain ⟨g, hg, he⟩ := hGm
        exact ⟨A.indicator g, hg.indicator hA, by
          filter_upwards [he] with h hh; by_cases hhA : h ∈ A <;> simp [hhA, hh]⟩
      symm
      refine ae_eq_condExp_of_forall_setIntegral_eq H.le (hfi.indicator (H.le _ hA))
        (fun E hE _ => (hGi.indicator (H.le _ hA)).integrableOn) (fun E hE _ => ?_)
        hGi'
      rw [setIntegral_indicator (H.le _ hA), setIntegral_indicator (H.le _ hA)]
      exact (hF m a ha (E ∩ A) (hE.inter hA) φ fun h hh => hh.2).symm
    have hk := condExp_ae_eq_integral_condExpKernel (μ := P) H.le (hfi.indicator (H.le _ hA))
    filter_upwards [hce, hk, Lib.CondKernelAe.ae_ae_mem_iff (P := P) hA (H.le _ hA)] with h₀ h1 h2 h3 h4
    have h5 : h₀ ∈ A := h4
    have h6 := h2.symm.trans h1
    rw [indicator_of_mem h5] at h6
    refine (integral_congr_ae ?_).trans h6
    filter_upwards [h3] with T hT
    exact (indicator_of_mem (hT.2 h5) f).symm
  filter_upwards [key] with h₀ h m a ha hal
  have hd : Disj fun i => D (a i) h₀ := fun i j hij => H.disj _ _ (ha.ne hij) h₀ ⟨hal i, hal j⟩
  have hle : (un fun i => D (a i) h₀) ≤ U := iSup_le fun i => H.sub _ _
  have : IsProbabilityMeasure ((condExpKernel P 𝒢 h₀).map X) :=
    ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine law_of_countable hd hU hle _ hW fun n c hn => ?_
  have hcm : Measurable fun T : Fld U => cis (∑ i, T (tst W U (n i) (c i))) :=
    meas_cis.comp (Finset.measurable_sum _ fun i _ => measurable_distOn_apply _)
  rw [integral_map hX.aemeasurable hcm.aestronglyMeasurable]
  refine h m a ha n c fun i => ⟨hal i, ?_⟩
  rw [tst, coe_testIncl ((hn i).trans (H.sub _ _))]
  exact (comb (W (n i)) (c i)).tsupport_subset.trans (hn i)

end CriticalFK.P211
