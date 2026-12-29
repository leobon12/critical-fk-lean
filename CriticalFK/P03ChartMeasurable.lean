import IGBlueprint.Lib.N29_2ChartPullback
import SupercriticalConformalCovariance.Frozen.ConfPullbackField
import CriticalFK.P03ParameterTransfer

/-! Joint measurable coordinate comparisons on fixed observation windows.
The chart and field may be dependent. This supplies the measurable-event
step of C2.15(b), while its reference covariance and joint AC remain inputs. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped ENNReal
namespace CriticalFK.P03

theorem confPullbackField_eq_pullAdd {U V : Window} {f : ℂ → ℂ}
    (Q : ℝ) (hf : IsConformalBijection f V U) (h : Fld U) :
    confPullbackField Q hf h = pullAdd V f (fun z => Q * Real.log ‖deriv f z‖) h := by
  have hg : ContinuousOn (fun z => Q * Real.log ‖deriv f z‖) (points V) := by
    refine continuousOn_const.mul (((hf.1.deriv V.isOpen).continuousOn.norm).log ?_)
    exact fun z hz => norm_ne_zero_iff.2
      (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hf.1 hf.2.injOn hz)
  obtain ⟨P, hP, -, hformula⟩ := IGBlueprint.Lib.PlaneTurn.pullAdd_formula_with_testValues
    hf.1 hf.2.injOn hf.2.mapsTo
  have he (φ : Test V) : P φ = confPushTest hf φ := by
    ext y
    rw [hP]
    change (f '' points V).indicator
      (fun z => ‖deriv (Function.invFunOn f (points V)) z‖ ^ 2 * φ (Function.invFunOn f (points V) z)) y =
      (points U).indicator
      (fun z => ‖deriv (Function.invFunOn f (points V)) z‖ ^ 2 * φ (Function.invFunOn f (points V) z)) y
    rw [show f '' points V = points U from hf.2.image_eq]
  ext φ
  rw [hformula _ hg, he]
  change h (confPushTest hf φ) + Distribution.ofFun V _ volume ⊤ φ = _
  rw [Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by simp [smul_eq_mul, mul_comm]

theorem measurable_chart_deriv {T : Type} [MeasurableSpace T]
    {V : Window} {f : T → ℂ → ℂ}
    (hf : ∀ t, DifferentiableOn ℂ (f t) (points V))
    (hm : ∀ z ∈ points V, Measurable fun t => f t z) {z : ℂ} (hz : z ∈ points V) :
    Measurable fun t => deriv (f t) z := by
  have hb : ∀ w, Measurable fun t => (points V).indicator (f t) w := fun w => by
    by_cases hw : w ∈ points V
    · simpa only [indicator_of_mem hw] using hm w hw
    · simpa only [indicator_of_notMem hw] using measurable_const
  refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun t =>
    (n : ℂ) * ((points V).indicator (f t) (z + (n : ℂ)⁻¹) -
      (points V).indicator (f t) z))
    (fun n => measurable_const.mul ((hb _).sub (hb _))) (tendsto_pi_nhds.2 fun t => ?_)
  have hd : HasDerivAt ((points V).indicator (f t)) (deriv (f t) z) z :=
    (((hf t).differentiableAt (V.isOpen.mem_nhds hz)).hasDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (V.isOpen.mem_nhds hz) fun w hw => indicator_of_mem hw _)
  have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
    simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [smul_eq_mul] using hd.hasFDerivAt.lim (1 : ℂ) hn

/-- The actual SCC field interface, jointly in a pointwise measurable family
of conformal charts and the distribution-valued input. -/
theorem measurable_conformal_field_family {T : Type} [MeasurableSpace T]
    {U V : Window} (Q : ℝ) (f : T → ℂ → ℂ)
    (hf : ∀ t, IsConformalBijection (f t) V U)
    (hm : ∀ z ∈ points V, Measurable fun t => f t z) :
    Measurable fun p : T × Fld U => confPullbackField Q (hf p.1) p.2 := by
  have hg (t : T) : ContinuousOn (fun z => Q * Real.log ‖deriv (f t) z‖) (points V) := by
    refine continuousOn_const.mul ((((hf t).1.deriv V.isOpen).continuousOn.norm).log ?_)
    exact fun z hz => norm_ne_zero_iff.2
      (QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen (hf t).1 (hf t).2.injOn hz)
  have h := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily f
    (fun t z => Q * Real.log ‖deriv (f t) z‖) (fun t => (hf t).1)
    (fun t => (hf t).2.injOn) (fun t => (hf t).2.mapsTo) hm hg
    (fun z hz => measurable_const.mul (Real.measurable_log.comp
      (measurable_chart_deriv (fun t => (hf t).1) hm hz).norm))
  simp_rw [confPullbackField_eq_pullAdd]
  exact h.comp measurable_swap

/-- Equality for all endpoints is a joint Borel event, not an uncountable
intersection of pointwise measurable events. -/
theorem measurableSet_chart_comparison {T : Type} [MeasurableSpace T]
    {U V : Window} (Q : ℝ) (f : T → ℂ → ℂ)
    (hf : ∀ t, IsConformalBijection (f t) V U)
    (hm : ∀ z ∈ points V, Measurable fun t => f t z)
    (M : Fld U → C(U × U, ℝ≥0∞)) (N : Fld V → C(V × V, ℝ≥0∞))
    (hM : Measurable M) (hN : Measurable N) :
    MeasurableSet {p : T × Fld U | ∀ x y : V,
      N (confPullbackField Q (hf p.1) p.2) (x, y) =
        M p.2 (⟨f p.1 x, (hf p.1).2.mapsTo x.2⟩, ⟨f p.1 y, (hf p.1).2.mapsTo y.2⟩)} := by
  let a : T × Fld U → C(V × V, ℝ≥0∞) :=
    fun p => N (confPullbackField Q (hf p.1) p.2)
  let F (t : T) : C(V, U) := ⟨fun x => ⟨f t x, (hf t).2.mapsTo x.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 (hf t).1.continuousOn).subtype_mk _⟩
  let b : T × Fld U → C(V × V, ℝ≥0∞) :=
    fun p => (M p.2).comp ((F p.1).prodMap (F p.1))
  have ha : Measurable a := hN.comp (measurable_conformal_field_family Q f hf hm)
  have hb : Measurable b := by
    apply ContinuousMap.measurable_iff_eval.2
    intro xy
    have hx : Measurable fun p : T × Fld U => F p.1 xy.1 :=
      ((hm xy.1 xy.1.2).comp measurable_fst).subtype_mk
    have hy : Measurable fun p : T × Fld U => F p.1 xy.2 :=
      ((hm xy.2 xy.2.2).comp measurable_fst).subtype_mk
    exact continuous_eval.measurable.comp ((hM.comp measurable_snd).prodMk (hx.prodMk hy))
  have he : {p | ∀ x y : V,
      N (confPullbackField Q (hf p.1) p.2) (x, y) =
        M p.2 (⟨f p.1 x, (hf p.1).2.mapsTo x.2⟩, ⟨f p.1 y, (hf p.1).2.mapsTo y.2⟩)} =
      {p | a p = b p} := by
    ext p
    exact ⟨fun h => DFunLike.ext _ _ (fun xy => h xy.1 xy.2),
      fun h x y => DFunLike.congr_fun h (x, y)⟩
  rw [he]
  exact measurableSet_eq_fun ha hb

/-- Fubini transfers fixed-chart covariance to any jointly absolutely
continuous parameter-field law. The comparison measurability is discharged. -/
theorem sampled_conformal_covariance {T : Type} [MeasurableSpace T]
    {U V : Window} (Q : ℝ) (f : T → ℂ → ℂ)
    (hf : ∀ t, IsConformalBijection (f t) V U)
    (hm : ∀ z ∈ points V, Measurable fun t => f t z)
    (M : Fld U → C(U × U, ℝ≥0∞)) (N : Fld V → C(V × V, ℝ≥0∞))
    (hM : Measurable M) (hN : Measurable N)
    (ν : Measure T) (μ : Measure (Fld U)) [SFinite μ]
    (law : Measure (T × Fld U)) (hlaw : law ≪ ν.prod μ)
    (hfixed : ∀ t, ∀ᵐ h ∂μ, ∀ x y : V,
      N (confPullbackField Q (hf t) h) (x, y) =
        M h (⟨f t x, (hf t).2.mapsTo x.2⟩, ⟨f t y, (hf t).2.mapsTo y.2⟩)) :
    ∀ᵐ p ∂law, ∀ x y : V,
      N (confPullbackField Q (hf p.1) p.2) (x, y) =
        M p.2 (⟨f p.1 x, (hf p.1).2.mapsTo x.2⟩, ⟨f p.1 y, (hf p.1).2.mapsTo y.2⟩) :=
  sampled_parameter_transfer ν μ law hlaw _
    (measurableSet_chart_comparison Q f hf hm M N hM hN) hfixed

end CriticalFK.P03
