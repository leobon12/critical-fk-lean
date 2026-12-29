import CriticalFK.P619Joint

/-! P776: almost every shape of the chain is a Riemann map, from `E4_chain` alone. A loop without a Riemann map has the
log-radius `log 0 = 0`, and by the product form of the Campbell measure no loop has log-radius 0. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P776
open S49 S08
open ST3 (LoopCollection Loop Occurrence occurrenceLoop)

/-- A shape which comes from a loop with a Riemann map. -/
def Good (a : ChainShape) : Prop := ∃ L : Loop, conformalRadius L ≠ 0 ∧ a.1 = normalizedMap L

theorem riemann_of_radius {L : Loop} (h : conformalRadius L ≠ 0) : RiemannMapAtZero L (interiorMap L) := by
  by_cases hex : ∃ f, RiemannMapAtZero L f
  · rw [interiorMap, dite_eq_left hex]; exact hex.choose_spec
  · refine absurd ?_ h
    have hf : openExtension (0 : InteriorMap) = fun _ => 0 := by funext z; simp [openExtension]
    rw [conformalRadius, interiorMap, dite_eq_right hex, hf]
    simp

/-- The chart of a good shape is conformal on the punctured disk. -/
theorem Good.conf {a : ChainShape} (h : Good a) (t : ℝ) : Conf (S49.seamChart t a) pWin deletedPlane := by
  obtain ⟨L, hr, ha⟩ := h
  obtain ⟨hd, hi, -, h0, -, -⟩ := riemann_of_radius hr
  have hsub : points pWin ⊆ ball (0 : ℂ) 1 := by
    rw [P625.points_ring]; exact fun u hu => by simpa using hu.2
  set c : ℂ := (Real.exp t : ℂ) * (((conformalRadius L)⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne')
    (Complex.ofReal_ne_zero.2 (inv_ne_zero hr))
  have he : S49.seamChart t a = fun u => c * openExtension (interiorMap L) u := by
    funext u
    rw [S49.seamChart, ha, normalizedMap, P619.openExtension_smul, ← mul_assoc]
  have hinj : InjOn (openExtension (interiorMap L)) (ball 0 1) := by
    intro x hx y hy hxy
    simp only [openExtension, hx, hy, dite_true] at hxy
    exact congrArg Subtype.val (hi hxy)
  rw [he]
  refine ⟨(hd.mono hsub).const_mul c, fun x hx y hy hxy => hinj (hsub hx) (hsub hy) (mul_left_cancel₀ hc0 hxy),
    fun u hu => MoT.S08K.mem_del.2 (mul_ne_zero hc0 fun hz => ?_)⟩
  have h1 : u = 0 := hinj (hsub hu) (mem_ball_self one_pos) (hz.trans h0.symm)
  rw [P625.points_ring, h1] at hu
  simp [ring] at hu

theorem uGood : LQGMetric.UMeasurableSet {a : ChainShape | Good a} := by
  let := P12.loop_complete
  let := P12.loop_secondCountable
  have h1 : MeasurableSet {x : ST3.ParametrizedLoop × ℝ × ℝ | conformalRadius (ST3.loopOf x.1) ≠ 0} :=
    ((P170.measurable_conformalRadius.comp (ST3.loopOf_continuous.measurable.comp measurable_fst))
      (measurableSet_singleton (0 : ℝ))).compl
  have h2 : {a : ChainShape | Good a} = (fun x : ST3.ParametrizedLoop × ℝ × ℝ =>
      ((normalizedMap (ST3.loopOf x.1), x.2) : ChainShape)) '' {x | conformalRadius (ST3.loopOf x.1) ≠ 0} := by
    ext a
    constructor
    · rintro ⟨L, hL, e⟩
      obtain ⟨f, rfl⟩ : ∃ f, ST3.loopOf f = L := Quot.exists_rep L
      exact ⟨(f, a.2), hL, Prod.ext e.symm rfl⟩
    · rintro ⟨⟨f, d⟩, hf, rfl⟩
      exact ⟨ST3.loopOf f, hf, rfl⟩
  rw [h2]
  exact LQGMetric.UMeasurableSet.image ((P170.measurable_normalizedMap.comp
    (ST3.loopOf_continuous.measurable.comp measurable_fst)).prodMk measurable_snd) h1

/-- **Almost every shape is good.** -/
theorem ae_good (hC : E4_chain) : ∀ᵐ a ∂chainShapeLaw whole, Good a := by
  have := hC.1
  obtain ⟨B, hB, mB, hBe⟩ := (uGood.nullMeasurableSet (chainShapeLaw whole)).compl.exists_measurable_subset_ae_eq
  rw [ae_iff]
  refine (measure_congr hBe).symm.trans ?_
  have mA : MeasurableSet (({0}ᶜ : Set ℝ) ×ˢ B) := (measurableSet_singleton 0).compl.prod mB
  have h0 : chainCampbell whole (({0}ᶜ : Set ℝ) ×ˢ B) = 0 := by
    rw [P170.chainCampbell_eq, Measure.bind_apply mA P170.measurable_chainKernel.aemeasurable,
      ← lintegral_zero (μ := whole)]
    refine lintegral_congr fun Γ => ?_
    rw [P170.chainKernel, Measure.sum_apply _ mA, ENNReal.tsum_eq_zero]
    intro i
    simp only
    split_ifs with hs
    swap
    · rfl
    refine (Measure.dirac_apply' _ mA).trans (indicator_of_notMem ?_ _)
    rintro ⟨h1, h2⟩
    refine hB h2 ⟨occurrenceLoop i, fun hr => h1 ?_, rfl⟩
    show Real.log _ = 0
    rw [hr, Real.log_zero]
  have hpi : ENNReal.ofReal (1 / Real.pi ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (by have := Real.pi_pos; positivity)).ne'
  rw [hC.2.2.1, Measure.smul_apply, Measure.prod_prod, smul_eq_mul] at h0
  have hv : (volume : Measure ℝ) ({0}ᶜ : Set ℝ) ≠ 0 := by
    rw [measure_compl (measurableSet_singleton 0) (by simp)]; simp
  exact ((mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hpi)).resolve_left hv)

theorem exists_good (hC : E4_chain) :
    ∃ G : Set ChainShape, MeasurableSet G ∧ (∀ a ∈ G, Good a) ∧ ∀ᵐ a ∂chainShapeLaw whole, a ∈ G := by
  have := hC.1
  obtain ⟨G, h1, h2, h3⟩ := (uGood.nullMeasurableSet (chainShapeLaw whole)).exists_measurable_subset_ae_eq
  refine ⟨G, h2, fun a ha => h1 ha, ?_⟩
  filter_upwards [ae_good hC, h3.mem_iff] with a ha hb
  exact hb.2 ha

end CriticalFK.P776
