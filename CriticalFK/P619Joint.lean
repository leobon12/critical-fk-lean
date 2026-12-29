import CriticalFK.P619Len
import CriticalFK.P601Basic
import MoT.Pf.S24_N11

/-! P619: the field of the inside is jointly measurable in the field of the sphere, the log-radius and the shape. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

/-- A Borel set of good shapes with full measure. -/
theorem exists_good (hE : E3_transfer) (hC : E4_chain) :
    ∃ G : Set ChainShape, MeasurableSet G ∧ (∀ a ∈ G, Good a) ∧ ∀ᵐ a ∂chainShapeLaw whole, a ∈ G := by
  have := hC.1
  obtain ⟨G, h1, h2, h3⟩ := (uGood.nullMeasurableSet (chainShapeLaw whole)).exists_measurable_subset_ae_eq
  refine ⟨G, h2, fun a ha => h1 ha, ?_⟩
  filter_upwards [ae_good hE hC, h3.mem_iff] with a ha hb
  exact hb.2 ha

theorem measurable_extension (z : ℂ) : Measurable fun a : ChainShape => openExtension a.1 z := by
  unfold openExtension
  by_cases h : z ∈ ball (0 : ℂ) 1
  · simp only [h, dite_true]
    exact ((ContinuousMap.measurable_iff_eval (g := fun f : InteriorMap => f)).1 measurable_id (⟨z, h⟩ : OpenDisk)).comp measurable_fst
  · simp only [h, dite_false]; exact measurable_const

variable {G : Set ChainShape}

/-- The chart, replaced by the identity off `G`. -/
def gChart (G : Set ChainShape) (y : ℝ × ChainShape) (z : ℂ) : ℂ := if y.2 ∈ G then S49.seamChart y.1 y.2 z else z

theorem gChart_eq {y : ℝ × ChainShape} (h : y.2 ∈ G) : gChart G y = S49.seamChart y.1 y.2 := by
  funext z; exact ite_eq_left h

theorem gChart_conf (hG : ∀ a ∈ G, Good a) (y : ℝ × ChainShape) : Conf (gChart G y) pWin deletedPlane := by
  by_cases h : y.2 ∈ G
  · obtain ⟨φ, hφ⟩ := good_closed (hG _ h)
    rw [gChart_eq h]; exact hφ.conf _
  · have : gChart G y = fun z => z := by funext z; exact ite_eq_right h
    rw [this]
    refine ⟨differentiableOn_id, injOn_id _, fun u hu => MoT.S08K.mem_del.2 ?_⟩
    rw [P625.points_ring] at hu
    exact norm_pos_iff.1 hu.1

theorem measurable_gChart (mG : MeasurableSet G) (z : ℂ) : Measurable fun y : ℝ × ChainShape => gChart G y z := by
  refine Measurable.ite (measurable_snd mG) ?_ measurable_const
  exact (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_fst)).mul ((measurable_extension z).comp measurable_snd)

/-- **The field of the inside is jointly measurable.** -/
theorem measurable_inside (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) :
    Measurable fun p : CField × ℝ × ChainShape => chg 2 pWin (gChart G p.2) p.1 := by
  refine IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily (gChart G) (fun y => corr 2 (gChart G y))
    (fun y => (gChart_conf hG y).diff) (fun y => (gChart_conf hG y).inj) (fun y => (gChart_conf hG y).maps) (fun z _ => measurable_gChart mG z)
    (fun y => (gChart_conf hG y).corr_cont 2) fun z hz => ?_
  have hd : Measurable fun y => deriv (gChart G y) z := by
    set t : ℕ → ℂ := fun n => ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) with ht
    have ht0 : Tendsto t atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [ht, Function.comp_def] using this
      · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        show t n ≠ 0
        simpa only [ht, ne_eq, Complex.ofReal_eq_zero] using this.ne'
    refine measurable_of_tendsto_metrizable (f := fun n y => (t n)⁻¹ • (gChart G y (z + t n) - gChart G y z))
      (fun n => ?_) (tendsto_pi_nhds.2 fun y => ?_)
    · simp only [smul_eq_mul]
      exact ((measurable_gChart mG _).sub (measurable_gChart mG _)).const_mul _
    · exact (((gChart_conf hG y).diff.differentiableAt (pWin.isOpen.mem_nhds hz)).hasDerivAt.tendsto_slope_zero).comp ht0
  exact measurable_const.mul (Real.measurable_log.comp hd.norm)

/-- The perimeter, a Borel function which is right on `G`. -/
def gEll (G : Set ChainShape) (p : CField × ℝ × ChainShape) : ℝ≥0∞ := perim 2 (chg 2 pWin (gChart G p.2) p.1)

theorem gEll_eq {h : CField} {t : ℝ} {a : ChainShape} (ha : a ∈ G) : gEll G (h, t, a) = ell t a h := by
  rw [gEll, gChart_eq (y := (t, a)) ha]; rfl

theorem measurable_perim : Measurable (perim 2 : PField → ℝ≥0∞) := (Measure.measurable_coe MeasurableSet.univ).comp P601.measurable_circleLen

theorem measurable_gEll (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) : Measurable (gEll G) := measurable_perim.comp (measurable_inside mG hG)

end CriticalFK.P619
