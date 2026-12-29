import CriticalFK.P1333Bridge
import CriticalFK.P1298Plan
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Stretched bridges: a Markov kernel of the duration, jointly continuous in duration and
endpoint, and the limit of the raw words of given length and endpoint, both with a test function
which reads the duration too. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1426
open I01

/-- Law of the path of n raw steps with endpoint z (zero if the endpoint is impossible). -/
def wordPath (P : ℝ) (n : ℕ) (z : ℤ × ℤ) : Measure S12.SidePath :=
  (S12.normalizeRestriction (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)
    {w | S12.integerEndpoint w = z}).map fun w => stepWordPath P (List.ofFn w)

/-- The stretched bridge; a fixed path at durations which are not positive. -/
def bridgePath (ζ : ℝ × ℝ) (t : ℝ) : Measure S12.SidePath :=
  if 0 < t then (S12.pairBridge t ζ).map (P1333.stretch (Real.toNNReal t⁻¹))
  else Measure.dirac P1333.nilPath

theorem wordPath_mass (P : ℝ) (n : ℕ) (z : ℤ × ℤ) :
    IsFiniteMeasure (wordPath P n z) ∧ wordPath P n z univ ≤ 1 := by
  obtain ⟨h1, h2⟩ := P1333.normalize_cases (S08.rawWordLaw S03.cStar S03.f S03.gTilde n)
    {w | S12.integerEndpoint w = z}
  refine ⟨by unfold wordPath; infer_instance, ?_⟩
  rw [wordPath, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ]
  exact h2

theorem wordPath_integral (P : ℝ) (n : ℕ) (z : ℤ × ℤ) (h : S12.SidePath →ᵇ ℝ) :
    ∫ p, h p ∂wordPath P n z = P1333.wordMean P n z h := by
  rw [wordPath, integral_map (measurable_of_countable _).aemeasurable
    h.continuous.measurable.aestronglyMeasurable]
  rfl

theorem stretch_measurable (c : ℝ≥0) : Measurable (P1333.stretch c) := P443.measurable_blend _ _ _

instance bridgePath_probability (ζ : ℝ × ℝ) (t : ℝ) : IsProbabilityMeasure (bridgePath ζ t) := by
  unfold bridgePath
  split_ifs with h
  · have := (P442.L7_8_kernel_of t h ζ).1.1
    constructor
    rw [Measure.map_apply (stretch_measurable _) MeasurableSet.univ, preimage_univ, measure_univ]
  · infer_instance

theorem bridgePath_integral (ζ : ℝ × ℝ) {t : ℝ} (ht : 0 < t) (h : S12.SidePath →ᵇ ℝ) :
    ∫ p, h p ∂bridgePath ζ t = P1333.bridgeMean t ζ h := by
  rw [bridgePath, ite_eq_left ht, integral_map (stretch_measurable _).aemeasurable
    h.continuous.measurable.aestronglyMeasurable]
  rfl

abbrev Test := ℝ × S12.SidePath →ᵇ ℝ

def wordTest (P : ℝ) (n : ℕ) (z : ℤ × ℤ) (f : Test) : ℝ :=
  ∫ p, f ((n : ℝ) / F05.peelingTime P, p) ∂wordPath P n z

def bridgeTest (ζ : ℝ × ℝ) (t : ℝ) (f : Test) : ℝ := ∫ p, f (t, p) ∂bridgePath ζ t

theorem bound_test (μ : Measure S12.SidePath) (h : μ univ ≤ 1) (f : Test) (t : ℝ) :
    |∫ p, f (t, p) ∂μ| ≤ ‖f‖ := by
  have : IsFiniteMeasure μ := ⟨h.trans_lt ENNReal.one_lt_top⟩
  have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := fun p => f (t, p)) (C := ‖f‖)
    (ae_of_all _ fun w => f.norm_coe_le_norm _)
  exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) (ENNReal.toReal_mono ENNReal.one_ne_top h))

theorem wordTest_tendsto {P t : ℕ → ℝ} {z : ℕ → ℤ × ℤ} {T : ℝ} {Z : ℝ × ℝ}
    (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (hT : 0 < T)
    (ht : Tendsto t atTop (𝓝 T))
    (hz : Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 Z)) (f : Test) :
    Tendsto (fun j => wordTest (P j) (S12.stepCount (P j) (t j)) (z j) f) atTop
      (𝓝 (bridgeTest Z T f)) := by
  refine P1298.moving_limit _ _ ⟨fun j => (wordPath_mass _ _ _).1, inferInstance, fun h => ?_⟩
    (by simp) _ T (P443.duration_tendsto hP1 hP hT ht) f
  rw [bridgePath_integral Z hT]
  simp only [wordPath_integral]
  exact P1333.wordMean_tendsto hP1 hP hT ht hz h

/-- Every endpoint is a limit of scaled lattice points. -/
theorem lattice_tendsto (Z : ℝ × ℝ) {P : ℕ → ℝ} (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) :
    Tendsto (fun j => S12.scaledEndpoint (P j) (round (Z.1 * P j), round (Z.2 * P j))) atTop
      (𝓝 Z) := by
  have h : ∀ a : ℝ, Tendsto (fun j => (round (a * P j) : ℝ) / P j) atTop (𝓝 a) := fun a => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hP.inv_tendsto_atTop
    have h0 : 0 < P j := zero_lt_one.trans (hP1 j)
    have e : (round (a * P j) : ℝ) / P j - a = -(a * P j - round (a * P j)) / P j := by
      field_simp; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos h0, Pi.inv_apply, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 h0.le) ((abs_sub_round _).trans (by norm_num))
  exact (h Z.1).prodMk_nhds (h Z.2)

/-- Joint continuity, by a diagonal choice of scales and lattice points. -/
theorem bridgeTest_tendsto {t : ℕ → ℝ} {ζ : ℕ → ℝ × ℝ} {T : ℝ} {Z : ℝ × ℝ} (hT : 0 < T)
    (h0 : ∀ k, 0 < t k) (ht : Tendsto t atTop (𝓝 T)) (hζ : Tendsto ζ atTop (𝓝 Z)) (f : Test) :
    Tendsto (fun k => bridgeTest (ζ k) (t k) f) atTop (𝓝 (bridgeTest Z T f)) := by
  have hs : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hs1 : ∀ j : ℕ, (1:ℝ) < (j : ℝ) + 2 := fun j => by have := j.cast_nonneg (α := ℝ); linarith
  have hex : ∀ k : ℕ, ∃ (P : ℝ) (z : ℤ × ℤ), 1 < P ∧ (k : ℝ) ≤ P ∧
      dist (S12.scaledEndpoint P z) (ζ k) < 1 / ((k : ℝ) + 1) ∧
      dist (wordTest P (S12.stepCount P (t k)) z f) (bridgeTest (ζ k) (t k) f) <
        1 / ((k : ℝ) + 1) := fun k => by
    have hl := lattice_tendsto (ζ k) hs1 hs
    have hw := wordTest_tendsto hs1 hs (h0 k) (tendsto_const_nhds (x := t k)) hl f
    have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨j, a1, a2, a3⟩ := ((hs.eventually_ge_atTop (k : ℝ)).and
      (((Metric.tendsto_nhds.1 hl) _ hk).and ((Metric.tendsto_nhds.1 hw) _ hk))).exists
    exact ⟨_, _, hs1 j, a1, a2, a3⟩
  choose P z b1 b2 b3 b4 using hex
  have hP : Tendsto P atTop atTop := tendsto_atTop_mono b2 tendsto_natCast_atTop_atTop
  have hone := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hz : Tendsto (fun k => S12.scaledEndpoint (P k) (z k)) atTop (𝓝 Z) :=
    hζ.congr_dist (squeeze_zero (fun _ => dist_nonneg)
      (fun k => by rw [dist_comm]; exact (b3 k).le) hone)
  exact (wordTest_tendsto b1 hP hT ht hz f).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun k => (b4 k).le) hone)

theorem bridgeTest_continuousOn (ζ : ℝ × ℝ) (f : Test) :
    ContinuousOn (fun t => bridgeTest ζ t f) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.2 fun t T h => ?_
  exact bridgeTest_tendsto T.2 (fun k => (t k).2)
    ((continuous_subtype_val.tendsto T).comp h) tendsto_const_nhds f

theorem bridgePath_measurable (ζ : ℝ × ℝ) : Measurable (bridgePath ζ) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {F : Set S12.SidePath | IsClosed F}) ?_ isPiSystem_isClosed fun F hF => ?_
  · rw [← borel_eq_generateFrom_isClosed]; exact BorelSpace.measurable_eq
  have hm : ∀ n : ℕ, Measurable fun t => ∫⁻ p, (hF.apprSeq n p : ℝ≥0∞) ∂bridgePath ζ t := by
    intro n
    let h : S12.SidePath →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p => (hF.apprSeq n p : ℝ)) (by fun_prop) 1 fun p => by
        rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hF n p
    let f : Test := h.compContinuous ⟨Prod.snd, continuous_snd⟩
    have e : ∀ t, ∫⁻ p, (hF.apprSeq n p : ℝ≥0∞) ∂bridgePath ζ t =
        ENNReal.ofReal (bridgeTest ζ t f) := fun t => by
      rw [bridgeTest, ofReal_integral_eq_lintegral_ofReal]
      · refine lintegral_congr fun p => ?_
        exact (ENNReal.ofReal_coe_nnreal).symm
      · exact P1298.bdd_integrable _ h.continuous.measurable ‖h‖ fun p => h.norm_coe_le_norm p
      · exact ae_of_all _ fun p => NNReal.coe_nonneg _
    simp only [e]
    refine ENNReal.measurable_ofReal.comp ?_
    have hp : (fun t => bridgeTest ζ t f) =
        (Ioi (0:ℝ)).piecewise (fun t => bridgeTest ζ t f) fun _ => h P1333.nilPath := by
      funext t
      by_cases ht : t ∈ Ioi (0:ℝ)
      · rw [piecewise_eq_of_mem _ _ _ ht]
      · rw [piecewise_eq_of_notMem _ _ _ ht, bridgeTest, bridgePath,
          ite_eq_right (show ¬ 0 < t from ht), integral_dirac]; rfl
    rw [hp]
    exact (bridgeTest_continuousOn ζ f).measurable_piecewise continuousOn_const measurableSet_Ioi
  refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun t => ?_)
  exact HasOuterApproxClosed.tendsto_lintegral_apprSeq hF _

/-- The stretched bridge as a kernel of the duration. -/
def bridgeKernel (ζ : ℝ × ℝ) : Kernel ℝ S12.SidePath := ⟨bridgePath ζ, bridgePath_measurable ζ⟩

instance (ζ : ℝ × ℝ) : IsMarkovKernel (bridgeKernel ζ) := ⟨bridgePath_probability ζ⟩

end CriticalFK.P1426
