import CriticalFK.P383HeatPower
import CriticalFK.P383ColdCount

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P383
open PositiveQMetric AlmostSureLFPP.Exq
open HigherDimLQGMetric (normLGFLaw)
open LQGMetric (heatMollify)

def rawHeatEvent (ε t : ℝ) (ij : ℤ × ℤ) : Set (Distribution 2) :=
  {g | ∃ w : ℂ, ‖w - boxCenter ε ij‖ ≤ 2 * ε ∧
    t * Real.log ε⁻¹ < |heatMollify ε (toC g) w|}

def rawHeatCount (ε t : ℝ) (g : Distribution 2) : ℕ :=
  ((boxIndices ε).filter fun ij => g ∈ rawHeatEvent ε t ij).card

theorem rawHeatCount_bound {ε η t k D : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : 0 < η)
    (hE : ∀ ij ∈ boxIndices ε, normLGFLaw 2 (rawHeatEvent ε t ij) ≤
      ENNReal.ofReal (D * ε ^ k)) :
    normLGFLaw 2 {g | η < ε * (rawHeatCount ε t g : ℝ)} ≤
      ENNReal.ofReal (25 * D / η * ε ^ (k - 1)) := by
  have hset : {g | η < ε * (rawHeatCount ε t g : ℝ)} =
      {g | η / ε < (rawHeatCount ε t g : ℝ)} := by
    ext g
    simp only [mem_ofPred_eq, div_lt_iff₀ hε, mul_comm]
  rw [hset]
  have hmark := finite_event_count (normLGFLaw 2) (boxIndices ε)
    (rawHeatEvent ε t) (div_pos hη hε) hE
  have hcard : ((boxIndices ε).card : ℝ≥0∞) ≤ ENNReal.ofReal (25 * ε⁻¹ ^ 2) := by
    simpa using ENNReal.ofReal_le_ofReal (boxIndices_card hε hε1)
  have hm : ((boxIndices ε).card : ℝ≥0∞) * ENNReal.ofReal (D * ε ^ k) ≤
      ENNReal.ofReal (25 * ε⁻¹ ^ 2) * ENNReal.ofReal (D * ε ^ k) := by
    gcongr
  refine hmark.trans ((ENNReal.div_le_div_right hm _).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos (div_pos hη hε)]
  apply le_of_eq
  congr 1
  rw [Real.rpow_sub_one hε.ne']
  field_simp

/-- The expected number argument, valid for the full collection of dependent
heat boxes. -/
theorem rawHeatCount_tendsto {t η : ℝ} (ht : Real.sqrt 2 < t) (hη : 0 < η) :
    Tendsto (fun ε => normLGFLaw 2 {g | η < ε * (rawHeatCount ε t g : ℝ)})
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, D, hk, hD, htail⟩ := heat_ball_power ht
  have hpow : Tendsto (fun ε : ℝ => ε ^ (k - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε ^ (k - 1)) (𝓝[>] 0) (𝓝 (0 ^ (k - 1))) :=
      ((Real.continuous_rpow_const (sub_pos.mpr hk).le).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow (sub_pos.mpr hk).ne'] using h
  have hbound : Tendsto (fun ε : ℝ => ENNReal.ofReal (25 * D / η * ε ^ (k - 1)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul hpow : Tendsto (fun ε : ℝ => 25 * D / η * ε ^ (k - 1))
        (𝓝[>] 0) (𝓝 (25 * D / η * 0)))
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Filter.Eventually.of_forall fun _ => bot_le)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 / 2 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hsmall, htail] with ε hε hs he
  exact rawHeatCount_bound hε (by linarith) hη
    (fun ij hij => he _ (boxCenter_bound hε hs hij))

theorem real_tail_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Tendsto (fun A : ℝ => μ {ω | A < |f ω|}) atTop (𝓝 0) := by
  have hmeas (A : ℝ) : NullMeasurableSet {ω | A < |f ω|} μ :=
    (measurableSet_lt measurable_const hf.abs).nullMeasurableSet
  have hant : Antitone (fun A : ℝ => {ω | A < |f ω|}) :=
    fun A B hAB ω hω => lt_of_le_of_lt hAB hω
  have hinter : (⋂ A : ℝ, {ω | A < |f ω|}) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h => lt_irrefl _ (h |f ω|)
  have hh := tendsto_measure_iInter_atTop hmeas hant ⟨0, measure_ne_top _ _⟩
  simpa only [Function.comp_def, hinter, measure_empty] using hh

end CriticalFK.P383
