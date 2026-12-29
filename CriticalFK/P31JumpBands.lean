import CriticalFK.P31SignedPowerIntegrals
import CriticalFK.P31PoissonCumulant

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma half_abs_tail_mass {κ r ε : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hε : 0 < ε) :
    halfMeasure κ r {x : ℝ | ε < |x|} = ENNReal.ofReal (κ * ε ^ (-r) / r) := by
  rw [← half_tail_mass hκ hr hε]
  apply measure_congr
  filter_upwards [half_ae_pos κ r] with x hx
  simp only [mem_setOf_eq, mem_Ioi, abs_of_pos hx]

lemma levy_tail_mass {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    levyMeasure c r skew {x : ℝ | ε < |x|} =
      ENNReal.ofReal (c * (1 + positiveWeight skew r) * ε ^ (-(r : ℝ)) / r) := by
  have hA : MeasurableSet {x : ℝ | ε < |x|} := measurableSet_lt measurable_const measurable_abs
  have hr : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one r.property.1
  have hw := (positiveWeight_pos skew r).le
  rw [← setLIntegral_one, ← lintegral_indicator hA,
    levy_lintegral _ _ _ (measurable_const.indicator hA)]
  have he : (fun x => {x : ℝ | ε < |x|}.indicator (fun _ => (1 : ℝ≥0∞)) (-x)) =
      {x : ℝ | ε < |x|}.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : ε < |x| <;> simp [hx]
  rw [he, lintegral_indicator hA, lintegral_indicator hA, setLIntegral_one, setLIntegral_one,
    half_abs_tail_mass (mul_nonneg hc hw) hr hε, half_abs_tail_mass hc hr hε,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

def jumpBand (ε δ : ℝ) : Set ℝ := {x | ε < |x| ∧ |x| ≤ δ}

def bandMark (ε δ : ℝ) : ℝ → ℝ := (jumpBand ε δ).indicator id

lemma measurableSet_jumpBand (ε δ : ℝ) : MeasurableSet (jumpBand ε δ) :=
  (measurableSet_lt measurable_const measurable_abs).inter
    (measurableSet_le measurable_abs measurable_const)

lemma measurable_bandMark (ε δ : ℝ) : Measurable (bandMark ε δ) :=
  measurable_id.indicator (measurableSet_jumpBand ε δ)

lemma bandMark_bound {ε δ : ℝ} (hδ : 0 ≤ δ) : ∀ x, |bandMark ε δ x| ≤ δ := by
  intro x
  by_cases hx : x ∈ jumpBand ε δ
  · simpa only [bandMark, indicator_of_mem hx, id_eq] using hx.2
  · simp only [bandMark, indicator_of_notMem hx, abs_zero]
    exact hδ

lemma finite_jumpBand {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {ε δ : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure ((levyMeasure c r skew).restrict (jumpBand ε δ)) := by
  constructor
  rw [Measure.restrict_apply_univ]
  refine lt_of_le_of_lt (measure_mono
    (show jumpBand ε δ ⊆ {x : ℝ | ε < |x|} from fun x hx => hx.1)) ?_
  rw [levy_tail_mass hc r skew hε]
  exact ENNReal.ofReal_lt_top

lemma varianceRate_pos {c δ : ℝ} (hc : 0 < c) (r : Index) (skew : Bool)
    (hδ : 0 < δ) : 0 < varianceRate c r skew δ := by
  have hw := positiveWeight_pos skew r
  have hr : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  unfold varianceRate
  positivity

lemma jumpBand_variance {c : ℝ} (hc : 0 ≤ c) (r : Index) (skew : Bool)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ x, (bandMark ε δ x) ^ 2 ∂(levyMeasure c r skew).restrict (jumpBand ε δ)) ≤
      varianceRate c r skew δ := by
  let μ := (levyMeasure c r skew).restrict (jumpBand ε δ)
  letI := finite_jumpBand hc r skew (δ := δ) hε
  have hf := measurable_bandMark ε δ
  have hi : Integrable (fun x => (bandMark ε δ x) ^ 2) μ :=
    integrable_bounded_real (hf.pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (bandMark_bound hδ.le x) 2)
  have hr : (r : ℝ) < 2 := lt_of_le_of_lt r.property.2 (by norm_num)
  have he := levy_head_power hc r skew hδ hr
  have hnonneg : 0 ≤ varianceRate c r skew δ := by
    have hw := (positiveWeight_pos skew r).le
    unfold varianceRate
    positivity
  have hl : (∫⁻ x, ENNReal.ofReal ((bandMark ε δ x) ^ 2) ∂μ) ≤
      ∫⁻ x in {x : ℝ | |x| ≤ δ}, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂levyMeasure c r skew := by
    calc
      _ = ∫⁻ x in jumpBand ε δ, ENNReal.ofReal (|x| ^ (2 : ℝ)) ∂levyMeasure c r skew := by
        apply setLIntegral_congr_fun (measurableSet_jumpBand ε δ)
        intro x hx
        simp only [bandMark, indicator_of_mem hx, id_eq, Real.rpow_two, sq_abs]
      _ ≤ _ := lintegral_mono' (Measure.restrict_mono (fun x hx => hx.2) le_rfl) le_rfl
  rw [he] at hl
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hi.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hnonneg)

end CriticalFK.P31
