import CriticalFK.P1192Plan
import CriticalFK.P1755
import CriticalFK.P1189
import CriticalFK.P1115

/-! P2120: balanced rings, given one FAIR key. A key is fair if the rings of its chart are balanced up to a conditional
probability which is at most the root of the probability of all unbalanced charts. All keys but a vanishing mass are fair and
typical, and along fair keys the rings of all pieces are balanced. No map surgery is needed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2120
open I01 P564

/-! ### Markov's inequality, key by key -/

section Markov
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]

/-- The keys which give the event B a conditional probability above the root of its probability have together at most the root of
the probability of B. -/
theorem unfair_small {μ : Measure Ω} [IsFiniteMeasure μ] {key : Ω → A} (hk : Measurable key) {B : Set Ω} (hB : MeasurableSet B) :
    μ {z | ¬ μ[|{w | key w = key z}] B ≤ (μ B) ^ (1/2 : ℝ)} ≤ (μ B) ^ (1/2 : ℝ) := by
  set r := (μ B) ^ (1/2 : ℝ) with hr
  have hrr : r * r = μ B := by
    rw [hr, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]; norm_num
  let U : Set A := {k | ¬ μ[|{w | key w = k}] B ≤ r}
  have hm : ∀ k, MeasurableSet {w | key w = k} := fun k => hk (measurableSet_singleton k)
  have h1 : r * μ (key ⁻¹' U) ≤ μ B := by
    have hsum : ∀ T : Set Ω, MeasurableSet T → ∑' k, μ ({w | key w = k} ∩ T) = μ T := fun T hT => by
      rw [← measure_iUnion (fun a b hab => ?_) fun k => (hm k).inter hT]
      · congr 1; ext w; simp
      · exact Set.disjoint_left.2 fun w h1 h2 => hab (h1.1.symm.trans h2.1)
    rw [← hsum (key ⁻¹' U) (hk .of_discrete), ← hsum B hB, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hu : k ∈ U
    swap
    · have : {w | key w = k} ∩ key ⁻¹' U = ∅ := by
        ext w; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hu
      simp [this]
    by_cases h0 : μ {w | key w = k} = 0
    · simp [measure_mono_null inter_subset_left h0]
    have hu' : r < μ[|{w | key w = k}] B := not_le.1 hu
    rw [cond_apply (hm k)] at hu'
    calc r * μ ({w | key w = k} ∩ key ⁻¹' U) ≤ ((μ {w | key w = k})⁻¹ * μ ({w | key w = k} ∩ B)) * μ {w | key w = k} := by
          gcongr; exact inter_subset_left
      _ = μ ({w | key w = k} ∩ B) := by
          rw [mul_comm (μ {w | key w = k})⁻¹, mul_assoc, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _), mul_one]
  change μ (key ⁻¹' U) ≤ r
  by_cases h0 : r = 0
  · have hB0 : μ B = 0 := by rw [← hrr, h0, zero_mul]
    have : U = ∅ := by
      ext k
      simp only [U, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      rw [cond_apply (hm k), measure_mono_null inter_subset_right hB0, mul_zero]
      exact zero_le
    simp [this]
  · have ht : r ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
    rw [← hrr] at h1
    exact (ENNReal.mul_le_mul_iff_right h0 ht).1 h1

end Markov

/-! ### Fair keys -/

section Actual
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ)

/-- The samples with an unbalanced ring in some piece of the chart. -/
def Wrong (j : ℕ) : Set (Ω × MosaicMarks) := {z | ¬ P1300.SidesBalanced c (p.scale j) (p.finite j z.1) z.2}

variable {p c bound}

theorem wrong_measurable (hp : IsMarkedPrimaryExtraction p) (j : ℕ) : MeasurableSet (Wrong p c j) := by
  have h := (P1300.sidesBalanced_measurable c (p.scale j)).compl
  exact ((hp.1.2.1 j).2.1.prodMap measurable_id) h

/-- Unbalanced charts are rare. -/
theorem wrong_small (hp : IsMarkedPrimaryExtraction p) :
    Tendsto (fun j => finiteChartMeasure p c bound j (Wrong p c j)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((P1755.unbalanced_rare c bound).comp hp.1.1)
    (fun _ => zero_le) fun j => ?_
  have hf : Measurable (Prod.map (p.finite j) (id : MosaicMarks → MosaicMarks)) := (hp.1.2.1 j).2.1.prodMap measurable_id
  have hmap : (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) = (pairLaw (p.scale j)).prod mosaicMarkLaw := by
    rw [← (hp.1.2.1 j).2.2, ← Measure.map_prod_map _ _ (hp.1.2.1 j).2.1 measurable_id, Measure.map_id]
  rw [finiteChartMeasure, Measure.restrict_apply (wrong_measurable hp j), Function.comp_apply, ← hmap]
  exact (measure_mono fun z hz => show _ ∧ _ from ⟨hz.2, hz.1⟩).trans (Measure.le_map_apply hf.aemeasurable {z | z ∈ P1402.chartEvent c bound (p.scale j) ∧ ¬ P1300.SidesBalanced c (p.scale j) z.1 z.2})

/-- **All keys but a vanishing mass are fair.** -/
theorem fair_rare (hp : IsMarkedPrimaryExtraction p) (hfin : ∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j)) :
    Tendsto (fun j => finiteChartMeasure p c bound j {z | ¬ FairKey p c bound j (finiteKey p c j z)}) atTop (𝓝 0) := by
  have : MeasurableSingletonClass (BlockAtoms c) := Pi.instMeasurableSingletonClass
  have : MeasurableSingletonClass (RawChartKey c) := Prod.instMeasurableSingletonClass
  have h0 : Tendsto (fun j => (finiteChartMeasure p c bound j (Wrong p c j)) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp (wrong_small (c := c) (bound := bound) hp)
    simpa [Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun j =>
    unfair_small (finiteKey_measurable (hp.1.2.1 j).2.1) (wrong_measurable hp j)

/-- **Along fair keys the rings are balanced**, for all limit scales and all pieces. -/
theorem balanced_of_fair (hp : IsMarkedPrimaryExtraction p) {κ : ℕ → RawChartKey c}
    (hκ : ∀ᶠ j in atTop, FairKey p c bound j (κ j)) :
    Tendsto (fun j => givenKey p c bound j (κ j) (Wrong p c j)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun j => (finiteChartMeasure p c bound j (Wrong p c j)) ^ (1/2 : ℝ)) atTop (𝓝 0) := by
    have := (ENNReal.continuous_rpow_const (y := (1/2 : ℝ))).tendsto 0 |>.comp (wrong_small (c := c) (bound := bound) hp)
    simpa [Function.comp_def] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 (.of_forall fun _ => zero_le) hκ

/-- The property of `P1192.Gap1` follows from balanced sides. -/
theorem sweeps_of_sides {x : PalmSample} {P : ℝ} {m : MosaicMarks} (h : P1300.SidesBalanced c P x m) :
    P1192.SweepsBalanced c x P m := fun q hq _ e he s r hs => h q hq e he s r hs

end Actual

/-- **`P564.Gap6`**: fair keys carry almost all mass. -/
theorem Gap6_of : CriticalFK.P564.Gap6 := fun _ _ _ _ _ h c _ bound => fair_rare h.1 (h.2.2.2.2.2 c bound).2.2.1

/-- **`P1192.Gap1`**: the rings of the sweeps are balanced, given one valid key. -/
theorem Gap1_of : CriticalFK.P1192.Gap1 := fun _ _ _ _ _ h _ _ _ => ⟨univ, .of_forall fun _ => trivial, fun _ _ _ hκ =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (balanced_of_fair h.1 (hκ.1.mono fun _ k => k.2.2)) (fun _ => zero_le)
    fun _ => measure_mono fun _ hz hz' => hz (sweeps_of_sides hz')⟩

end CriticalFK.P2120
#print axioms CriticalFK.P2120.Gap6_of
#print axioms CriticalFK.P2120.Gap1_of
