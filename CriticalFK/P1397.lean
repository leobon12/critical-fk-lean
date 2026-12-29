import CriticalFK.P1397Laws
import CriticalFK.P511Levels

/-! P1397: `P577.Gap1`, bounded entropy of the two primitive main words, without hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1397
open I01 S08 P577

theorem Gap1_of : CriticalFK.P577.Gap1 := by
  intro c buffers s interval _ hs hf e a he
  obtain ⟨C, hC, hden⟩ := density_bound (buffers := buffers) (interval := interval) hs hf
  obtain ⟨m, hm, hsep⟩ := exists_stride hs.1 e he.1
  have hg := log_ratio_pos hs.1
  set q := (c.bMinus - c.aPlus) / Real.log c.shellRatio with hqdef
  have hq : 0 < q := div_pos (sub_pos.2 hs.1.2.2.1) hg
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  refine ⟨5 + ENNReal.ofReal (m * (C + 1) / (q / 2)),
    ENNReal.add_lt_top.2 ⟨by simp, ENNReal.ofReal_lt_top⟩, ?_⟩
  filter_upwards [hden, eventually_room hs e he.1,
    (hN.const_mul_atTop (half_pos hq)).eventually_ge_atTop (1 + q / 2)] with n hden hroom hNn
  have hN0 : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
  have hcard : q / 2 * ((s n).N + 1) ≤ ((S20.logLevels c (s n)).card : ℝ) := by
    have := P511.logLevels_card_lower c (s n)
    rw [← hqdef] at this
    linarith
  have hpos : (0 : ℝ) < (S20.logLevels c (s n)).card := lt_of_lt_of_le (by positivity) hcard
  have hL : (S20.logLevels c (s n)).Nonempty := Finset.card_pos.1 (by exact_mod_cast hpos)
  have hprob := actual_lift_probability hf n
  set ν := S20.liftedLaw c (helperExperiment c buffers s interval) n with hν
  set L := S20.logLevels c (s n) with hLdef
  let r : ℤ → ℝ := levelTime c (s n)
  let P : ℤ → ℝ := levelPerimeter c (s n)
  have hr : ∀ i, 0 ≤ r i := fun i => (mul_pos (P509.T_pos (s n)) (Real.exp_pos _)).le
  let rec' : ℤ → HelperSample × (Fin c.moment → ℤ) → PassageRecord :=
    fun i x => passageRecord e (r i) (P i) (actualView e (r i) a x)
  let B : ℤ → Set (HelperSample × (Fin c.moment → ℤ)) := fun i =>
    {x | S20.Buffered e.regime (r i) (P i)
      (buffersOf e (r i) (P i) (testGrid c (s n)) (actualView e (r i) a x))
      e.hasHelper (decide (e.kind ≠ .none)) false}
  let M : ℤ → Set (HelperSample × (Fin c.moment → ℤ)) := fun i =>
    rec' i ⁻¹' {R | RegularRecord e (r i) (P i) R} ∩ B i
  let Z : ℤ → HelperSample × (Fin c.moment → ℤ) → ℕ := fun i x => stageCode 0 (rec' i x)
  let μ : ℤ → Measure ℕ := fun i => (referenceRecord e (r i) (P i)).map (stageCode 0)
  have hμ : ∀ i, IsProbabilityMeasure (μ i) := fun i => by
    have := referenceRecord_probability e (r i) (P i)
    exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
      inferInstance
  have hsup : ∀ᵐ x ∂ν, ∀ j, x.2 j ∈ mainCandidates c (s n) (interval n) := by
    have hp : helperLaw c.moment (s n).p
        (S20.liftEvent c (helperExperiment c buffers s interval) n) ≠ 0 :=
      ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le (event_pos hf n)).ne'
    have : IsProbabilityMeasure ((helperExperiment c buffers s interval).original n) :=
      P572.helper_prob c.moment (s n).p
    have h : ∀ᵐ x ∂ν, _ := P395.lift_support (d := c.moment)
      (bad := (helperExperiment c buffers s interval).bad n) .of_discrete (fun _ => .of_discrete) hp
    filter_upwards [h] with x hx j
    exact mainBad_candidates _ _ _ _ _ (hx.2 j)
  have hQ : (Q c buffers s interval e a n).map (stageRead 0) = padded (avg L (masked ν M Z)) := by
    rw [Q, pad_map, averageLaw_map]
    refine congrArg (fun f => padded (avg L f)) (funext fun i => ?_)
    have h1 : liftedRecords c buffers s interval e a n i = (ν.restrict (B i)).map (rec' i) := rfl
    rw [h1, Measure.restrict_map (measurable_of_countable _) .of_discrete,
      Measure.restrict_restrict .of_discrete,
      Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    rfl
  have hP : (CriticalFK.P577.P c s e n).map (stageRead 0) =
      padded ((1 / 2 : ℝ≥0∞) • avg L μ) := by
    rw [CriticalFK.P577.P, pad_map, Measure.map_smul _ (measurable_of_countable _).aemeasurable,
      averageLaw_map]
  have hin : ∀ i, innerCut e (r i) ≤ outerCut e (r i) true := fun i => by
    refine Nat.floor_le_floor (mul_le_mul_of_nonneg_right ?_ (hr i))
    exact_mod_cast (he.1.2.1.trans_le (min_le_right _ _)).le
  have hK : 0 ≤ C * ((s n).N + 1) := by positivity
  unfold stageEntropy S20.entropy
  rw [hQ, hP]
  refine (average_le (Φ := reading (s n).p)
    (R := fun i w => countableCode (mainRead e (r i) (w.2 a) w.1)) hK hden hμ L hL
    (fun i hi => ?_) hm fun S hS hres φ => ?_).trans ?_
  · filter_upwards [hsup] with x hx hxM
    exact congrArg countableCode (read_eq e he (r i) (P i) (testGrid c (s n))
      (F14.segmentBudget (s n).p) a x hxM.2 (hroom i hi _ _ (hx a)).2)
  · exact (class_product hm e a r P hr _ (candidates_nonempty hf n) S hres hin
      (fun i hi t ht => hroom i (hS hi) _ t ht) (fun i j hij => hsep (s n) i j hij) φ).le
  · refine add_le_add le_rfl ?_
    have e1 : (m : ℝ≥0∞) * (ENNReal.ofReal (C * ((s n).N + 1)) + 1) =
        ENNReal.ofReal (m * (C * ((s n).N + 1) + 1)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
        ENNReal.ofReal_add hK zero_le_one, ENNReal.ofReal_one]
    have e2 : (L.card : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((L.card : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_natCast]
    rw [e1, e2, ← ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ hpos (half_pos hq)]
    have h1 : C * ((s n).N + 1) + 1 ≤ (C + 1) * ((s n).N + 1) := by nlinarith
    calc _ ≤ m * ((C + 1) * ((s n).N + 1)) * (q / 2) := by gcongr
      _ = m * (C + 1) * (q / 2 * ((s n).N + 1)) := by ring
      _ ≤ _ := by gcongr

end CriticalFK.P1397
