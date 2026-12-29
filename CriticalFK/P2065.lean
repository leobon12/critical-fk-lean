import CriticalFK.P2065Fixed
import CriticalFK.P2065Marks
import CriticalFK.P2011Plan

/-! P2065: `P2011.Gap4`. Events of the ordinary pair are seen by the root caller of the mixed pair. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2065
open I01 S03 P579 P2011

/-- An integral against the source of the samples. -/
theorem source_integral {f : PalmSample → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂palmSource = ∑' k, ∫⁻ y, ∫⁻ u, ∑ t : ST1.Flag (ST4.size k), f ⟨k, ((y, u), t)⟩ ∂seedsLaw ∂ST1.sampleMeasure (ST4.size k) := by
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  rw [palmSource, lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  have : IsProbabilityMeasure (ST1.sampleMeasure (ST4.size k)) := P266.sampleMeasure_probability _
  have : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => f ⟨k, z⟩ := hf.comp (P191.measurable_sigma_in k)
  rw [lintegral_map hf (P191.measurable_sigma_in k), lintegral_prod _ hk.aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  have h2 : Measurable fun x : FiniteSample k => ∑ t : ST1.Flag (ST4.size k), f ⟨k, (x, t)⟩ :=
    Finset.measurable_fun_sum _ fun t _ => hk.comp (measurable_id.prodMk measurable_const)
  rw [finiteLaw, lintegral_prod _ h2.aemeasurable]

section
variable (red : Bool) (e : PassageCase) (δ : TargetedDesign) (r : ℝ) (κ : ℝ) (B : Set (PalmSample × TargetedSample)) (K : ℕ)

/-- The conditional probability of the hull, on the good starts. -/
def cond (x : PalmSample) : ℝ≥0∞ := if Good red K x then H19.inner e δ r (zDisk red x) (Prod.mk x ⁻¹' Hull κ B) else 0

theorem cond_measurable {κ : ℝ} (hκ : 0 < κ) : Measurable (cond red e δ r κ B K) := by
  refine Measurable.ite (good_measurable red K) ?_ measurable_const
  have h := (Measure.measurable_coe (hull_measurable B hκ)).comp (H19.kernel_measurable red e δ r)
  have e1 : (fun x => H19.inner e δ r (zDisk red x) (Prod.mk x ⁻¹' Hull κ B)) = fun x => H19.kernel red e δ r x (Hull κ B) :=
    funext fun x => (H19.kernel_apply red e δ r x (hull_measurable B hκ)).symm
  rw [e1]; exact h

/-- **The weighted count.** -/
theorem source_le {κ : ℝ} (hκ : 0 < κ) (Q : ℝ) :
    ∫⁻ x, palmWeight Q x * cond red e δ r κ B K x ∂palmSource ≤ K * ∫⁻ x, palmWeight Q x * (Sees κ B red).indicator 1 x ∂palmSource := by
  have hS := sees_measurable B hκ red
  have h1 : Measurable fun x => palmWeight Q x * cond red e δ r κ B K x := (P659.palmWeight_measurable Q).mul (cond_measurable red e δ r B K hκ)
  have h2 : Measurable fun x => palmWeight Q x * (Sees κ B red).indicator 1 x := (P659.palmWeight_measurable Q).mul (measurable_one.indicator hS)
  rw [source_integral h1, source_integral h2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  refine lintegral_mono fun y => ?_
  obtain ⟨M, m⟩ := y
  have : IsProbabilityMeasure seedsLaw := P659.seeds_probability
  let u₀ : Seeds := fun _ => 0
  have h3 : ∀ u, ∑ t : ST1.Flag (ST4.size k), palmWeight Q (palm k M m u t) * cond red e δ r κ B K (palm k M m u t) =
      ∑ t : ST1.Flag (ST4.size k), palmWeight Q (palm k M m u₀ t) *
        (if Good red K (palm k M m u₀ t) then H19.inner e δ r (zDisk red (palm k M m u₀ t)) {y | m ∈ Close κ B k M t y} else 0) := fun u => rfl
  have h4 := fixed red e δ r K Q m (fun t => {y | m ∈ Close κ B k M t y}) u₀
  calc _ = ∫⁻ _u, ∑ t : ST1.Flag (ST4.size k), palmWeight Q (palm k M m u₀ t) *
        (if Good red K (palm k M m u₀ t) then H19.inner e δ r (zDisk red (palm k M m u₀ t)) {y | m ∈ Close κ B k M t y} else 0) ∂seedsLaw :=
        lintegral_congr h3
    _ ≤ _ := by
        rw [lintegral_const, measure_univ, mul_one]
        refine h4.trans (le_of_eq ?_)
        congr 1
        have h5 : ∀ t : ST1.Flag (ST4.size k), MeasurableSet {u | palm k M m u t ∈ Sees κ B red} := fun t =>
          ((P191.measurable_sigma_in k).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)) hS
        change _ = ∫⁻ u, ∑ t : ST1.Flag (ST4.size k), palmWeight Q (palm k M m u₀ t) * {u | palm k M m u t ∈ Sees κ B red}.indicator 1 u ∂seedsLaw
        rw [lintegral_finsetSum _ fun t _ => (measurable_one.indicator (h5 t)).const_mul _]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (h5 t)), lintegral_indicator_one (h5 t)]
        rfl

/-- The part of the good starts. -/
theorem good_part {κ : ℝ} (hκ : 0 < κ) {Q c : ℝ} (hQ : 1 ≤ Q) (hc : 0 < c) (h : ENNReal.ofReal c ≤ ∫⁻ x, ordinaryWeight Q x ∂palmSource) :
    ∫⁻ x, cond red e δ r κ B K x ∂ordinaryLaw Q ≤ (ENNReal.ofReal c)⁻¹ * (K * (4 * pairLaw Q (Sees κ B red))) := by
  have hS := sees_measurable B hκ red
  have hZ := P1161.mass_upper hQ
  set Zp := ∫⁻ x, palmWeight Q x ∂palmSource
  have h0 : Zp ≠ 0 := ((ENNReal.ofReal_pos.2 hc).trans_le (h.trans (lintegral_mono fun x => P514.ordinaryWeight_le Q x))).ne'
  have ht : Zp ≠ ∞ := (hZ.trans_lt (by simp)).ne
  rw [P1490.ordinary_integral Q (cond_measurable red e δ r B K hκ)]
  refine mul_le_mul' (ENNReal.inv_le_inv.2 h) ((lintegral_mono fun x => mul_le_mul_left (P514.ordinaryWeight_le Q x) _).trans
    ((source_le red e δ r B K hκ Q).trans (mul_le_mul_right ?_ _)))
  have h1 : pairLaw Q (Sees κ B red) = Zp⁻¹ * ∫⁻ x, palmWeight Q x * (Sees κ B red).indicator 1 x ∂palmSource := by
    rw [pairLaw, S15.weightedPrototype, Measure.smul_apply, smul_eq_mul, withDensity_apply _ hS, ← lintegral_indicator hS]
    congr 1
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ Sees κ B red <;> simp [hx]
  rw [h1]
  calc ∫⁻ x, palmWeight Q x * (Sees κ B red).indicator 1 x ∂palmSource
      = Zp * (Zp⁻¹ * ∫⁻ x, palmWeight Q x * (Sees κ B red).indicator 1 x ∂palmSource) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]
    _ ≤ _ := by gcongr

/-- The mass of `B`. -/
theorem paired_le {κ : ℝ} (hκ : 0 < κ) (P : ℝ) :
    pairedLaw red e δ r P B ≤ ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) {x | ¬ Good red K x} +
      ∫⁻ x, cond red e δ r κ B K x ∂ordinaryLaw ((2:ℝ)^(S18.dyadicIndex P)) := by
  refine (measure_mono (hull_sub B hκ)).trans ?_
  rw [H19.paired_apply red e δ r P (hull_measurable B hκ)]
  have hG : MeasurableSet {x | ¬ Good red K x} := (good_measurable red K).compl
  rw [← lintegral_indicator_one hG, ← lintegral_add_left (measurable_one.indicator hG)]
  refine lintegral_mono fun x => ?_
  have := H19.inner_law e δ r (zDisk red x)
  by_cases hx : Good red K x
  · refine le_trans (le_of_eq ?_) (self_le_add_left _ _)
    rw [cond, ite_eq_left hx]
  · refine le_trans ?_ (self_le_add_right _ _)
    rw [indicator_of_mem (show x ∈ {x | ¬ Good red K x} from hx)]; exact prob_le_one

end

/-- **The gap.** -/
theorem Gap4_of : CriticalFK.P2011.Gap4 := by
  intro red d e δ _ _ η hη
  obtain ⟨K, hK⟩ := good_starts red (half_pos hη)
  obtain ⟨c, hc, hf⟩ := P1490.weight_floor
  let C : ℝ≥0 := (c.toNNReal)⁻¹ * ((K + 1 : ℕ) * 4)
  have hc' : 0 < c.toNNReal := Real.toNNReal_pos.2 hc
  have hC : 0 < C := by positivity
  refine ⟨η / 2 / C, by positivity, ?_⟩
  filter_upwards [P1490.tendsto_dyadic.eventually hK, P1490.tendsto_dyadic.eventually hf] with r h1 h2 κ hκ B hB
  refine ⟨Sees κ B red, sees_sub κ B red, sees_measurable B hκ red, ?_⟩
  set Q := (2:ℝ)^(S18.dyadicIndex (unitPerimeter r))
  have h3 := hB.trans ((paired_le red e δ r B K hκ (unitPerimeter r)).trans (add_le_add h1
    (good_part red e δ r B K hκ (one_le_pow₀ one_le_two) hc h2)))
  have h4 : ((η / 2 : ℝ≥0) : ℝ≥0∞) ≤ C * pairLaw Q (Sees κ B red) := by
    have h5 : (ENNReal.ofReal c)⁻¹ * (K * (4 * pairLaw Q (Sees κ B red))) ≤ C * pairLaw Q (Sees κ B red) := by
      have e1 : (C : ℝ≥0∞) = (ENNReal.ofReal c)⁻¹ * ((K + 1 : ℕ) * 4) := by
        simp only [C, ENNReal.coe_mul, ENNReal.coe_inv hc'.ne']; rfl
      rw [e1, mul_assoc, mul_assoc]
      gcongr
      exact Nat.le_succ K
    have h6 := h3.trans (add_le_add_right h5 _)
    have h7 : (η : ℝ≥0∞) = ((η / 2 : ℝ≥0) : ℝ≥0∞) + ((η / 2 : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_add, add_halves]
    rw [h7] at h6
    exact (ENNReal.add_le_add_iff_left ENNReal.coe_ne_top).1 h6
  rw [ENNReal.coe_div hC.ne']
  exact ENNReal.div_le_of_le_mul (by rwa [mul_comm] at h4)

end CriticalFK.P2065
