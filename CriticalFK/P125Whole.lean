import CriticalFK.P125Strip
import CriticalFK.S06StatementsProxy
import CriticalFK.S06StatementsProxyLocal
import LQGMetric.Papers.DFGPS.T1_5Asm
import LQGMetric.Papers.DFGPS.P3_10Moment
import LQGMetric.Papers.GM.S1.Eq115
import LQGMetric.Papers.LM.L3_4M6

/-! P125. `U4_6_costs`: the two-sided tails of the set distances (Proposition 3.1 of
Dubédat, Falconet, Gwynne, Pfeffer, Sun, proved in the library) give all moments. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P125

/-- A power of a finite sum. -/
lemma sum_rpow_le {ι : Type*} (s : Finset ι) (x : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, x i) ^ p ≤ (s.card : ℝ≥0∞) ^ p * ∑ i ∈ s, x i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [ENNReal.zero_rpow_of_pos hp]
  obtain ⟨j, hj, hm⟩ := s.exists_max_image x hs
  calc (∑ i ∈ s, x i) ^ p ≤ ((s.card : ℝ≥0∞) * x j) ^ p := by
        refine ENNReal.rpow_le_rpow ?_ hp.le
        rw [← nsmul_eq_mul]
        exact Finset.sum_le_card_nsmul s x _ hm
    _ = (s.card : ℝ≥0∞) ^ p * x j ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp.le
    _ ≤ _ := mul_le_mul' le_rfl (Finset.single_le_sum (f := fun i => x i ^ p) (fun _ _ => zero_le) hj)

lemma ext_measurable {Ω : Type*} [MeasurableSpace Ω] {d : Ω → ContMetric} (hd : Measurable d) (x y : ℂ) :
    Measurable fun ω => ext (d ω) x y :=
  (((continuous_eval_const (F := C(ℂ × ℂ, ℝ)) (x, y)).measurable.comp measurable_subtype_coe).comp hd).ennreal_ofReal

lemma ext_continuous (d : ContMetric) : Continuous fun q : ℂ × ℂ => ext d q.1 q.2 :=
  ENNReal.continuous_ofReal.comp d.1.continuous

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

lemma aem_setCost_ext {d : Ω → ContMetric} (hd : Measurable d) {U A B : Set ℂ} (hU : IsOpen U)
    (hA : MeasurableSet A) (hB : MeasurableSet B) : AEMeasurable (fun ω => S06.setCost (ext (d ω)) U A B) P :=
  aem_setCost (U := ⊤) (fun x _ y _ => (ext_measurable hd x y).aemeasurable)
    (Eventually.of_forall fun _ => (ext_continuous _).continuousOn) hU (fun _ _ => mem_univ _) hA hB

lemma aem_winding_ext {d : Ω → ContMetric} (hd : Measurable d) (z : ℂ) (r : ℝ) :
    AEMeasurable (fun ω => S06.windingCost (ext (d ω)) z r) P :=
  aem_winding (U := ⊤) (fun x _ y _ => (ext_measurable hd x y).aemeasurable)
    (Eventually.of_forall fun _ => (ext_continuous _).continuousOn) fun _ _ => mem_univ _
end

/-- The scale of the metric of `h` at the disk with centre `z` and radius `r`. -/
def nrm (h : DistC) (r : ℝ) (z : ℂ) : ℝ := r ^ (S06.xi0 * S06.Q0) * Real.exp (S06.xi0 * circleAvg h r z)

lemma nrm_pos (h : DistC) {r : ℝ} (hr : 0 < r) (z : ℂ) : 0 < nrm h r z :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)

lemma nrm_measurable (r : ℝ) (z : ℂ) : Measurable fun h : DistC => nrm h r z :=
  ((measurable_circleAvg_left r z).const_mul _).exp.const_mul _

/-- **All moments of the normalized set costs**, uniformly in centre, radius and probability space. -/
theorem set_moments (hD : S06.D4_6_proxy_repaired) {U A B : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    (hA : IsCompact A) (hB : IsCompact B) (hAc : IsConnected A) (hBc : IsConnected B) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hAB : Disjoint A B) (hA' : ¬ A.Subsingleton) (hB' : ¬ B.Subsingleton) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistC), IsNormalizedWPGFF h P → ∀ z : ℂ, ∀ r > 0,
      (∫⁻ ω, (S06.setCost (ext (S06.proxy (h ω))) (aff r z '' U) (aff r z '' A) (aff r z '' B) /
        ENNReal.ofReal (nrm (h ω) r z)) ^ p ∂P ≤ ENNReal.ofReal C) ∧
      ∫⁻ ω, (S06.setCost (ext (S06.proxy (h ω))) (aff r z '' U) (aff r z '' A) (aff r z '' B) /
        ENNReal.ofReal (nrm (h ω) r z)) ^ (-p) ∂P ≤ ENNReal.ofReal C := by
  obtain ⟨⟨hs, -⟩, hγ, hξ, hQ, -⟩ := hD
  have hw := GM.gm_eq1_15 hγ.1 hs
  obtain ⟨μ, hμP, hμ⟩ := DFGPS.exists_canonical_normGFF
  obtain ⟨C, A₀, hC⟩ := DFGPS.prop3_1_centre (DFGPS.prop3_1 LM.lmLem3_1a) hγ.1 hγ.2 hw hU hUc hA hB hAc hBc hAU hBU
    hAB hA' hB' hμ (p + 1) (by linarith)
  set t₀ := max 1 (A₀ + 1)
  refine ⟨max 1 (DFGPS.momBd p (p + 1) (max C 0) t₀), lt_max_of_lt_left one_pos, fun P _ h hh z r hr => ?_⟩
  have hbad : ∀ t, t₀ ≤ t → P {ω | ¬ (ENNReal.ofReal (t⁻¹ * nrm (h ω) r z) ≤
      S06.setCost (ext (S06.proxy (h ω))) (aff r z '' U) (aff r z '' A) (aff r z '' B) ∧
      S06.setCost (ext (S06.proxy (h ω))) (aff r z '' U) (aff r z '' A) (aff r z '' B) ≤
        ENNReal.ofReal (t * nrm (h ω) r z))} ≤ ENNReal.ofReal (max C 0 * t ^ (-(p + 1))) := fun t ht => by
    have hA : A₀ < t := by have := le_max_right 1 (A₀ + 1); linarith
    have ht0 : 0 < t := by have := le_max_left 1 (A₀ + 1); linarith
    refine le_trans ?_ ((hC t hA r hr z).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))))
    refine le_trans (measure_mono fun ω hω => ?_) (DFGPS.prob_le_canonical hμ P h hh _)
    intro hn
    apply hω
    simp only [mem_ofPred_eq, Blueprint.scaleFac, hξ, hQ, setCost_ext] at hn ⊢
    exact hn
  have h0 : ∀ ω, ENNReal.ofReal (nrm (h ω) r z) ≠ 0 := fun ω => (ENNReal.ofReal_pos.2 (nrm_pos _ hr z)).ne'
  constructor
  · refine (DFGPS.lintegral_rpow_le_of_tail P _ hp (a := p + 1) (by linarith) (le_max_right C 0) (le_max_left _ _)
      fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have ht0 : 0 < t := by have := le_max_left 1 (A₀ + 1); linarith
    refine le_trans (measure_mono fun ω hω => ?_) (hbad t ht)
    rintro ⟨-, h2⟩
    simp only [mem_ofPred_eq] at hω
    refine absurd hω (not_lt.2 ?_)
    rw [ENNReal.div_le_iff (h0 ω) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul ht0.le]
    exact h2
  · refine (DFGPS.lintegral_rpow_neg_le_of_tail P _ (p := -p) (by linarith) (a := p + 1) (by linarith)
      (le_max_right C 0) (le_max_left _ _) fun t ht => ?_).trans (ENNReal.ofReal_le_ofReal (by
        rw [neg_neg]; exact le_max_right _ _))
    have ht0 : 0 < t := by have := le_max_left 1 (A₀ + 1); linarith
    refine le_trans (measure_mono fun ω hω => ?_) (hbad t ht)
    rintro ⟨h1, -⟩
    simp only [mem_ofPred_eq] at hω
    refine absurd hω (not_lt.2 ?_)
    rw [ENNReal.le_div_iff_mul_le (Or.inl (h0 ω)) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul (inv_nonneg.2 ht0.le)]
    exact h1

end CriticalFK.P125
