import CriticalFK.P191OneSide
import CriticalFK.S03StatementsRings

/-! Every event which is unlikely for fresh critical disks is unlikely for the blue filling of the
central loop of the actual maps of exact size (page 84, "the opposite disk as the reservoir"). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P191
open S03

/-- The marked law of an event of the cut is its filling intensity. -/
theorem marked_cut_set (h1 : CriticalFK.S03.U3_ring) (m : ℕ) (T : Set CutCode) :
    ∫⁻ x, cutLaw x.1.2.1 x.2.1 T ∂S09.finiteMarkedLaw m = fillingIntensity (m + 1) T := by
  have e := marked_cut_law h1 m (fun c _ => T.indicator 1 c)
  have hs : S08.fairSide univ = 1 := measure_univ
  simpa only [lintegral_indicator_one (MeasurableSet.of_discrete (s := T)), lintegral_const, hs,
    mul_one] using e

/-- The total base weight of a window stays bounded. -/
theorem base_bounded (h : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n : ℕ in atTop, ∑' p : ℕ × ℕ, (if scaleWindow a b n p.1 then
      ENNReal.ofReal (S09.basePairWeight n p.1 p.2) else 0) ≤ C := by
  obtain ⟨h1, h2, h3⟩ := h Unit (fun _ _ _ => Measure.dirac ()) (fun _ => Measure.dirac ())
    (fun _ _ _ => inferInstance) (fun _ _ => inferInstance) measurable_const
    (fun _ _ _ _ _ _ => S09.finiteWeakly_constant _) a b ha hab
  have h4 := h3 (fun _ => 1) continuous_const (by simp)
  simp only [integral_const, smul_eq_mul, mul_one] at h4
  refine ⟨ENNReal.ofReal ((S09.perimeterMixture a b fun _ => Measure.dirac ()).real univ + 1),
    ENNReal.ofReal_ne_top, ?_⟩
  filter_upwards [h4.eventually_lt_const (lt_add_one _)] with n hn
  have := h1 n
  have e : ∑' p : ℕ × ℕ, (if scaleWindow a b n p.1 then
      ENNReal.ofReal (S09.basePairWeight n p.1 p.2) else 0) =
      S09.baseMixture a b (fun _ _ _ => Measure.dirac ()) n univ := by
    rw [ENNReal.tsum_prod', S09.baseMixture, Measure.sum_apply _ .univ]
    refine tsum_congr fun k => ?_
    rw [Measure.sum_apply _ .univ]
    refine tsum_congr fun l => ?_
    dsimp only
    split_ifs <;> simp
  rw [e, ← ENNReal.ofReal_toReal (measure_ne_top _ univ)]
  exact ENNReal.ofReal_le_ofReal hn.le

/-- Loops of unbalanced perimeters in the window have small intensity. -/
theorem unbalanced_le (h1 : CriticalFK.S03.U3_ring) (a b : ℝ) (n : ℕ) :
    fillingIntensity n {c | scaleWindow a b n c.1.1 ∧ ¬ centralWindow c.1.1 c.1.2} ≤ ringTail a b n := by
  rw [fillingIntensity, Measure.sum_apply _ .of_discrete, ringTail, ← ENNReal.tsum_prod
    (f := fun k l => if scaleWindow a b n k ∧ ¬centralWindow k l then
      ENNReal.ofReal (expectedRingCount n k l) else 0)]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : 0 < p.1 + p.2
  swap
  · rw [ite_eq_right hp]; simp
  rw [ite_eq_left hp, Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete, smul_eq_mul]
  by_cases hw : scaleWindow a b n p.1 ∧ ¬ centralWindow p.1 p.2
  · obtain ⟨p1, p2, -⟩ := h1.2.2.2 p.1 p.2
    rw [ite_eq_left hw, expectedRingCount, ENNReal.ofReal_mul (prefactor_nonneg _ _ _)]
    refine mul_le_mul_right ?_ _
    have : IsFiniteMeasure (constrainedPair n p.1 p.2) := by unfold constrainedPair; infer_instance
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
    refine (measure_mono (subset_univ _)).trans_eq ?_
    rw [Measure.restrict_apply_univ, constrainedPair, Measure.restrict_apply_univ, ringFillings]
    have e : {q : RingWord p.1 p.2 × (Disk p.1 × Disk p.2) | q.2 ∈ volumeConstraint n p.1 p.2} =
        univ ×ˢ volumeConstraint n p.1 p.2 := by ext q; simp
    rw [e, Measure.prod_prod, measure_univ, one_mul]
  · have e : Sigma.mk p ⁻¹' {c : CutCode | scaleWindow a b n c.1.1 ∧ ¬ centralWindow c.1.1 c.1.2} = ∅ := by
      ext q
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact hw
    rw [e, measure_empty, mul_zero]
    exact zero_le

/-- **Transfer to the actual maps of exact size.** If events `bad n k` have uniformly small probability
for the fresh critical disk of perimeter `k` in the window, the marked mass of the loops in the
window whose blue filling is bad tends to zero. -/
theorem fresh_transfer (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.U3_ringConcentration)
    (h3 : CriticalFK.S09.ReservoirLocalLimit) (h4 : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (bad : ∀ (_ : ℕ) (k : ℕ), Set (Disk k)) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (hbad : ∀ᶠ n in atTop, ∀ k, scaleWindow a b n k → criticalDisk k (bad n k) ≤ δ n) :
    Tendsto (fun m => ∫⁻ x, cutLaw x.1.2.1 x.2.1
      {c | scaleWindow a b (m + 1) c.1.1 ∧ c.2.2.1 ∈ bad (m + 1) c.1.1} ∂S09.finiteMarkedLaw m)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := base_bounded h4 ha hab
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp (-2) / (a / 2) ^ 2 + 1) with hK
  have hlim : Tendsto (fun m : ℕ => ringTail a b (m + 1) + K * (C * δ (m + 1))) atTop (𝓝 0) := by
    have s := tendsto_add_atTop_nat 1
    have t1 := (h2.2.2.2.1 a b ha hab).comp s
    have t2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hδ.comp s) (Or.inr hC))
      (Or.inr (ENNReal.ofReal_ne_top : K ≠ ⊤))
    simpa using t1.add t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  obtain ⟨N, hN⟩ := h2.2.2.2.2 a b (1 / 2) ha hab (by norm_num)
  have s := tendsto_add_atTop_nat 1
  filter_upwards [marked_blue_bound h1 h3 (α := a / 2) (β := 2 * b) (by positivity) (by linarith),
    s.eventually hb, s.eventually hbad, eventually_ge_atTop N] with m hm hbm hbd hNm
  rw [marked_cut_set h1]
  let S : Set (Σ p : ℕ × ℕ, RingWord p.1 p.2 × Disk p.1) :=
    {q | scaleWindow a b (m + 1) q.1.1 ∧ q.2.2 ∈ bad (m + 1) q.1.1}
  have hsub : {c : CutCode | scaleWindow a b (m + 1) c.1.1 ∧ c.2.2.1 ∈ bad (m + 1) c.1.1} ⊆
      {c | scaleWindow a b (m + 1) c.1.1 ∧ ¬ centralWindow c.1.1 c.1.2} ∪
      {c | (a / 2 ≤ c.1.2 / B (m + 1) ∧ c.1.2 / B (m + 1) ≤ 2 * b) ∧ blueView c ∈ S} := by
    rintro c ⟨hw, hc⟩
    by_cases hz : centralWindow c.1.1 c.1.2
    · refine Or.inr ⟨?_, hw, hc⟩
      have h5 := abs_le.1 (hN (m + 1) c.1.1 c.1.2 (by omega) hw hz)
      obtain ⟨w1, w2⟩ := hw
      have hr : 0 < (c.1.1 : ℝ) / B (m + 1) := ha.trans_le w1
      have hk : (0 : ℝ) < c.1.1 := by
        rcases (Nat.cast_nonneg (α := ℝ) c.1.1).eq_or_lt with h | h
        · rw [← h, zero_div] at hr; exact absurd hr (lt_irrefl _)
        · exact h
      have e : (c.1.2 : ℝ) / B (m + 1) = (c.1.2 / c.1.1) * (c.1.1 / B (m + 1)) := by
        rw [div_mul_div_cancel₀ hk.ne']
      rw [e]
      constructor <;> nlinarith [h5.1, h5.2]
    · exact Or.inl ⟨hw, hz⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (unbalanced_le h1 a b _) ?_))
  rw [← marked_cut_set h1]
  refine (hm S).trans (mul_le_mul_right ?_ _)
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ((ENNReal.tsum_mul_right (a := δ (m + 1))).trans_le
    (mul_le_mul_left hbm _))
  split_ifs with g1 g2 g2
  · refine mul_le_mul_right ?_ _
    obtain ⟨p1, -, -⟩ := h1.2.2.2 p.1 p.2
    have e : {q : RingWord p.1 p.2 × Disk p.1 | (⟨p, q⟩ : Σ p : ℕ × ℕ, RingWord p.1 p.2 × Disk p.1) ∈ S} ⊆
        univ ×ˢ bad (m + 1) p.1 := fun q hq => ⟨trivial, hq.2⟩
    refine (measure_mono e).trans ?_
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact hbd _ g2
  · have e : {q : RingWord p.1 p.2 × Disk p.1 | (⟨p, q⟩ : Σ p : ℕ × ℕ, RingWord p.1 p.2 × Disk p.1) ∈ S} = ∅ := by
      ext q
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => g2 h.1
    rw [e, measure_empty, mul_zero]
    exact zero_le
  · exact zero_le
  · simp

#print axioms fresh_transfer
end CriticalFK.P191
