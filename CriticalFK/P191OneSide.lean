import CriticalFK.P191CutLaw
import CriticalFK.S09StatementsReservoir
import CriticalFK.P71Disks

/-! Transfer to the exact volume with the opposite disk as reservoir (page 84): on a compact window of
the opposite perimeter, `n` times the exact-volume law of the ring word and ONE filling is at most a
constant times its unconditioned law. So every estimate in probability for a fresh disk survives. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P191
open S03

/-- `n` times the probability of any exact volume is bounded on a compact window of perimeters. -/
theorem local_bound (h : CriticalFK.S09.ReservoirLocalLimit)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ n : ℕ in atTop, ∀ p out : ℕ,
      α ≤ p / B n → p / B n ≤ β →
      (n : ℝ) * volumeMass p (2 * (n : ℤ) - out) ≤ 4 * Real.exp (-2) / α ^ 2 + 1 := by
  obtain ⟨h1, h2, -⟩ := h α β hα hαβ
  filter_upwards [h1 1 one_pos] with n hn p out hp hp'
  by_cases ho : out % 2 = p % 2
  · have h3 := (abs_lt.1 (hn p out hp hp' ho)).2
    have h4 := (h2 (p / B n) (1 - (out : ℝ) / (2 * n)) hp hp').2
    linarith
  · rw [P71.volume_parity_of p _ (Or.inr (by omega)), mul_zero]
    positivity

theorem volume_point (l : ℕ) (j : ℤ) :
    criticalDisk l {E : Disk l | (diskVolume E : ℤ) = j} = ENNReal.ofReal (volumeMass l j) := by
  have : volumeLaw l {j} = criticalDisk l {E : Disk l | (diskVolume E : ℤ) = j} := by
    rw [volumeLaw, Measure.map_apply .of_discrete (measurableSet_singleton _)]
    rfl
  rw [volumeMass, this, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **The blue filling at exact volume.** -/
theorem blue_side_bound (h : CriticalFK.S09.ReservoirLocalLimit)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ,
      α ≤ l / B n → l / B n ≤ β → ∀ S : Set (RingWord k l × Disk k),
      (n : ℝ≥0∞) * ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ (q.1, q.2.1) ∈ S} ≤
        ENNReal.ofReal (4 * Real.exp (-2) / α ^ 2 + 1) * ((ringWordLaw k l).prod (criticalDisk k)) S := by
  filter_upwards [local_bound h hα hαβ] with n hn k l hl hl' S
  have hc : 0 ≤ 4 * Real.exp (-2) / α ^ 2 + 1 := by positivity
  have : SFinite (ringWordLaw k l) := by unfold ringWordLaw; infer_instance
  have e : ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ (q.1, q.2.1) ∈ S} =
      ∫⁻ p, S.indicator (fun p => criticalDisk l {E : Disk l | (diskVolume E : ℤ) =
        2 * (n : ℤ) - ((k + l + diskVolume p.2 : ℕ) : ℤ)}) p ∂(ringWordLaw k l).prod (criticalDisk k) := by
    rw [ringFillings, independentDisks, ← Measure.prodAssoc_prod,
      Measure.map_apply MeasurableEquiv.prodAssoc.measurable .of_discrete,
      Measure.prod_apply .of_discrete]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      congr 1
      ext E
      change ((diskVolume p.2 : ℤ) + diskVolume E = 2 * (n : ℤ) - k - l ∧ p ∈ S) ↔ _
      simp only [hp, and_true, mem_ofPred_eq]
      push_cast
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem hp]
      convert measure_empty (μ := criticalDisk l)
      ext E
      change ((p.2, E) ∈ volumeConstraint n k l ∧ p ∈ S) ↔ _
      simp [hp]
  rw [e, ← lintegral_const_mul _ .of_discrete, ← lintegral_indicator_const .of_discrete]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ S
  · simp only [indicator_of_mem hp]
    rw [volume_point, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hn l _ hl hl')
  · simp only [indicator_of_notMem hp, mul_zero, le_refl]

/-- What is seen of a cut without its red filling. -/
def blueView (c : CutCode) : Σ p : ℕ × ℕ, RingWord p.1 p.2 × Disk p.1 := ⟨c.1, c.2.1, c.2.2.1⟩

theorem prefactor_eq (n k l : ℕ) : ringPrefactor n k l = n * S09.basePairWeight n k l := by
  unfold ringPrefactor S09.basePairWeight; ring

/-- **The marked law of size `m+1` seen from the blue filling** is at most a constant times the
unconditioned mixture (the printed base weights, a uniform word and one fresh critical disk), as long
as the red perimeter stays in a compact window. -/
theorem marked_blue_bound (h1 : CriticalFK.S03.U3_ring) (h : CriticalFK.S09.ReservoirLocalLimit)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ m : ℕ in atTop,
      ∀ S : Set (Σ p : ℕ × ℕ, RingWord p.1 p.2 × Disk p.1),
      ∫⁻ x, cutLaw x.1.2.1 x.2.1 {c | (α ≤ c.1.2 / B (m + 1) ∧ c.1.2 / B (m + 1) ≤ β) ∧ blueView c ∈ S}
          ∂S09.finiteMarkedLaw m ≤
        ENNReal.ofReal (4 * Real.exp (-2) / α ^ 2 + 1) * ∑' p : ℕ × ℕ,
          if α ≤ p.2 / B (m + 1) ∧ p.2 / B (m + 1) ≤ β then
            ENNReal.ofReal (S09.basePairWeight (m + 1) p.1 p.2) *
              ((ringWordLaw p.1 p.2).prod (criticalDisk p.1)) {q | ⟨p, q⟩ ∈ S} else 0 := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (blue_side_bound h hα hαβ)] with m hm S
  set T : Set CutCode := {c | (α ≤ c.1.2 / B (m + 1) ∧ c.1.2 / B (m + 1) ≤ β) ∧ blueView c ∈ S} with hT
  have e := marked_cut_law h1 m (fun c _ => T.indicator 1 c)
  have hs : S08.fairSide univ = 1 := measure_univ
  simp only [lintegral_indicator_one (MeasurableSet.of_discrete (s := T)), lintegral_const, hs, mul_one] at e
  rw [e, fillingIntensity, Measure.sum_apply _ .of_discrete, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  by_cases hp : 0 < p.1 + p.2
  swap
  · rw [ite_eq_right hp]; simp
  rw [ite_eq_left hp, Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete,
    Measure.restrict_apply .of_discrete, smul_eq_mul]
  by_cases hw : α ≤ p.2 / B (m + 1) ∧ p.2 / B (m + 1) ≤ β
  · rw [ite_eq_left hw]
    have e2 : Sigma.mk p ⁻¹' T ∩ {q | q.2 ∈ volumeConstraint (m + 1) p.1 p.2} =
        {q | q.2 ∈ volumeConstraint (m + 1) p.1 p.2 ∧ (q.1, q.2.1) ∈ {q | (⟨p, q⟩ : Σ p : ℕ × ℕ,
          RingWord p.1 p.2 × Disk p.1) ∈ S}} := by
      ext q
      change ((_ ∧ _) ∧ _) ↔ (_ ∧ _)
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hw, h.2⟩, h.1⟩⟩
    rw [e2, prefactor_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      mul_comm ((m + 1 : ℕ) : ℝ≥0∞), mul_assoc, mul_left_comm (ENNReal.ofReal (4 * _ / _ + 1))]
    exact mul_le_mul_right (hm p.1 p.2 hw.1 hw.2 _) _
  · rw [ite_eq_right hw]
    have e2 : Sigma.mk p ⁻¹' T = ∅ := by
      ext q
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun h => hw h.1
    rw [e2, empty_inter, measure_empty, mul_zero]
    exact zero_le

#print axioms marked_blue_bound
end CriticalFK.P191
