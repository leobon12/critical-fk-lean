import CriticalFK.P191Transfer

/-! The transfer to exact size for the red filling, with the blue disk as the reservoir. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P191
open S03

theorem red_side_bound (h1 : CriticalFK.S03.U3_ring) (h : CriticalFK.S09.ReservoirLocalLimit)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) : ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ,
      α ≤ k / B n → k / B n ≤ β → ∀ S : Set (Disk l),
      (n : ℝ≥0∞) * ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ q.2.2 ∈ S} ≤
        ENNReal.ofReal (4 * Real.exp (-2) / α ^ 2 + 1) * criticalDisk l S := by
  filter_upwards [local_bound h hα hαβ] with n hn k l hl hl' S
  obtain ⟨p1, -, -⟩ := h1.2.2.2 k l
  have e0 : {q : RingWord k l × (Disk k × Disk l) | q.2 ∈ volumeConstraint n k l ∧ q.2.2 ∈ S} =
      univ ×ˢ {D | D ∈ volumeConstraint n k l ∧ D.2 ∈ S} := by ext q; simp
  have e : ringFillings k l {q | q.2 ∈ volumeConstraint n k l ∧ q.2.2 ∈ S} =
      ∫⁻ E, S.indicator (fun E => criticalDisk k {D : Disk k | (diskVolume D : ℤ) =
        2 * (n : ℤ) - ((k + l + diskVolume E : ℕ) : ℤ)}) E ∂criticalDisk l := by
    rw [e0, ringFillings, Measure.prod_prod, measure_univ, one_mul, independentDisks,
      Measure.prod_apply_symm .of_discrete]
    refine lintegral_congr fun E => ?_
    by_cases hE : E ∈ S
    · rw [indicator_of_mem hE]
      congr 1
      ext D
      change ((diskVolume D : ℤ) + diskVolume E = 2 * (n : ℤ) - k - l ∧ E ∈ S) ↔ _
      simp only [hE, and_true, mem_ofPred_eq]
      push_cast
      constructor <;> intro h <;> linarith
    · rw [indicator_of_notMem hE]
      convert measure_empty (μ := criticalDisk k)
      ext D
      change ((D, E) ∈ volumeConstraint n k l ∧ E ∈ S) ↔ _
      simp [hE]
  rw [e, ← lintegral_const_mul _ .of_discrete, ← lintegral_indicator_const .of_discrete]
  refine lintegral_mono fun E => ?_
  by_cases hE : E ∈ S
  · simp only [indicator_of_mem hE]
    rw [volume_point, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hn k _ hl hl')
  · simp only [indicator_of_notMem hE, mul_zero, le_refl]

/-- **Transfer for the red filling.** The events are small for the fresh disks of a wider window. -/
theorem fresh_transfer_red (h1 : CriticalFK.S03.U3_ring) (h2 : CriticalFK.S03.U3_ringConcentration)
    (h3 : CriticalFK.S09.ReservoirLocalLimit) (h4 : CriticalFK.S09.U5_18a) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) (bad : ∀ (_ : ℕ) (l : ℕ), Set (Disk l)) {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (hbad : ∀ᶠ n in atTop, ∀ l, scaleWindow (a / 2) (2 * b) n l → criticalDisk l (bad n l) ≤ δ n) :
    Tendsto (fun m => ∫⁻ x, cutLaw x.1.2.1 x.2.1
      {c | scaleWindow a b (m + 1) c.1.1 ∧ c.2.2.2 ∈ bad (m + 1) c.1.2} ∂S09.finiteMarkedLaw m)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := base_bounded h4 ha hab
  set K : ℝ≥0∞ := ENNReal.ofReal (4 * Real.exp (-2) / a ^ 2 + 1) with hK
  have s := tendsto_add_atTop_nat 1
  have hlim : Tendsto (fun m : ℕ => ringTail a b (m + 1) + C * (K * δ (m + 1))) atTop (𝓝 0) := by
    have t2 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hδ.comp s)
      (Or.inr (ENNReal.ofReal_ne_top : K ≠ ⊤))) (Or.inr hC)
    simpa using ((h2.2.2.2.1 a b ha hab).comp s).add t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  obtain ⟨N, hN⟩ := h2.2.2.2.2 a b (1 / 2) ha hab (by norm_num)
  filter_upwards [s.eventually (red_side_bound h1 h3 ha hab), s.eventually hb, s.eventually hbad,
    eventually_ge_atTop N] with m hm hbm hbd hNm
  rw [marked_cut_set h1]
  have hsub : {c : CutCode | scaleWindow a b (m + 1) c.1.1 ∧ c.2.2.2 ∈ bad (m + 1) c.1.2} ⊆
      {c | scaleWindow a b (m + 1) c.1.1 ∧ ¬ centralWindow c.1.1 c.1.2} ∪
      {c | (scaleWindow a b (m + 1) c.1.1 ∧ scaleWindow (a / 2) (2 * b) (m + 1) c.1.2) ∧
        c.2.2.2 ∈ bad (m + 1) c.1.2} := by
    rintro c ⟨hw, hc⟩
    by_cases hz : centralWindow c.1.1 c.1.2
    · refine Or.inr ⟨⟨hw, ?_⟩, hc⟩
      have h5 := abs_le.1 (hN (m + 1) c.1.1 c.1.2 (by omega) hw hz)
      obtain ⟨w1, w2⟩ := hw
      have hr : 0 < (c.1.1 : ℝ) / B (m + 1) := ha.trans_le w1
      have hk : (0 : ℝ) < c.1.1 := by
        rcases (Nat.cast_nonneg (α := ℝ) c.1.1).eq_or_lt with h | h
        · rw [← h, zero_div] at hr; exact absurd hr (lt_irrefl _)
        · exact h
      have e : (c.1.2 : ℝ) / B (m + 1) = (c.1.2 / c.1.1) * (c.1.1 / B (m + 1)) := by
        rw [div_mul_div_cancel₀ hk.ne']
      unfold scaleWindow
      rw [e]
      constructor <;> nlinarith [h5.1, h5.2]
    · exact Or.inl ⟨hw, hz⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (unbalanced_le h1 a b _) ?_))
  rw [fillingIntensity, Measure.sum_apply _ .of_discrete]
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
    ((ENNReal.tsum_mul_right (a := K * δ (m + 1))).trans_le (mul_le_mul_left hbm _))
  by_cases hp : 0 < p.1 + p.2
  swap
  · rw [ite_eq_right hp]; simp
  rw [ite_eq_left hp, Measure.smul_apply, Measure.map_apply .of_discrete .of_discrete,
    Measure.restrict_apply .of_discrete, smul_eq_mul]
  by_cases hw : scaleWindow a b (m + 1) p.1 ∧ scaleWindow (a / 2) (2 * b) (m + 1) p.2
  · rw [ite_eq_left hw.1, prefactor_eq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      mul_comm ((m + 1 : ℕ) : ℝ≥0∞), mul_assoc]
    refine mul_le_mul_right ?_ _
    refine le_trans (mul_le_mul_right (measure_mono fun q hq => ?_) _)
      ((hm p.1 p.2 hw.1.1 hw.1.2 (bad (m + 1) p.2)).trans (mul_le_mul_right (hbd _ hw.2) _))
    exact ⟨hq.2, hq.1.2⟩
  · have e : Sigma.mk p ⁻¹' {c : CutCode | (scaleWindow a b (m + 1) c.1.1 ∧
        scaleWindow (a / 2) (2 * b) (m + 1) c.1.2) ∧ c.2.2.2 ∈ bad (m + 1) c.1.2} = ∅ := by
      ext q
      simp only [mem_preimage, mem_empty_iff_false, iff_false]
      exact fun h => hw h.1
    rw [e, empty_inter, measure_empty, mul_zero]
    exact zero_le

#print axioms fresh_transfer_red
end CriticalFK.P191
