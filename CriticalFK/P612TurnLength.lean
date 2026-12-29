import CriticalFK.P612Length

/-! P612: boundary lengths in the inverted half-plane chart. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49

theorem inverse_length {h k : HField}
    (he : (lenM 2 k).map (fun x : ℝ => -x⁻¹) = lenM 2 h) :
    lenM 2 k = (lenM 2 h).map (fun x : ℝ => -x⁻¹) := by
  have hm : Measurable (fun x : ℝ => -x⁻¹) := measurable_inv.neg
  have hf := congrArg (fun μ : Measure ℝ => μ.map (fun x : ℝ => -x⁻¹)) he
  rw [Measure.map_map hm hm] at hf
  simpa only [Function.comp_def, inv_neg, inv_inv, neg_neg, Measure.map_id'] using hf

theorem bank_inverse {h k : HField}
    (he : (lenM 2 k).map (fun x : ℝ => -x⁻¹) = lenM 2 h) (s : Side) :
    bank 2 k s.opp = (bank 2 h s).map (fun x : ℝ => x⁻¹) := by
  have hm : Measurable (fun x : ℝ => -x⁻¹) := measurable_inv.neg
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply measurable_inv hA]
  unfold S41.bank
  rw [Measure.restrict_apply hA, Measure.restrict_apply (measurable_inv hA),
    Measure.map_apply (measurable_const_mul _) (hA.inter measurableSet_Ioi),
    Measure.map_apply (measurable_const_mul _) ((measurable_inv hA).inter measurableSet_Ioi),
    inverse_length he,
    Measure.map_apply hm ((measurable_const_mul _) (hA.inter measurableSet_Ioi))]
  congr 1
  ext x
  cases s <;> simp [Side.opp, Side.sign, inv_neg, inv_pos, inv_neg'']

theorem fineLengths_inverse {h k : HField} (Hh : FineLengths h)
    (he : (lenM 2 k).map (fun x : ℝ => -x⁻¹) = lenM 2 h) : FineLengths k := by
  intro s
  have hs : s.opp.opp = s := by cases s <;> rfl
  have hb : bank 2 k s = (bank 2 h s.opp).map (fun x : ℝ => x⁻¹) := by
    simpa only [hs] using bank_inverse he s.opp
  have ht : len 2 s k = len 2 s.opp h := by
    rw [← P439.bank_all, hb, Measure.map_apply measurable_inv MeasurableSet.univ,
      preimage_univ, P439.bank_all]
  refine ⟨ht ▸ (Hh s.opp).1, ht ▸ (Hh s.opp).2.1, ?_, ?_⟩
  · intro x
    rw [hb, Measure.map_apply measurable_inv (measurableSet_singleton x)]
    have hx : (fun z : ℝ => z⁻¹) ⁻¹' {x} = {x⁻¹} := by
      ext z
      change z⁻¹ = x ↔ z = x⁻¹
      constructor
      · intro hz; simpa using congrArg (fun z : ℝ => z⁻¹) hz
      · rintro rfl; simp
    rw [hx]
    exact (Hh s.opp).2.2.1 _
  · intro B hB ho hn
    rw [hb, Measure.map_apply measurable_inv ho.measurableSet]
    apply (Hh s.opp).2.2.2 _
    · intro x hx; exact inv_pos.1 (show 0 < x⁻¹ from hB hx)
    · apply isOpen_iff_mem_nhds.2
      intro x hx
      exact (continuousAt_inv₀ (inv_pos.1 (show 0 < x⁻¹ from hB hx)).ne').preimage_mem_nhds
        (ho.mem_nhds hx)
    · obtain ⟨x, hx⟩ := hn
      exact ⟨x⁻¹, by simpa using hx⟩

theorem pointAt_cdf {h : HField} (Hh : FineLengths h) (s : Side) {x : ℝ} (hx : 0 < x) :
    pointAt 2 s (bank 2 h s (Ioc 0 x)).toReal h = s.sign * x := by
  have hf := fine_of_fineLengths Hh
  have hp : 0 < bank 2 h s (Ioc 0 x) := by
    simpa only [Ioc_self, measure_empty] using hf.lt s (a := 0) le_rfl hx
  have ht := hf.lt_total s hx.le
  have hb := ENNReal.toReal_pos hp.ne' (ht.trans (Hh s).2.1).ne
  have he := ENNReal.ofReal_toReal (ht.trans (Hh s).2.1).ne
  obtain ⟨hq, hqv⟩ := quantile_spec Hh s hb (by rwa [he])
  have hqx := hf.inj s hq.le hx.le (hqv.trans he)
  change s.sign * P430.q _ _ = s.sign * x
  rw [hqx]

end CriticalFK.P612
