import CriticalFK.P612Transport

/-! P612: recover the length clauses of an outside match from ordered transport. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41

theorem bank_apply_preimage (h : HField) (s : Side) (x : ℝ) :
    bank 2 h s (Ioc 0 x) = lenM 2 h {z | 0 < s.sign * z ∧ s.sign * z ≤ x} := by
  rw [S41.bank, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.2 Ioc_subset_Ioi_self,
    Measure.map_apply (measurable_const_mul _) measurableSet_Ioc]
  rfl

theorem lengths_of_transport {h k : HField} (F : ℝ ≃o ℝ) (hF : F 0 = 0)
    (he : (lenM 2 h).map F = lenM 2 k) :
    (∀ s, len 2 s h = len 2 s k) ∧
    ∀ (s : Side) (x : ℝ), 0 < x →
      0 < s.sign * F (s.sign * x) ∧
      bank 2 h s (Ioc 0 x) = bank 2 k s (Ioc 0 (s.sign * F (s.sign * x))) := by
  have hm : Measurable F := F.monotone.measurable
  have neg (x : ℝ) : F x < 0 ↔ x < 0 := by simpa only [hF] using F.lt_iff_lt (x := x) (y := 0)
  have pos (x : ℝ) : 0 < F x ↔ 0 < x := by simpa only [hF] using F.lt_iff_lt (x := 0) (y := x)
  constructor
  · intro s
    unfold len
    rw [← he, Measure.map_apply hm (P285.meas_ray s)]
    congr 1
    ext x
    cases s
    · simpa [Side.ray, Side.sign] using (neg x).symm
    · simpa [Side.ray, Side.sign] using (pos x).symm
  · intro s x hx
    have hp : 0 < s.sign * F (s.sign * x) := by
      cases s
      · simpa only [Side.sign, neg_one_mul, neg_pos] using (neg (-x)).2 (neg_neg_of_pos hx)
      · simpa only [Side.sign, one_mul] using (pos x).2 hx
    refine ⟨hp, ?_⟩
    have hA : MeasurableSet {z : ℝ | 0 < s.sign * z ∧ s.sign * z ≤ s.sign * F (s.sign * x)} :=
      (measurableSet_lt measurable_const (measurable_const_mul _)).inter
        (measurableSet_le (measurable_const_mul _) measurable_const)
    rw [bank_apply_preimage, bank_apply_preimage, ← he,
      Measure.map_apply hm hA]
    congr 1
    ext z
    cases s
    · simp only [Side.sign, neg_one_mul, neg_pos, neg_le_neg_iff,
        mem_setOf_eq, mem_preimage, neg, F.le_iff_le]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    · simp only [Side.sign, one_mul, mem_setOf_eq, mem_preimage, pos, F.le_iff_le]

end CriticalFK.P612
