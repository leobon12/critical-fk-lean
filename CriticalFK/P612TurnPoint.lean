import CriticalFK.P612TurnLength

/-! P612: the same boundary point in the inverted length coordinate. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49

theorem inverse_cdf {h k : HField} (Hh : FineLengths h)
    (he : (lenM 2 k).map (fun x : ℝ => -x⁻¹) = lenM 2 h)
    (s : Side) {x : ℝ} (hx : 0 < x) :
    (bank 2 k s.opp (Ioc 0 x⁻¹)).toReal =
      (len 2 s h).toReal - (bank 2 h s (Ioc 0 x)).toReal := by
  have hpre : (fun y : ℝ => y⁻¹) ⁻¹' Ioc 0 x⁻¹ = Ici x := by
    ext y
    change (0 < y⁻¹ ∧ y⁻¹ ≤ x⁻¹) ↔ x ≤ y
    constructor
    · rintro ⟨hy, hi⟩
      exact (inv_le_inv₀ (inv_pos.1 hy) hx).1 hi
    · intro hy
      exact ⟨inv_pos.2 (hx.trans_le hy), (inv_le_inv₀ (hx.trans_le hy) hx).2 hy⟩
  have hi : bank 2 h s (Ici x) = bank 2 h s (Ioi x) := by
    rw [← Ioi_union_left]
    exact le_antisymm ((measure_union_le _ _).trans (by
      rw [(Hh s).2.2.1 x, add_zero])) (measure_mono subset_union_left)
  have hs : bank 2 h s (Ioc 0 x) + bank 2 h s (Ioi x) = len 2 s h := by
    rw [← measure_union (by exact disjoint_left.2 fun y hy hy' => not_lt_of_ge hy.2 hy')
      measurableSet_Ioi, Ioc_union_Ioi_eq_Ioi hx.le, P439.bank_Ioi]
  have hf := fine_of_fineLengths Hh
  rw [bank_inverse he, Measure.map_apply measurable_inv measurableSet_Ioc, hpre, hi,
    ← hs, ENNReal.toReal_add (hf.lt_top s _).ne (hf.lt_top s _).ne]
  ring

theorem pointAt_inverse {h k : HField} (Hh : FineLengths h)
    (he : (lenM 2 k).map (fun x : ℝ => -x⁻¹) = lenM 2 h)
    (s : Side) {b : ℝ} (hb : 0 < b) (hbl : ENNReal.ofReal b < len 2 s h) :
    pointAt 2 s.opp ((len 2 s h).toReal - b) k = -(pointAt 2 s b h)⁻¹ := by
  obtain ⟨hx, hxv⟩ := quantile_spec Hh s hb hbl
  have ht := inverse_cdf Hh he s hx
  rw [hxv, ENNReal.toReal_ofReal hb.le] at ht
  rw [← ht, pointAt_cdf (fineLengths_inverse Hh he) s.opp (inv_pos.2 hx)]
  change s.opp.sign * (P430.q (bank 2 h s) b)⁻¹ =
    -(s.sign * P430.q (bank 2 h s) b)⁻¹
  cases s <;> simp [Side.opp, Side.sign]

end CriticalFK.P612
