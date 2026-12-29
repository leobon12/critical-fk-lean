import CriticalFK.P660Law
import CriticalFK.P660Sequence
import CriticalFK.P484View

/-! P660: almost every sample of the fan is good for the placement. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P660
open S48 S07

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem size_pos {Φ : FanSpace T Z} {z : Z} (h : ∀ a, GoodStep T (Φ.node z a)) : ∀ a b, 0 < Φ.sizeFrom z b a
  | [], _ => one_pos
  | i :: a, b => mul_pos (jump_pos ((h b).2.2 i)) (size_pos h a (b ++ [i]))

theorem view_maps {Φ : FanSpace T Z} {z : Z} (h : ∀ a, GoodStep T (Φ.node z a)) :
    ∀ a b, MapsTo (Φ.viewFrom z b a) (closedBall 0 1) (closedBall 0 1)
  | [], _ => mapsTo_id _
  | i :: a, b => (P484.map_mapsTo (h b).1 ((h b).1.2.2.2.2.2.2.2.2.1 _ ((h b).2.2 i))).comp (view_maps h a (b ++ [i]))

theorem goodFan_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, GoodFan Φ z := by
  filter_upwards [fan_good h] with z hz
  exact ⟨(hz []).1.1, fun a => size_pos hz a [], fun a => view_maps hz a []⟩

end CriticalFK.P660
#print axioms CriticalFK.P660.goodFan_ae
