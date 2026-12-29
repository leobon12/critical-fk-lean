import CriticalFK.P660Law
import CriticalFK.P484View

/-! P914: the cells of the limit fan are nested, almost surely. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P914
open S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem view_maps {z : Z} (h : ∀ a, P660.GoodStep T (Φ.node z a)) :
    ∀ a b, MapsTo (Φ.viewFrom z b a) (closedBall 0 1) (closedBall 0 1)
  | [], _ => mapsTo_id _
  | i :: a, b => (P484.map_mapsTo (h b).1 ((h b).1.2.2.2.2.2.2.2.2.1 _ ((h b).2.2 i))).comp (view_maps h a (b ++ [i]))

theorem view_append (z : Z) (c : List ℕ) : ∀ a b, Φ.viewFrom z b (a ++ c) = Φ.viewFrom z b a ∘ Φ.viewFrom z (b ++ a) c
  | [], b => by simp [FanSpace.viewFrom]
  | i :: a, b => by
    simp only [List.cons_append, FanSpace.viewFrom, view_append z c a (b ++ [i]), List.append_assoc, List.nil_append,
      Function.comp_assoc]

/-- Every cell of generation `e` lies in a cell of each earlier generation `d`. -/
def Nested (Φ : FanSpace T Z) (z : Z) : Prop :=
  ∀ d e, d ≤ e → ∀ (ε : ℝ) S, InsideOne ε (Φ.cells e z) S → InsideOne ε (Φ.cells d z) S

theorem nested_ae (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Nested Φ z := by
  filter_upwards [P660.fan_good h] with z hz d e hde ε S hS
  obtain ⟨_, ⟨a, ha, rfl⟩, hS⟩ := hS
  refine ⟨_, ⟨a.take d, by simp [ha, hde], rfl⟩, fun p hp => ?_⟩
  obtain ⟨_, ⟨q, hq, rfl⟩, hd⟩ := hS p hp
  have e1 : Φ.view z a q = Φ.view z (a.take d) (Φ.viewFrom z (a.take d) (a.drop d) q) := by
    have := congrFun (view_append (Φ := Φ) z (a.drop d) (a.take d) []) q
    rwa [List.take_append_drop, List.nil_append] at this
  exact ⟨_, ⟨_, view_maps hz _ _ hq, rfl⟩, e1 ▸ hd⟩

#print axioms nested_ae
end CriticalFK.P914
