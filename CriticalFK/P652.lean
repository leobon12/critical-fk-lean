import CriticalFK.P652Law
import CriticalFK.P652Restrict

/-! P652: `S48.FanExists`. On the tree space with spare samples (`P652Enlarge`) the recursion (`P652Build`) is a fan (`P652Law`);
its nodes are almost surely no spare samples, so it is a fan of `T` itself (`P652Restrict`). -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.P652
open S48

/-- **T2, the limit fan exists**, without hypotheses. -/
theorem FanExists_of : CriticalFK.S48.FanExists := by
  intro Ω _ _ T hT hF w hw
  have := hT.1
  obtain ⟨ω0⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure T.law
  obtain ⟨f, hf, ha, hu, κ, hR, hκ⟩ := exists_draw hT
  have sL := standard_loopDisk
  have sM : StandardBorelSpace P660.Marks := inferInstanceAs (StandardBorelSpace (List ℕ → ℕ → ℝ))
  exact ⟨World, inferInstance, inferInstance, restrictFan (fan (more T) f w) ω0, rfl,
    restrict_isFan (fan_isFan w (more_tree hT) (more_free hT hF) hw hf ha hu hR hκ) hT hF ω0⟩

end CriticalFK.P652
#print axioms CriticalFK.P652.FanExists_of
