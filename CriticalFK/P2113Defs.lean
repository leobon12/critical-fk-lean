import CriticalFK.P2069Plan

/-! P2113: the one fact about both surfaces which the proof of `P2069.Gap4` uses: marked places which are far apart have the same order in x and in y (`FarOrder`). The texts of `P2069.Reads`, `Bridged`, `Rigid` are the
repaired ones. -/
noncomputable section
open Filter Topology
namespace CriticalFK.P2113
open P2069

/-- The four numbers of two places q, q' at one caller and one cut, in X and in Y. -/
def Four (X Y : ℕ → Stage) (i n : ℕ) (q q' : Spot) (l : Loc) (j : ℕ) (v v' w w' : ℤ) : Prop :=
  Reads (X j) q ((X j).addr i n) l v ∧ Reads (X j) q' ((X j).addr i n) l v' ∧ Reads (Y j) q ((Y j).addr i n) l w ∧ Reads (Y j) q' ((Y j).addr i n) l w'

/-- **Marked places whose distance is of the order of the scale in the first sequence are different, and in the same order, in the second.** One caller, one cut. The target of a caller which is kept whole is left out. -/
def FarOrder : Rel := fun X Y => ∀ (i n : ℕ) (q q' : Spot) (l : Loc), q ≠ .loose → q' ≠ .loose → ∀ δ : ℝ, 0 < δ →
  (∀ᶠ j in atTop, ∀ v v' w w' : ℤ, Four X Y i n q q' l j v v' w w' → (v : ℝ) + δ * (X j).P ≤ v') → ∀ᶠ j in atTop, ∀ v v' w w' : ℤ, Four X Y i n q q' l j v v' w w' → w < w'

end CriticalFK.P2113
