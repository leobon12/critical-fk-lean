import CriticalFK.P2080
import CriticalFK.P2136
import CriticalFK.P1587Shown

/-! P2176, part 5: two properties of almost every sample. In every short passage of a caller a positive child is cut off (`rich_of`), and the colour of a mosaic address is the colour of the caller which it names (`name_blue`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open I01 S08 P1587 P2111 P1153
open P598 (BornAt nodeAt lifeOf)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem rich_of (O : Ok x ω) (a : S12.Address) (s t : ℝ≥0) (h : s < t) (ha : P2067.Alive (surfaceInput x ω) a t) :
    ∃ i k σ, BornAt (surfaceInput x ω) a i k σ ∧ s < σ ∧ σ < t ∧ P598.posAt (surfaceInput x ω) (P598.kid a i) = true := by
  have F := P2066.facts_of O.fit
  obtain ⟨p, p1, hw⟩ := ha
  cases Option.some.inj ((F.node_at a).symm.trans p1)
  have h1 : (t : ℝ) ≤ (lifeOf (nd (surfaceInput x ω) a)).toReal := by
    rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono (F.tree.top a) hw.le
  obtain ⟨σ, h2, h0, h3⟩ := O.both a _ (tree_at O a) true s t h h1
  obtain ⟨i, hi⟩ := F.tree.jump a σ h0
  obtain ⟨k, hk⟩ := F.born_of h0 hi
  refine ⟨i, k, σ, hk, h2.1, h2.2, ?_⟩
  unfold P598.posAt
  rw [show P598.kid a i = P873.child a i from P1860.kid_child a i, F.node_at, ← h3]
  exact F.sign a i σ h0 hi

/-- **The colour of a name.** -/
theorem name_blue (S : P1860.Fit x ω) {A b : S12.Address} (h : P1995.TreeName (surfaceInput x ω) A b) : addressBlue A = P598.blueAt (surfaceInput x ω) b := by
  refine blue_follow S.sam.fine.base.node ?_
  filter_upwards [P2136.follows_of S A b h, S.sam.fine.full b] with j h1 ⟨c, h2, _⟩
  exact ⟨c, h2, h1.trans h2⟩

end CriticalFK.P2176
