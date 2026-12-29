import CriticalFK.S11DefsReadouts

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.S11

/-- A slot is the original boundary (none) or a positive-jump circle. -/
def originBand (v : S07.CornerPath) (a : S07.Side)
    (o : Option ℕ) (r : ℝ≥0) (h : ℝ) : Prop :=
  match o with
  | none => r = 0 ∧ 0 < h ∧ h < S07.sidePath v a 0
  | some j => S07.jumpEnumeration v j = some (r, a) ∧
      0 < S07.sideJump v a r ∧ S07.sideLeft v a r < h ∧ h < S07.sidePath v a r

/-- Strictly inherited open heights, with positive clearance on the retained
time interval. The pre/post endpoint is explicit; the origin jump itself is
not erroneously tested against its pre value. -/
def inheritedBand (v : S07.CornerPath) (a : S07.Side)
    (t : ℝ≥0) (post : Bool) (o : Option ℕ) : Set ℝ :=
  {h | 0 < h ∧ ∃ r : ℝ≥0, (r < t ∨ (r = t ∧ post = true)) ∧
    originBand v a o r h ∧ ∃ η > 0,
      h + η < frontierValue v a t post ∧
      ∀ u ∈ Ioo r t, h + η < min (S07.sideLeft v a u) (S07.sidePath v a u)}

def inheritedMass (v : S07.CornerPath) (a : S07.Side) (t : ℝ≥0) (post : Bool) : ℝ≥0∞ :=
  ∑' o : Option ℕ, volume (inheritedBand v a t post o)

def FrontierCoverage (v : S07.CornerPath) : Prop :=
  ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ a post,
    (t = 0 → post = true) →
    (∀ o, IsOpen (inheritedBand v a t post o)) ∧
    (Pairwise fun o p => Disjoint (inheritedBand v a t post o) (inheritedBand v a t post p)) ∧
    volume (Ioo 0 (frontierValue v a t post) \ ⋃ o, inheritedBand v a t post o) = 0 ∧
    inheritedMass v a t post = ENNReal.ofReal (frontierValue v a t post)

/-- No selection or field theorem is needed for the empty original boundary. -/
example (v : S07.CornerPath) (a : S07.Side) (h : S07.sidePath v a 0 = 0)
    (r : ℝ≥0) (x : ℝ) : ¬ originBand v a none r x := by
  simp only [originBand, h]
  intro hx
  exact (not_lt_of_ge hx.2.1.le) hx.2.2

end CriticalFK.S11
