import CriticalFK.P1091Small
import CriticalFK.P202Loops
import CriticalFK.P1025Plan

/-! P1091: every loop of an arbitrary preliminary witness with the full Gibbs hierarchy is small.
A side of the wall which avoids infinity contains another loop (a first generation cell of its side
tree), hence a neighbour whose side carpet carries the wall and which itself avoids infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P1091
open S10 P202 P801

/-- Each side of each wall of a spherical hierarchy contains another loop. -/
theorem exists_inside {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {h : PlaneField}
    (hH : SphericalHierarchy h S) {W : Wall} (hW : Occurs S W) (s : Side) :
    ∃ V, Occurs S V ∧ V.loop.trace ⊆ W.side s := by
  obtain ⟨D, hD, -, hinf⟩ := hH.2 W hW s
  obtain ⟨i, hi, -⟩ := (hinf [] D.root_active 1 (Or.inl rfl)).nonempty
  obtain ⟨V, t, hV, ht, -⟩ := hD.2.2.1 [i] (by simp) hi
  refine ⟨V, hV, (P209.sides (valid_of hS hV) t).clA.trans ?_⟩
  rw [ht, ← hD.1]
  exact D.tree.child_closure i [] hi

/-- **P1025.Gap3.** -/
theorem Gap3_of : CriticalFK.P1025.Gap3 := by
  intro hF hD p Q hQ hG
  obtain ⟨hH, L, hm, he, -⟩ := hG
  have hc := (P208.ae_wallCampbell_iff Q _).1 hQ.2.2.2.2.2.2.2.2.1
  have hl := (P208.ae_wallCampbell_iff Q _).1 (ae_side_small hF hD hQ hm he .left)
  have hr := (P208.ae_wallCampbell_iff Q _).1 (ae_side_small hF hD hQ hm he .right)
  filter_upwards [hQ.2.2.1, hc, hl, hr, hH] with y hv hc hl hr hh
  obtain ⟨h, -, hh⟩ := hh
  intro W hW
  have hS := hv.1
  have hWv := valid_of hS hW
  obtain ⟨s, hs⟩ : ∃ s, pole ∉ W.side s := by
    by_contra hn
    push Not at hn
    exact (P209.wall_sides hWv).disj.le_bot ⟨hn .left, hn .right⟩
  obtain ⟨V, hV, hVs⟩ := exists_inside hS hh hW s
  obtain ⟨X, t, hX, hXs, hd⟩ := exists_neighbour hS hW hV hVs
  have hXp : pole ∉ X.loop.trace := fun hp => hs (hXs hp)
  refine small_of_neighbour (x := (y, X)) (t := t) (valid_of hS hX) (P209.isClosed_trace _) hd.2.1
    (trace_sub_sideCarpet hS hd) (hc X hX t) ?_
  cases t with
  | left => exact hl X hX hXp
  | right => exact hr X hX hXp

end CriticalFK.P1091

#print axioms CriticalFK.P1091.Gap3_of
