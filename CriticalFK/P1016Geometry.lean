import CriticalFK.P1016Reduction
import CriticalFK.P1016Excursion
import CriticalFK.P209Loops

/-! Both charts of a wall have the same frontier. Applying crosscut
exclusion to both charts bounds the wall level itself. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
namespace CriticalFK.P1016
open S10 P801

theorem side_frontier {W : S10.Wall} (hW : W.Valid) (s : Side) :
    frontier (W.side s) = W.loop.trace := by
  obtain ⟨B, hB⟩ := P205.side_twoSides hW s
  exact hB.frontierA

theorem trace_connected {W : S10.Wall} (hW : W.Valid) :
    IsConnected W.loop.trace := by
  obtain ⟨η, hη, _⟩ := hW.1
  rw [← hη, ST3.trace_loopOf]
  exact isConnected_range η.continuous

/-- Each chart of the incident loop supplies the proper component. -/
theorem component_of_contact {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid)
    {s : Side} (hin : (W.loop.trace ∩ V.side s).Nonempty)
    (htouch : (W.loop.trace ∩ V.loop.trace).Nonempty) (t : Side) :
    ProperBoundaryComponent (V.side s) (W.side t) := by
  have hf := P205.sideChart_spec hW t
  apply properBoundaryComponent_of_meets
    (P205.side_twoSides hV s).choose_spec.openA hf.1 hf.2
  · simpa only [side_frontier hW t] using hin
  · simpa only [side_frontier hW t, side_frontier hV s] using htouch

/-- The two inequalities from the two side charts leave an interval of
radius one height gap for the real wall level. -/
theorem level_bound {W V : S10.Wall} {a b : ℝ}
    (hW : W.Valid) (hV : V.Valid) (hc : CrosscutPair V W b a)
    {s : Side} (hin : (W.loop.trace ∩ V.side s).Nonempty)
    (htouch : (W.loop.trace ∩ V.loop.trace).Nonempty) :
    |a - sideHeight b s| < heightGap := by
  have hlt : ∀ t, |sideHeight b s - sideHeight a t| < 2 * heightGap := by
    intro t
    apply lt_of_not_ge
    intro he
    exact hc s t he (component_of_contact hW hV hin htouch t)
  have hl := abs_lt.1 (hlt Side.left)
  have hr := abs_lt.1 (hlt Side.right)
  apply abs_lt.2
  simp only [sideHeight, Side.sign, neg_one_mul, one_mul] at hl hr ⊢
  constructor <;> linarith

/-- No assumption on parity or on the descendant hierarchy is needed
for the crossing exclusion. -/
theorem crossingBound : CrossingBound := by
  intro W V a b hW hV hc
  have hv := P209.wall_sides hV
  by_cases htouch : (W.loop.trace ∩ V.loop.trace).Nonempty
  · by_contra hn
    have hnL : ¬ W.loop.trace ⊆ closure V.left := fun h => hn (Or.inl h)
    have hnR : ¬ W.loop.trace ⊆ closure V.right := fun h => hn (Or.inr h)
    obtain ⟨x, hxW, hx⟩ := Set.not_subset.1 hnL
    obtain ⟨y, hyW, hy⟩ := Set.not_subset.1 hnR
    have hxoff : x ∈ V.loop.traceᶜ := fun h => hx (hv.clA h)
    have hyoff : y ∈ V.loop.traceᶜ := fun h => hy (hv.clB h)
    have hxR : x ∈ V.right :=
      (show x ∈ V.left ∪ V.right from hv.union ▸ hxoff).resolve_left
        (fun h => hx (subset_closure h))
    have hyL : y ∈ V.left :=
      (show y ∈ V.left ∪ V.right from hv.union ▸ hyoff).resolve_right
        (fun h => hy (subset_closure h))
    have hleft := abs_lt.1 (level_bound hW hV hc (s := .left) ⟨y, hyW, hyL⟩ htouch)
    have hright := abs_lt.1 (level_bound hW hV hc (s := .right) ⟨x, hxW, hxR⟩ htouch)
    simp only [sideHeight, Side.sign, neg_one_mul, one_mul] at hleft hright
    linarith
  · have hd : Disjoint W.loop.trace V.loop.trace :=
      disjoint_left.2 fun x hx hy => htouch ⟨x, hx, hy⟩
    rcases hv.side_of (trace_connected hW).isPreconnected hd with h | h
    · exact Or.inl (h.trans subset_closure)
    · exact Or.inr (h.trans subset_closure)

/-- The open portion in `TouchesFrom` supplies an interior point of the
angular preimage; the contact set itself may be arbitrary. -/
theorem contactBound : ContactBound := by
  intro W V a b hW hV hc s hs
  obtain ⟨htouch, η, _, hη, hinterior⟩ := hs
  apply level_bound hW hV hc _ htouch
  refine ⟨η.run (1 / 2), hη ?_, hinterior (P209.half_mem η)⟩
  exact ⟨1 / 2, by norm_num, rfl⟩

end CriticalFK.P1016
