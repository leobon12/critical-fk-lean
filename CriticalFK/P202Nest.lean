import CriticalFK.P209Single
import CriticalFK.P38JordanBoundary

/-! P202: the nesting of the loops of a valid system. If a loop `V` lies on the side `s` of `W`, some loop `X` on that
side has `W` as a direct child. Finiteness: a loop which separates `V` from `W` is not small. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical

namespace CriticalFK.P202
open S10 P209

theorem trace_connected {W : Wall} (hW : W.Valid) : IsConnected W.loop.trace := by
  obtain ⟨η, hη, -⟩ := id hW.1
  rw [← hη, ST3.trace_loopOf]
  exact isConnected_range η.continuous

theorem side_disj {W : Wall} (hW : W.Valid) (s : Side) : Disjoint (W.side s) W.loop.trace := by
  obtain ⟨B, hB, -⟩ := side_twoSides hW s
  exact hB.disjA

/-- A connected set which avoids the loop and meets a side lies in it. -/
theorem sub_side {W : Wall} (hW : W.Valid) {s : Side} {A : Set Sph} (hA : IsPreconnected A)
    (hd : Disjoint A W.loop.trace) (hm : (A ∩ W.side s).Nonempty) : A ⊆ W.side s := by
  obtain ⟨B, hB, -⟩ := side_twoSides hW s
  refine (hB.side_of hA hd).resolve_right fun h => ?_
  obtain ⟨x, hx, hxs⟩ := hm
  exact hB.disj.le_bot ⟨hxs, h hx⟩

/-- A connected set which avoids the loop lies on one side. -/
theorem exists_side {W : Wall} (hW : W.Valid) {A : Set Sph} (hA : IsPreconnected A)
    (hd : Disjoint A W.loop.trace) : ∃ s, A ⊆ W.side s :=
  ((wall_sides hW).side_of hA hd).elim (fun h => ⟨.left, h⟩) fun h => ⟨.right, h⟩

/-- The side with its loop is connected. -/
theorem side_union_connected {W : Wall} (hW : W.Valid) (s : Side) : IsConnected (W.side s ∪ W.loop.trace) := by
  obtain ⟨B, hB, -⟩ := side_twoSides hW s
  rw [← hB.closureA]
  exact hB.connA.closure

variable {p : Bool} {S : WallSystem}

theorem valid_of (hS : ValidSystem p S) {W : Wall} (h : Occurs S W) : W.Valid := (hS.1 W h).1

theorem disj_of (hS : ValidSystem p S) {W V : Wall} (hW : Occurs S W) (hV : Occurs S V) (h : W.loop ≠ V.loop) :
    Disjoint W.loop.trace V.loop.trace := hS.2.2.2 W V hW hV h

/-- **A direct child is on the side carpet.** -/
theorem trace_sub_sideCarpet (hS : ValidSystem p S) {X W : Wall} {t : Side} (h : DirectChild S X t W) :
    W.loop.trace ⊆ sideCarpet S X t := by
  intro x hx
  refine ⟨subset_closure (h.2.1 hx), fun hc => ?_⟩
  simp only [mem_iUnion, exists_prop] at hc
  obtain ⟨Y, hY, u, hu, hxu⟩ := hc
  by_cases he : W.loop = Y.loop
  · exact (side_disj (valid_of hS hY.1) u).le_bot ⟨hxu, he ▸ hx⟩
  · have h1 := disj_of hS h.1 hY.1 he
    have h2 := sub_side (valid_of hS hY.1) (trace_connected (valid_of hS h.1)).isPreconnected h1 ⟨x, hx, hxu⟩
    exact h.2.2 ⟨Y, hY.1, fun e => he e.symm, hY.2.1, u, h2, hu⟩

/-- **A parent which has `W` as a direct child**, on the side of `W` where another loop lies. -/
theorem exists_parent (hS : ValidSystem p S) {W V : Wall} (hW : Occurs S W) (hV : Occurs S V) {s : Side}
    (hVs : V.loop.trace ⊆ W.side s)
    (hfin : {n | ∃ X, S n = some X ∧ X.loop.trace ⊆ W.side s ∧ ∃ t, W.loop.trace ⊆ X.side t ∧
      Disjoint V.loop.trace (X.side t)}.Finite) :
    ∃ X t, Occurs S X ∧ X.loop.trace ⊆ W.side s ∧ DirectChild S X t W := by
  have hWv := valid_of hS hW
  have hVv := valid_of hS hV
  -- the pairs (loop, side) which separate `V` from `W`
  let C : Set (Set Sph) := {A | ∃ X t, Occurs S X ∧ X.loop.trace ⊆ W.side s ∧ W.loop.trace ⊆ X.side t ∧
    Disjoint V.loop.trace (X.side t) ∧ X.side t = A}
  have hC : C.Finite := by
    let G : ℕ × Bool → Set Sph := fun q => ((S q.1).getD defaultWall).side (if q.2 then .left else .right)
    refine ((hfin.prod (finite_univ (α := Bool))).image G).subset ?_
    rintro A ⟨X, t, ⟨n, hn⟩, h1, h2, h3, rfl⟩
    refine ⟨(n, match t with | .left => true | .right => false), ⟨⟨X, hn, h1, t, h2, h3⟩, mem_univ _⟩, ?_⟩
    show ((S n).getD defaultWall).side _ = _
    rw [hn]
    cases t <;> rfl
  have hne : C.Nonempty := by
    have hd : Disjoint W.loop.trace V.loop.trace :=
      ((side_disj hWv s).mono_left hVs).symm
    obtain ⟨t, ht⟩ := exists_side hVv (trace_connected hWv).isPreconnected hd
    exact ⟨_, V, t, hV, hVs, ht, (side_disj hVv t).symm, rfl⟩
  obtain ⟨A, ⟨X, t, hX, hXs, hWX, hVX, rfl⟩, hmin⟩ := hC.exists_minimal hne
  refine ⟨X, t, hX, hXs, hW, hWX, ?_⟩
  rintro ⟨Y, hY, hYW, hYX, u, hWY, hYu⟩
  have hYv := valid_of hS hY
  have hVY : Disjoint V.loop.trace (Y.side u) := hVX.mono_right hYu
  have hYs : Y.loop.trace ⊆ W.side s := by
    obtain ⟨s', hs'⟩ := exists_side hWv (trace_connected hYv).isPreconnected (disj_of hS hY hW hYW)
    by_cases he : s' = s
    · exact he ▸ hs'
    exfalso
    -- otherwise the whole side, with `V`, is inside
    have hdis : Disjoint (W.side s ∪ W.loop.trace) Y.loop.trace := by
      refine Disjoint.mono_right hs' (disjoint_union_left.2 ⟨?_, (side_disj hWv s').symm⟩)
      have h := (wall_sides hWv).disj
      cases s <;> cases s' <;> first | exact (he rfl).elim | exact h | exact h.symm
    obtain ⟨x, hx⟩ := (trace_connected hWv).nonempty
    have h1 := sub_side hYv (side_union_connected hWv s).isPreconnected hdis ⟨x, Or.inr hx, hWY hx⟩
    obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
    exact hVY.le_bot ⟨hy, h1 (Or.inl (hVs hy))⟩
  have h1 : X.side t ⊆ Y.side u := hmin ⟨Y, u, hY, hYs, hWY, hVY, rfl⟩ hYu
  obtain ⟨y, hy⟩ := (trace_connected hYv).nonempty
  exact (side_disj hYv u).le_bot ⟨h1 (hYX hy), hy⟩

end CriticalFK.P202
