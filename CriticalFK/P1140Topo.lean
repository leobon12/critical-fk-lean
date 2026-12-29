import CriticalFK.P208ChildCells

/-! P1140: rerooting at the direct parent. If `P` surrounds `W` directly, then
the carpet of `W` on the side of infinity is the SAME closed set as the carpet
of `P` on the bounded side; its pieces are the siblings of `W` and the outer
side of `P`. No comparison of two hierarchies is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
namespace CriticalFK.P1140
open S10 P202 P209

/-- `P` is the direct parent of `W`: `t` is its bounded side, `s` is the side of
`W` which contains infinity. -/
structure Par (S : WallSystem) (W : Wall) (s : Side) (P : Wall) (t : Side) : Prop where
  occ : Occurs S P
  child : DirectChild S P t W
  out : pole ∈ W.side s
  inn : pole ∉ P.side t

theorem pole_side {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    pole ∈ W.side s ∨ pole ∈ W.side s.opp :=
  ((sides hW s).union ▸ hp : pole ∈ W.side s ∪ W.side s.opp)

/-- The side of `X` away from `W` lies in every side of `W` which it meets. -/
theorem away_sub {W X : Wall} (hW : W.Valid) (hX : X.Valid) {s x : Side}
    (h : W.loop.trace ⊆ X.side x.opp) {z : Sph} (hz : z ∈ X.side x ∪ X.loop.trace)
    (hzW : z ∈ W.side s) : X.side x ∪ X.loop.trace ⊆ W.side s := by
  refine sub_side hW (side_union_connected hX x).isPreconnected ?_ ⟨z, hz, hzW⟩
  exact (disjoint_union_left.2 ⟨(sides hX x).disj, (side_disj hX _).symm⟩).mono_right h

theorem trace_ne {W V : Wall} (hW : W.Valid) (hV : V.Valid) {s : Side}
    (h : V.loop.trace ⊆ W.side s) : V.loop ≠ W.loop := fun e => by
  obtain ⟨x, hx⟩ := (trace_connected hV).nonempty
  exact (side_disj hW s).le_bot ⟨h hx, e ▸ hx⟩

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
  (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
include hS hp

section par
variable {W P : Wall} {s t : Side} (h : Par S W s P t)
include h

theorem Par.pole_out : pole ∈ P.side t.opp :=
  (pole_side (valid_of hS h.occ) (hp _ h.occ) t).resolve_left h.inn

/-- The outer side of the parent and its loop lie on the outer side of `W`. -/
theorem Par.parent_sub : P.side t.opp ∪ P.loop.trace ⊆ W.side s :=
  away_sub (valid_of hS h.child.1) (valid_of hS h.occ) (x := t.opp)
    (by rw [opp_opp]; exact h.child.2.1) (Or.inl (h.pole_out hS hp)) h.out

/-- The bounded side of `W` lies on the bounded side of the parent. -/
theorem Par.inner_sub : W.side s.opp ⊆ P.side t := by
  have h1 := P208.opposite_side_antitone (valid_of hS h.occ) (valid_of hS h.child.1)
    (subset_union_left.trans (h.parent_sub hS hp))
  rwa [opp_opp] at h1

/-- The parent is a direct child of `W` on the outer side. -/
theorem Par.parent_child : DirectChild S W s P := by
  have hWv := valid_of hS h.child.1
  have hPv := valid_of hS h.occ
  refine ⟨h.occ, subset_union_right.trans (h.parent_sub hS hp), ?_⟩
  rintro ⟨X, hX, hXP, hXW, x, hPX, hXs⟩
  have hXv := valid_of hS hX
  have hXWl := trace_ne hWv hXv hXW
  have hpx : pole ∈ X.side x := by
    refine (pole_side hXv (hp X hX) x).resolve_right fun hpo => ?_
    -- otherwise `W` and the pole are both off `X.side x`, so `X.side x.opp` is everything outside
    have h1 : W.side s.opp ⊆ X.side x.opp := by
      have := P208.opposite_side_antitone hXv hWv hXs
      exact this
    have hWo : W.loop.trace ⊆ X.side x.opp := by
      rcases (sides hXv x).side_of (trace_connected hWv).isPreconnected
        (disj_of hS h.child.1 hX hXWl.symm) with h2 | h2
      · obtain ⟨y, hy⟩ := (trace_connected hWv).nonempty
        exact ((side_disj hWv s).le_bot ⟨hXs (h2 hy), hy⟩).elim
      · exact h2
    -- `P ⊆ X.side x`, the outer side of `P` contains the pole which is on the other side of `X`
    rcases (sides hPv t).side_of (side_union_connected hXv x.opp).isPreconnected
      (disjoint_union_left.2 ⟨((sides hXv x).disj.mono_left hPX).symm,
        disj_of hS hX h.occ hXP⟩) with h3 | h3
    · exact h.inn (h3 (Or.inl hpo))
    · obtain ⟨y, hy⟩ := (trace_connected hWv).nonempty
      exact (sides hPv t).disj.le_bot ⟨h.child.2.1 hy, h3 (Or.inl (hWo hy))⟩
  -- the outer side of `P` lies in `X.side x`, so `X` separates `W` from `P`
  have h1 : P.side t.opp ⊆ X.side x := by
    have hPd : X.loop.trace ⊆ P.side t ∨ X.loop.trace ⊆ P.side t.opp :=
      (sides hPv t).side_of (trace_connected hXv).isPreconnected (disj_of hS hX h.occ hXP)
    have hWo : W.loop.trace ⊆ X.side x.opp := by
      rcases (sides hXv x).side_of (trace_connected hWv).isPreconnected
        (disj_of hS h.child.1 hX hXWl.symm) with h2 | h2
      · obtain ⟨y, hy⟩ := (trace_connected hWv).nonempty
        exact ((side_disj hWv s).le_bot ⟨hXs (h2 hy), hy⟩).elim
      · exact h2
    rcases hPd with h2 | h2
    · exact sub_side hXv (sides hPv t).connB.isPreconnected
        ((sides hPv t).disj.symm.mono_right h2) ⟨pole, h.pole_out hS hp, hpx⟩
    · -- then the bounded side of `P` with its loop is connected, off `X`, and meets both sides
      have h4 := sub_side hXv (side_union_connected hPv t).isPreconnected
        (disjoint_union_left.2 ⟨(sides hPv t).disj.mono_right h2,
          (disj_of hS hX h.occ hXP).symm⟩)
        (s := x) (by
          obtain ⟨y, hy⟩ := (trace_connected hPv).nonempty
          exact ⟨y, Or.inr hy, hPX hy⟩)
      obtain ⟨y, hy⟩ := (trace_connected hWv).nonempty
      exact ((sides hXv x).disj.le_bot ⟨h4 (Or.inl (h.child.2.1 hy)), hWo hy⟩).elim
  have hXPt : X.loop.trace ⊆ P.side t := by
    rcases (sides hPv t).side_of (trace_connected hXv).isPreconnected
      (disj_of hS hX h.occ hXP) with h2 | h2
    · exact h2
    · obtain ⟨y, hy⟩ := (trace_connected hXv).nonempty
      exact ((side_disj hXv x).le_bot ⟨h1 (h2 hy), hy⟩).elim
  have hWo : W.loop.trace ⊆ X.side x.opp := by
    rcases (sides hXv x).side_of (trace_connected hWv).isPreconnected
      (disj_of hS h.child.1 hX hXWl.symm) with h2 | h2
    · obtain ⟨y, hy⟩ := (trace_connected hWv).nonempty
      exact ((side_disj hWv s).le_bot ⟨hXs (h2 hy), hy⟩).elim
    · exact h2
  have h5 : X.side x.opp ⊆ P.side t := by
    have := P208.opposite_side_antitone hPv hXv h1
    rwa [opp_opp] at this
  exact h.child.2.2 ⟨X, hX, hXWl, hXPt, x.opp, hWo, h5⟩

/-- A direct child of `W` on the outer side is the parent (with its outer side) or
a sibling (with its bounded side). -/
theorem Par.child_cases {V : Wall} {u : Side} (hV : DirectChild S W s V)
    (hu : V.side u ⊆ W.side s) :
    (V = P ∧ u = t.opp) ∨ (DirectChild S P t V ∧ V.side u ⊆ P.side t ∧ V.loop ≠ W.loop) := by
  have hW := h.child.1
  have hWv := valid_of hS hW
  have hPv := valid_of hS h.occ
  have hVv := valid_of hS hV.1
  have hPc := h.parent_child hS hp
  have hPu : P.side t.opp ⊆ W.side s := subset_union_left.trans (h.parent_sub hS hp)
  by_cases he : V.loop = P.loop
  · obtain rfl := P208.occurs_eq_of_loop_eq hS hV.1 h.occ he
    exact Or.inl ⟨rfl, P208.inner_side_unique hWv hVv hu hPu⟩
  right
  have hd := P208.child_closures_disjoint hS hW hV hPc hu hPu he
  rw [(sides hVv u).closureA, (sides hPv t.opp).closureA] at hd
  have hVP : V.side u ∪ V.loop.trace ⊆ P.side t := by
    rcases (sides hPv t).side_of (side_union_connected hVv u).isPreconnected
      (hd.mono_right subset_union_right) with h1 | h1
    · exact h1
    · obtain ⟨y, hy⟩ := (sides hVv u).connA.nonempty
      exact (hd.le_bot ⟨Or.inl hy, Or.inl (h1 (Or.inl hy))⟩).elim
  have hVW := trace_ne hWv hVv hV.2.1
  refine ⟨⟨hV.1, subset_union_right.trans hVP, ?_⟩, subset_union_left.trans hVP, hVW⟩
  rintro ⟨X, hX, hXV, hXP, x, hVX, hXs⟩
  have hXv := valid_of hS hX
  obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
  by_cases hXW : X.loop = W.loop
  · obtain rfl := P208.occurs_eq_of_loop_eq hS hX hW hXW
    rcases side_cases s x with rfl | rfl
    · exact h.inn (hXs h.out)
    · exact (sides hXv s).disj.le_bot ⟨hV.2.1 hy, hVX hy⟩
  rcases (sides hXv x).side_of (trace_connected hWv).isPreconnected
    (disj_of hS hW hX (Ne.symm hXW)) with h1 | h1
  · exact h.child.2.2 ⟨X, hX, hXW, hXP, x, h1, hXs⟩
  · have h2 := away_sub hWv hXv h1 (Or.inl (hVX hy)) (hV.2.1 hy)
    exact hV.2.2 ⟨X, hX, hXV, subset_union_right.trans h2, x, hVX, subset_union_left.trans h2⟩

/-- A sibling of `W` is a direct child of `W` on the outer side. -/
theorem Par.sibling_child {V : Wall} {u : Side} (hV : DirectChild S P t V)
    (hu : V.side u ⊆ P.side t) (hne : V.loop ≠ W.loop) :
    DirectChild S W s V ∧ V.side u ⊆ W.side s := by
  have hW := h.child.1
  have hWv := valid_of hS hW
  have hVv := valid_of hS hV.1
  have hd := P208.child_closures_disjoint hS h.occ hV h.child hu (h.inner_sub hS hp) hne
  rw [(sides hVv u).closureA, (sides hWv s.opp).closureA] at hd
  have hsub : V.side u ∪ V.loop.trace ⊆ W.side s := by
    rcases (sides hWv s).side_of (side_union_connected hVv u).isPreconnected
      (hd.mono_right subset_union_right) with h1 | h1
    · exact h1
    · obtain ⟨y, hy⟩ := (sides hVv u).connA.nonempty
      exact (hd.le_bot ⟨Or.inl hy, Or.inl (h1 (Or.inl hy))⟩).elim
  have hu' : V.side u ⊆ W.side s := subset_union_left.trans hsub
  obtain ⟨X, x, hX, hXc, hVX⟩ := exists_child hS hW (V := V) (u := u) ⟨hV.1, hne, hu'⟩
  rcases h.child_cases hS hp hXc hX.2.2 with ⟨rfl, rfl⟩ | ⟨hXP, hXs, -⟩
  · obtain ⟨y, hy⟩ := (sides hVv u).connA.nonempty
    exact ((sides (valid_of hS h.occ) t).disj.le_bot ⟨hu hy, hVX hy⟩).elim
  · obtain ⟨y, hy⟩ := (sides hVv u).connA.nonempty
    by_cases he : V.loop = X.loop
    · obtain rfl := P208.occurs_eq_of_loop_eq hS hV.1 hX.1 he
      exact ⟨hXc, hu'⟩
    · exact ((P208.child_sides_disjoint hS h.occ hV hXP hu hXs he).le_bot ⟨hy, hVX hy⟩).elim

/-- **The two carpets are the same closed set.** -/
theorem Par.carpet_eq : sideCarpet S W s = sideCarpet S P t := by
  have hW := h.child.1
  have hWv := valid_of hS hW
  have hPv := valid_of hS h.occ
  have hPu : P.side t.opp ⊆ W.side s := subset_union_left.trans (h.parent_sub hS hp)
  have hc : ∀ (X : Wall) (x : Side), X.Valid → closure (X.side x) = (X.side x.opp)ᶜ := by
    intro X x hX
    have h1 := sides hX x
    ext z
    refine ⟨fun hz hn => (h1.disj.closure_left h1.openB).le_bot ⟨hz, hn⟩, fun hn => ?_⟩
    rw [h1.closureA]
    by_cases ht : z ∈ X.loop.trace
    · exact Or.inr ht
    · exact Or.inl ((h1.union ▸ ht : z ∈ X.side x ∪ X.side x.opp).resolve_right hn)
  rw [sideCarpet_eq hS hW, sideCarpet_eq hS h.occ, hc _ _ hWv, hc _ _ hPv]
  ext z
  simp only [Set.mem_sdiff, mem_compl_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun hz => h2 ⟨P, t.opp, inn_of_child hS hW (h.parent_child hS hp) hPu, hz⟩, ?_⟩
    rintro ⟨V, u, hV, hz⟩
    obtain ⟨X, x, hX, hXc, hVX⟩ := exists_child hS h.occ hV
    by_cases he : X.loop = W.loop
    · obtain rfl := P208.occurs_eq_of_loop_eq hS hX.1 hW he
      rw [P208.inner_side_unique hPv hWv hX.2.2 (h.inner_sub hS hp)] at hVX
      exact h1 (hVX hz)
    · obtain ⟨h3, h4⟩ := h.sibling_child hS hp hXc hX.2.2 he
      exact h2 ⟨X, x, inn_of_child hS hW h3 h4, hVX hz⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun hz => h2 ⟨W, s.opp, inn_of_child hS h.occ h.child (h.inner_sub hS hp), hz⟩, ?_⟩
    rintro ⟨V, u, hV, hz⟩
    obtain ⟨X, x, hX, hXc, hVX⟩ := exists_child hS hW hV
    rcases h.child_cases hS hp hXc hX.2.2 with ⟨rfl, rfl⟩ | ⟨h3, h4, -⟩
    · exact h1 (hVX hz)
    · exact h2 ⟨X, x, inn_of_child hS h.occ h3 h4, hVX hz⟩

end par

/-- A direct parent exists as soon as some wall surrounds `W`. -/
theorem exists_par {W R : Wall} {s r : Side} (hW : Occurs S W) (hs : pole ∈ W.side s)
    (hR : Occurs S R) (hr : pole ∉ R.side r) (hsub : W.loop.trace ⊆ R.side r) :
    ∃ P t, Par S W s P t := by
  have hWv := valid_of hS hW
  have hRv := valid_of hS hR
  have hpR : pole ∈ R.side r.opp := (pole_side hRv (hp _ hR) r).resolve_left hr
  have h1 := away_sub hWv hRv (x := r.opp) (by rwa [opp_opp]) (Or.inl hpR) hs
  obtain ⟨P, v, hPi, hPc, hPs⟩ := exists_child hS hW
    ⟨hR, (trace_ne hRv hWv hsub).symm, subset_union_left.trans h1⟩
  have hPv := valid_of hS hPc.1
  have hpv : pole ∈ P.side v := hPs hpR
  have hv := hPi.2.2
  have hne := trace_ne hWv hPv hPc.2.1
  have hWP : W.loop.trace ⊆ P.side v.opp := by
    rcases (sides hPv v).side_of (trace_connected hWv).isPreconnected
      (disj_of hS hW hPc.1 hne.symm) with h | h
    · obtain ⟨x, hx⟩ := (trace_connected hWv).nonempty
      exact ((side_disj hWv s).le_bot ⟨hv (h hx), hx⟩).elim
    · exact h
  refine ⟨P, v.opp, hPc.1, ⟨hW, hWP, ?_⟩, hs, fun h => (sides hPv v).disj.le_bot ⟨hpv, h⟩⟩
  rintro ⟨X, hX, hXW, hXP, x, hWX, hXs⟩
  have hXv := valid_of hS hX
  have hpX : pole ∈ X.side x.opp := (pole_side hXv (hp X hX) x).resolve_left fun h =>
    (sides hPv v).disj.le_bot ⟨hpv, hXs h⟩
  have h2 := away_sub hWv hXv (x := x.opp) (by rwa [opp_opp]) (Or.inl hpX) (hv hpv)
  have hPX := trace_ne hPv hXv hXP
  have hPt : P.loop.trace ⊆ X.side x.opp := by
    rcases (sides hXv x).side_of (trace_connected hPv).isPreconnected
      (disj_of hS hPc.1 hX hPX.symm) with h | h
    · obtain ⟨y, hy⟩ := (trace_connected hPv).nonempty
      exact ((side_disj hPv _).le_bot ⟨hXs (h hy), hy⟩).elim
    · exact h
  exact hPc.2.2 ⟨X, hX, hPX, subset_union_right.trans h2, x.opp, hPt, subset_union_left.trans h2⟩

end CriticalFK.P1140
