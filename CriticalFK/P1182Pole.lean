import CriticalFK.P1070Reduction
import CriticalFK.P1070Geometry
import CriticalFK.P1182Geometry

/-! P1182: comparison of two systems of any parities, from sides without the pole to all
sides. A side which contains the pole is replaced by the bounded side of the next larger
wall (`Parents`), which carries the same height. Purely deterministic. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1182
open S10 P801

/-- STAR and arc exclusion for two sides which both miss the coordinate pole. -/
structure BoundedComparison (h : PlaneField) (S T : WallSystem) : Prop where
  star : ∀ W V s t, Occurs S W → Occurs T V → pole ∉ W.side s → pole ∉ V.side t →
    W.side s ⊆ V.side t → 2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| →
    ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t
  cross : ∀ W V s t, Occurs S W → Occurs T V → pole ∉ W.side s → pole ∉ V.side t →
    2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| →
    ¬ ProperBoundaryComponent (W.side s) (V.side t)

/-- Every wall is an immediate child of a bounded side of a larger wall; the height of
that side is the one on the far side of the wall. -/
def Parents (h : PlaneField) (S : WallSystem) : Prop :=
  ∀ V s, Occurs S V → pole ∈ V.side s → ∃ Y r, Occurs S Y ∧ pole ∈ Y.side r ∧
    DirectChild S Y r.opp V ∧ closure (V.side s.opp) ⊆ Y.side r.opp ∧
    realSideMean h Y r.opp = realSideMean h V s

variable {W V X Y : S10.Wall}

theorem cl (hW : W.Valid) (s : Side) : closure (W.side s) = W.side s ∪ W.loop.trace :=
  (P209.sides hW s).closureA

theorem trace_sub (hW : W.Valid) (s : Side) : W.loop.trace ⊆ closure (W.side s) :=
  (P209.sides hW s).clA

theorem opp_disj (hW : W.Valid) (s : Side) {x : ST3.Sphere} (hx : x ∈ W.side s)
    (hy : x ∈ closure (W.side s.opp)) : False := by
  rw [cl hW] at hy
  rcases hy with h | h
  · exact (P209.sides hW s).disj.le_bot ⟨hx, h⟩
  · exact (P209.sides hW s).disjA.le_bot ⟨hx, h⟩

theorem mem_or (hW : W.Valid) (s : Side) (x : ST3.Sphere) :
    x ∈ W.side s ∨ x ∈ closure (W.side s.opp) := by
  by_cases h : x ∈ W.loop.trace
  · exact Or.inr (trace_sub hW _ h)
  · have : x ∈ W.loop.traceᶜ := h
    rw [← (P209.sides hW s).union] at this
    exact this.imp id fun h => subset_closure h

theorem pole_opp (hW : W.Valid) (hp : pole ∉ W.loop.trace) {s : Side}
    (h : pole ∉ W.side s) : pole ∈ W.side s.opp := by
  have : pole ∈ W.loop.traceᶜ := hp
  rw [← (P209.sides hW s).union] at this
  exact this.resolve_left h

theorem pole_not_opp (hW : W.Valid) {s : Side} (h : pole ∈ W.side s) :
    pole ∉ W.side s.opp := fun h' => (P209.sides hW s).disj.le_bot ⟨h, h'⟩

/-- An open set which misses a side lies in the other one if it also misses the loop. -/
theorem open_sub_opp (hW : W.Valid) (s : Side) {A : Set ST3.Sphere} (hA : IsOpen A)
    (hd : Disjoint A (W.side s)) : A ⊆ W.side s.opp := by
  intro x hx
  have hc : Disjoint A (closure (W.side s)) := hd.closure_right hA
  rcases mem_or hW s.opp x with h | h
  · exact h
  · rw [P209.opp_opp] at h
    exact (hc.le_bot ⟨hx, h⟩).elim

theorem side_eq_of_loop (hX : X.Valid) (hV : V.Valid) (hpX : pole ∉ X.loop.trace)
    (hl : X.loop = V.loop) {u a : Side} (hu : pole ∉ X.side u) (ha : pole ∉ V.side a) :
    X.side u = V.side a := by
  have h1 := (P209.sides hX u.opp).compA (pole_opp hX hpX hu)
  have h2 := (P209.sides hV a.opp).compA (pole_opp hV (hl ▸ hpX) ha)
  rw [hl, h2] at h1
  have := (opp_eq hX hV h1.symm).2
  rwa [P209.opp_opp, P209.opp_opp] at this

/-- Two immediate children of one side which are different have disjoint closures. -/
theorem children_disj {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {i u a : Side}
    (hX : DirectChild S Y i X) (hV : DirectChild S Y i V) (hXi : X.side u ⊆ Y.side i)
    (hVi : V.side a ⊆ Y.side i) (hne : X.loop ≠ V.loop) :
    Disjoint (closure (X.side u)) (closure (V.side a)) := by
  have hvX := (hS.1 X hX.1).1
  have hvV := (hS.1 V hV.1).1
  have hd : Disjoint X.loop.trace V.loop.trace := hS.2.2.2 X V hX.1 hV.1 hne
  have h1 : V.loop.trace ⊆ X.side u.opp :=
    ((P209.sides hvX u).side_of (P1016.trace_connected hvV).isPreconnected hd.symm).resolve_left
      fun h => hV.2.2 ⟨X, hX.1, hne, hX.2.1, u, h, hXi⟩
  have h2 : X.loop.trace ⊆ V.side a.opp :=
    ((P209.sides hvV a).side_of (P1016.trace_connected hvX).isPreconnected hd).resolve_left
      fun h => hX.2.2 ⟨V, hV.1, hne.symm, hV.2.1, a, h, hVi⟩
  have hsX := P209.sides hvX u
  have hsV := P209.sides hvV a
  have h3 : Disjoint (X.side u) V.loop.trace :=
    disjoint_left.2 fun x hx hx' => hsX.disj.le_bot ⟨hx, h1 hx'⟩
  obtain ⟨z, hz⟩ := (P1016.trace_connected hvX).nonempty
  have h4 : X.side u ⊆ V.side a.opp := by
    refine (hsV.side_of hsX.connA.isPreconnected h3).resolve_left fun h => ?_
    refine opp_disj hvV a.opp (h2 hz) ?_
    rw [P209.opp_opp]
    exact closure_mono h (trace_sub hvX u hz)
  rw [cl hvX, disjoint_left]
  rintro x hx hx'
  refine opp_disj hvV a.opp (x := x) (hx.elim (fun h => h4 h) fun h => h2 h) ?_
  rwa [P209.opp_opp]

variable {p q : Bool} {h : PlaneField} {S T : WallSystem}

/-- Two bounded sides with a height gap are disjoint, or one lies in a child of the other. -/
theorem trichotomy (hS : ValidSystem p S) (hT : ValidSystem q T)
    (pS : ∀ W, Occurs S W → pole ∉ W.loop.trace)
    (hb : BoundedComparison h S T) (hb' : BoundedComparison h T S)
    (hW : Occurs S W) (hV : Occurs T V) {s t : Side} (hs : pole ∉ W.side s)
    (ht : pole ∉ V.side t)
    (hg : 2 * heightGap ≤ |realSideMean h W s - realSideMean h V t|) :
    (∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t) ∨
    (∃ X u, DirectChild S W s X ∧ V.side t ⊆ X.side u ∧ X.side u ⊆ W.side s) ∨
    Disjoint (W.side s) (V.side t) := by
  have hvW := (hS.1 W hW).1
  have hvV := (hT.1 V hV).1
  have hsW := P209.sides hvW s
  have hsV := P209.sides hvV t
  have hx := hb.cross W V s t hW hV hs ht hg
  rw [P1150.arc_iff hsW.openA ⟨_, P205.sideChart_spec hvV t⟩, P1016.side_frontier hvV t,
    not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at hx
  rcases hx with h0 | h0
  · have hd : Disjoint (W.side s) V.loop.trace := (disjoint_iff_inter_eq_empty.2 h0).symm
    rcases hsV.side_of hsW.connA.isPreconnected hd with h1 | h1
    · exact Or.inl (hb.star W V s t hW hV hs ht h1 hg)
    · exact Or.inr (Or.inr (hsV.disj.symm.mono_left h1))
  · have hsub : V.loop.trace ⊆ W.side s := sdiff_eq_empty.1 h0
    have hd : Disjoint (W.side s.opp) V.loop.trace :=
      disjoint_left.2 fun x hx hx' => hsW.disj.le_bot ⟨hsub hx', hx⟩
    have h1 : W.side s.opp ⊆ V.side t.opp :=
      (hsV.side_of (P209.sides hvW s).connB.isPreconnected hd).resolve_left
        fun h => ht (h (pole_opp hvW (pS W hW) hs))
    have h2 : V.side t ⊆ W.side s := by
      have := open_sub_opp hvW s.opp hsV.openA
        (disjoint_left.2 fun x hx hx' => hsV.disj.le_bot ⟨hx, h1 hx'⟩)
      rwa [P209.opp_opp] at this
    exact Or.inr (Or.inl (hb'.star V W t s hV hW ht hs h2 (by rwa [abs_sub_comm])))

section
variable (hS : ValidSystem p S) (hT : ValidSystem q T)
  (pS : ∀ W, Occurs S W → pole ∉ W.loop.trace) (pT : ∀ V, Occurs T V → pole ∉ V.loop.trace)
  (hb : BoundedComparison h S T) (hb' : BoundedComparison h T S)
  (eS : Parents h S) (eT : Parents h T)
include hS hT pS pT hb hb' eS eT

theorem star_all : P1070.QuantStar h S T := by
  intro W V s t hW hV hsub hg
  have hvW := (hS.1 W hW).1
  have hvV := (hT.1 V hV).1
  by_cases ht : pole ∈ V.side t
  swap
  · exact hb.star W V s t hW hV (fun h => ht (hsub h)) ht hsub hg
  obtain ⟨Y, r, hY, hr, hYV, hcl, hm⟩ := eT V t hV ht
  have hvY := (hT.1 Y hY).1
  -- the outer side of the parent lies in the side of `V`
  have hout : closure (Y.side r) ⊆ V.side t := by
    intro x hx
    refine (mem_or hvV t x).resolve_right fun h' => ?_
    refine opp_disj hvY r.opp (hcl h') ?_
    rwa [P209.opp_opp]
  have fin : Disjoint (W.side s) (Y.side r.opp) →
      ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t := by
    intro hd
    have := open_sub_opp hvY r.opp (P209.side_open hvW s) hd
    rw [P209.opp_opp] at this
    exact P1080.directChild_of_closure hT hV hY t r hout this
  obtain ⟨w, hw⟩ := (P209.sides hvW s).connA.nonempty
  obtain ⟨v, hv⟩ := (P209.sides hvV t).connB.nonempty
  by_cases hs : pole ∈ W.side s
  · obtain ⟨Z, k, hZ, hk, hZW, hcl', hm'⟩ := eS W s hW hs
    have hvZ := (hS.1 Z hZ).1
    have hVW : V.side t.opp ⊆ W.side s.opp :=
      open_sub_opp hvW s (P209.side_open hvV _)
        (disjoint_left.2 fun x hx hx' => (P209.sides hvV t).disj.le_bot ⟨hsub hx', hx⟩)
    rcases trichotomy hS hT pS hb hb' hZ hY (pole_not_opp hvZ hk) (pole_not_opp hvY hr)
      (by rwa [hm, hm']) with ⟨X, u, hX, h1, h2⟩ | ⟨X, u, hX, h1, h2⟩ | hd
    · exfalso
      have hvX := (hT.1 X hX.1).1
      have hin : closure (W.side s.opp) ⊆ X.side u := hcl'.trans h1
      by_cases hl : X.loop = V.loop
      · have he := side_eq_of_loop hvX hvV (pT X hX.1) hl
          (fun h => pole_not_opp hvY hr (h2 h)) (pole_not_opp hvV ht)
        obtain ⟨z, hz⟩ := (P1016.trace_connected hvW).nonempty
        exact (P209.sides hvW s.opp).disjA.le_bot
          ⟨hVW (he ▸ hin (trace_sub hvW _ hz)), hz⟩
      · exact (children_disj hT hX hYV h2 (subset_closure.trans hcl) hl).le_bot
          ⟨subset_closure (hin (subset_closure (hVW hv))), subset_closure hv⟩
    · have hvX := (hS.1 X hX.1).1
      have hvu : v ∈ X.side u := h1 (hcl (subset_closure hv))
      have hl : X.loop = W.loop := by
        by_contra hl
        exact (children_disj hS hX hZW h2 (subset_closure.trans hcl') hl).le_bot
          ⟨subset_closure hvu, subset_closure (hVW hv)⟩
      have he := side_eq_of_loop hvX hvW (pS X hX.1) hl
        (fun h => pole_not_opp hvZ hk (h2 h)) (pole_not_opp hvW hs)
      exact fin (disjoint_left.2 fun x hx hx' =>
        (P209.sides hvW s).disj.le_bot ⟨hx, he ▸ h1 hx'⟩)
    · exact (hd.le_bot ⟨hcl' (subset_closure (hVW hv)), hcl (subset_closure hv)⟩).elim
  · rcases trichotomy hS hT pS hb hb' hW hY hs (pole_not_opp hvY hr) (by rwa [hm])
      with ⟨X, u, hX, h1, h2⟩ | ⟨X, u, hX, h1, h2⟩ | hd
    · have hvX := (hT.1 X hX.1).1
      have hl : X.loop ≠ V.loop := fun hl => by
        have he := side_eq_of_loop hvX hvV (pT X hX.1) hl
          (fun h => pole_not_opp hvY hr (h2 h)) (pole_not_opp hvV ht)
        exact (P209.sides hvV t).disj.le_bot ⟨hsub hw, he ▸ h1 hw⟩
      have hd := children_disj hT hX hYV h2 (subset_closure.trans hcl) hl
      refine P1080.directChild_of_closure hT hV hX.1 t u (fun x hx => ?_) h1
      exact (mem_or hvV t x).resolve_right fun h' => hd.le_bot ⟨hx, h'⟩
    · exact ((P209.sides hvV t).disj.le_bot
        ⟨hsub (h2 (h1 (hcl (subset_closure hv)))), hv⟩).elim
    · exact fin hd

theorem cross_all : P1014.PairCrosscut h S T := by
  intro W V s t hW hV hg
  have hvW := (hS.1 W hW).1
  have hvV := (hT.1 V hV).1
  have hsW := P209.sides hvW s
  have hsV := P209.sides hvV t
  by_cases hs : pole ∈ W.side s <;> by_cases ht : pole ∈ V.side t
  on_goal 4 => exact hb.cross W V s t hW hV hs ht hg
  all_goals
    rw [P1150.arc_iff hsW.openA ⟨_, P205.sideChart_spec hvV t⟩, P1016.side_frontier hvV t]
    rintro ⟨⟨x, hxV, hxW⟩, y, hyV, hyW⟩
    have hy : y ∈ closure (W.side s.opp) := (mem_or hvW s y).resolve_left hyW
  · obtain ⟨Z, k, hZ, hk, hZW, hcl', hm'⟩ := eS W s hW hs
    obtain ⟨Y, r, hY, hr, hYV, hcl, hm⟩ := eT V t hV ht
    have hvZ := (hS.1 Z hZ).1
    have hvY := (hT.1 Y hY).1
    have hVY := (trace_sub hvV t.opp).trans hcl
    rcases trichotomy hS hT pS hb hb' hZ hY (pole_not_opp hvZ hk) (pole_not_opp hvY hr)
      (by rwa [hm, hm']) with ⟨X, u, hX, h1, h2⟩ | ⟨X, u, hX, h1, h2⟩ | hd
    · have hvX := (hT.1 X hX.1).1
      have hyX := h1 (hcl' hy)
      by_cases hl : X.loop = V.loop
      · exact (P209.sides hvX u).disjA.le_bot ⟨hyX, hl ▸ hyV⟩
      · exact (children_disj hT hX hYV h2 (subset_closure.trans hcl) hl).le_bot
          ⟨subset_closure hyX, trace_sub hvV _ hyV⟩
    · have hvX := (hS.1 X hX.1).1
      by_cases hl : X.loop = W.loop
      · have he := side_eq_of_loop hvX hvW (pS X hX.1) hl
          (fun h => pole_not_opp hvZ hk (h2 h)) (pole_not_opp hvW hs)
        exact hsW.disj.le_bot ⟨hxW, he ▸ h1 (hVY hxV)⟩
      · exact (children_disj hS hX hZW h2 (subset_closure.trans hcl') hl).le_bot
          ⟨subset_closure (h1 (hVY hyV)), hy⟩
    · exact hd.le_bot ⟨hcl' hy, hVY hyV⟩
  · obtain ⟨Z, k, hZ, hk, hZW, hcl', hm'⟩ := eS W s hW hs
    have hvZ := (hS.1 Z hZ).1
    rcases trichotomy hS hT pS hb hb' hZ hV (pole_not_opp hvZ hk) ht
      (by rwa [hm']) with ⟨X, u, hX, h1, h2⟩ | ⟨X, u, hX, h1, h2⟩ | hd
    · exact hsV.disjA.le_bot ⟨h2 (h1 (hcl' hy)), hyV⟩
    · have hvX := (hS.1 X hX.1).1
      by_cases hl : X.loop = W.loop
      · have he := side_eq_of_loop hvX hvW (pS X hX.1) hl
          (fun h => pole_not_opp hvZ hk (h2 h)) (pole_not_opp hvW hs)
        exact opp_disj hvW s hxW (he ▸ closure_mono h1 (trace_sub hvV t hxV))
      · exact (children_disj hS hX hZW h2 (subset_closure.trans hcl') hl).le_bot
          ⟨closure_mono h1 (trace_sub hvV t hyV), hy⟩
    · exact (hd.closure_right (P209.side_open hvZ _)).le_bot ⟨hcl' hy, trace_sub hvV t hyV⟩
  · obtain ⟨Y, r, hY, hr, hYV, hcl, hm⟩ := eT V t hV ht
    have hvY := (hT.1 Y hY).1
    have hVY := (trace_sub hvV t.opp).trans hcl
    rcases trichotomy hS hT pS hb hb' hW hY hs (pole_not_opp hvY hr) (by rwa [hm])
      with ⟨X, u, hX, h1, h2⟩ | ⟨X, u, hX, h1, h2⟩ | hd
    · have hvX := (hT.1 X hX.1).1
      by_cases hl : X.loop = V.loop
      · exact (P209.sides hvX u).disjA.le_bot ⟨h1 hxW, hl ▸ hxV⟩
      · exact (children_disj hT hX hYV h2 (subset_closure.trans hcl) hl).le_bot
          ⟨subset_closure (h1 hxW), trace_sub hvV _ hxV⟩
    · exact hyW (h2 (h1 (hVY hyV)))
    · exact hd.le_bot ⟨hxW, hVY hxV⟩

end
end CriticalFK.P1182
