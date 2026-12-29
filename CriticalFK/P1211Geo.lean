import CriticalFK.P1065Defs
import CriticalFK.P1183Geo
import CriticalFK.P1070Local
import CriticalFK.P1132Geom
import CriticalFK.P724Chart
import IGBlueprint.Lib.N11_4TgkLog

/-! P1211, 4: the open cells of the first layer on a side, and the same cells in the
bounded chart, where the image of the pole is filled in when it lies in a cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1065 P1183 P209 IGBlueprint.Lib IGBlueprint.Lib.SphereTopology

/-- A point of the sphere is not isolated. -/
theorem ne_of_open {O : Set ST3.Sphere} (hO : IsOpen O) (hne : O.Nonempty) (x : ST3.Sphere) :
    ∃ y ∈ O, y ≠ x := by
  by_cases hx : x ∈ O
  · have h : (O ∩ {x}ᶜ) ∈ 𝓝[≠] x :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hx)) self_mem_nhdsWithin
    obtain ⟨y, hy, hyx⟩ := (inferInstance : (𝓝[≠] x).NeBot).nonempty_of_mem h
    exact ⟨y, hy, hyx⟩
  · obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, fun h => hx (h ▸ hy)⟩

/-- The sides of a valid wall are regular open: a punctured neighbourhood is enough. -/
theorem side_regular {X : S10.Wall} (hX : X.Valid) (u : Side) {x : ST3.Sphere} {O : Set ST3.Sphere}
    (hO : IsOpen O) (hx : x ∈ O) (h : O \ {x} ⊆ X.side u) : x ∈ X.side u := by
  have hs := sides hX u
  by_contra hn
  have hx2 : x ∈ closure (X.side u.opp) := by
    by_cases ht : x ∈ X.loop.trace
    · exact hs.clB ht
    · have : x ∈ X.side u ∪ X.side u.opp := hs.union ▸ ht
      exact subset_closure (this.resolve_left hn)
  have h1 : (O ∩ X.side u.opp).Nonempty := mem_closure_iff.1 hx2 O hO hx
  obtain ⟨y, hy, hyx⟩ := ne_of_open (hO.inter hs.openB) h1 x
  exact hs.disj.le_bot ⟨h ⟨hy.1, hyx⟩, hy.2⟩

/-- All cells. -/
def region (S : WallSystem) (W : S10.Wall) (s : Side) : Set ST3.Sphere :=
  {z | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u}

theorem region_open {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (W : S10.Wall) (s : Side) :
    IsOpen (region S W s) := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨n, X, u, h, hz⟩ => ?_
  have hX := (hS.1 X ⟨n, h.1⟩).1
  exact mem_of_superset ((sides hX u).openA.mem_nhds hz) fun y hy => ⟨n, X, u, h, hy⟩

theorem region_sub {S : WallSystem} {W : S10.Wall} {s : Side} : region S W s ⊆ W.side s :=
  fun _ ⟨_, _, _, h, hz⟩ => h.2.2 hz

theorem points_child {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (W : S10.Wall) (s : Side) :
    points (childWindow S W s) = pt ⁻¹' region S W s :=
  ((region_open hS W s).preimage OnePoint.continuous_coe).interior_eq

/-- Two cells which meet are the same cell. -/
theorem child_unique {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) {s : Side} {n m : ℕ} {X Y : S10.Wall} {u v : Side}
    (hX : ChildAt S W s n X u) (hY : ChildAt S W s m Y v) {z : ST3.Sphere} (h1 : z ∈ X.side u)
    (h2 : z ∈ Y.side v) : X = Y ∧ u = v ∧ n = m := by
  have hWv := (hS.1 W hW).1
  have hXv := (hS.1 X ⟨n, hX.1⟩).1
  have hYv := (hS.1 Y ⟨m, hY.1⟩).1
  obtain ⟨b, hb⟩ := (P202.trace_connected hWv).nonempty
  have hbs : b ∉ W.side s := fun h => by
    have : b ∈ W.loop.traceᶜ := (sides hWv s).union ▸ Or.inl h
    exact this hb
  have hbX : b ∉ X.side u := fun h => hbs (hX.2.2 h)
  have hbY : b ∉ Y.side v := fun h => hbs (hY.2.2 h)
  have strict : ∀ {X Y : S10.Wall} {u v : Side} {n m : ℕ}, ChildAt S W s n X u →
      ChildAt S W s m Y v → X.Valid → Y.Valid → Disjoint X.loop.trace Y.loop.trace →
      ¬ X.side u ⊆ Y.side v := by
    intro X Y u v n m hX hY hXv hYv hd hsub
    refine hX.2.1.2.2 ⟨Y, ⟨m, hY.1⟩, fun he => ?_, hY.2.1.2.1, v, ?_, hY.2.2⟩
    · rw [he] at hd
      exact (P202.trace_connected hXv).nonempty.ne_empty (disjoint_self.1 hd)
    · intro t ht
      have h3 : t ∈ closure (Y.side v) := closure_mono hsub ((sides hXv u).clA ht)
      have h4 : t ∉ Y.side v.opp := fun h =>
        ((sides hYv v).disj.closure_left (sides hYv v).openB).le_bot ⟨h3, h⟩
      have h5 : t ∈ Y.side v ∪ Y.side v.opp := by
        rw [(sides hYv v).union]; exact fun h => hd.le_bot ⟨ht, h⟩
      exact h5.resolve_right h4
  have hloop : X.loop = Y.loop := by
    by_contra hne
    have hd := hS.2.2.2 X Y ⟨n, hX.1⟩ ⟨m, hY.1⟩ hne
    rcases P1070.nested_of_common hXv hYv hd h1 h2 hbX hbY with h | h
    · exact strict hX hY hXv hYv hd h
    · exact strict hY hX hYv hXv hd.symm h
  have hnm := hS.2.1 n m X Y hX.1 hY.1 hloop
  subst hnm
  have hXY : X = Y := Option.some.inj (hX.1.symm.trans hY.1)
  subst hXY
  refine ⟨rfl, ?_, rfl⟩
  by_contra huv
  have hv : v = u.opp := by cases u <;> cases v <;> first | rfl | exact absurd rfl huv
  subst hv
  exact (sides hXv u).disj.le_bot ⟨h1, h2⟩

/-- A connected set of cells is in one cell. -/
theorem in_one {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : S10.Wall}
    (hW : Occurs S W) {s : Side} {C : Set ST3.Sphere} (hC : IsPreconnected C) (hne : C.Nonempty)
    (h : C ⊆ region S W s) : ∃ n X u, ChildAt S W s n X u ∧ C ⊆ X.side u := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨n, X, u, hX, hzX⟩ := h hz
  refine ⟨n, X, u, hX, ?_⟩
  have ho := (sides (hS.1 X ⟨n, hX.1⟩).1 u).openA
  let R : Set ST3.Sphere := {y | ∃ m Y v, ChildAt S W s m Y v ∧ ¬ (Y = X ∧ v = u) ∧ y ∈ Y.side v}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun y ⟨m, Y, v, hY, hn, hy⟩ =>
    mem_of_superset ((sides (hS.1 Y ⟨m, hY.1⟩).1 v).openA.mem_nhds hy)
      fun w hw => ⟨m, Y, v, hY, hn, hw⟩
  refine hC.subset_left_of_subset_union ho hR ?_ ?_ ⟨z, hz, hzX⟩
  · refine disjoint_left.2 fun y h1 ⟨m, Y, v, hY, hn, h2⟩ => hn ?_
    obtain ⟨e1, e2, -⟩ := child_unique hS hW hX hY h1 h2
    exact ⟨e1.symm, e2.symm⟩
  · intro y hy
    obtain ⟨m, Y, v, hY, hyY⟩ := h hy
    by_cases hn : Y = X ∧ v = u
    · left; rw [← hn.1, ← hn.2]; exact hyY
    · exact Or.inr ⟨m, Y, v, hY, hn, hyY⟩

/-- A connected open set stays connected without the pole. -/
theorem minus_pole {O : Set ST3.Sphere} (hO : IsOpen O) (hc : IsPreconnected O) :
    IsPreconnected (O \ {pole}) := by
  have h1 := N11_4Tgk.open_punct ((toPole 0).isOpenMap O hO)
    (hc.image _ (toPole 0).continuous.continuousOn) 0
  have h2 := h1.image _ (toPole 0).symm.continuous.continuousOn
  convert h2 using 1
  have e : ({pt 0} : Set ST3.Sphere) = toPole 0 '' {pole} := by
    rw [image_singleton]; rfl
  rw [e, ← image_sdiff (toPole 0).injective, ← image_comp]
  simp

/-- **One child contains the other side**, as soon as its finite points are in cells. -/
theorem star_of_window {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W V : S10.Wall}
    (hW : Occurs S W) (hV : V.Valid) {s t : Side}
    (h : sideWindow V t ≤ childWindow S W s) :
    ∃ X u, DirectChild S W s X ∧ V.side t ⊆ X.side u ∧ X.side u ⊆ W.side s := by
  have h1 : V.side t \ {pole} ⊆ region S W s := by
    rintro x ⟨hx, hp⟩
    cases x using OnePoint.rec with
    | infty => exact (hp rfl).elim
    | coe w =>
      have h2 : w ∈ points (sideWindow V t) := by rw [P206.points_side]; exact hx
      have h3 : w ∈ points (childWindow S W s) := h h2
      rw [points_child hS] at h3
      exact h3
  have hne : (V.side t \ {pole}).Nonempty := by
    obtain ⟨y, hy, hyp⟩ := ne_of_open (sides hV t).openA (sides hV t).connA.nonempty pole
    exact ⟨y, hy, hyp⟩
  obtain ⟨n, X, u, hX, hsub⟩ := in_one hS hW (minus_pole (sides hV t).openA (sides hV t).connA.isPreconnected) hne h1
  refine ⟨X, u, hX.2.1, fun x hx => ?_, hX.2.2⟩
  by_cases hp : x = pole
  · subst hp
    exact side_regular (hS.1 X ⟨n, hX.1⟩).1 u (sides hV t).openA hx hsub
  · exact hsub ⟨hx, hp⟩

end CriticalFK.P1211
