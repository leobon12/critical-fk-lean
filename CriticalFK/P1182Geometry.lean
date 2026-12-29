import CriticalFK.P1081Plan
import CriticalFK.P1080Geometry
import CriticalFK.P1150Arc
import CriticalFK.P1016Geometry

/-! P1182: two systems of the same field which satisfy STAR in both directions have no
proper boundary component at all. STAR gives a common cell away from the two loops
(`P1082.Gap3_of`); on its other side both systems realize the canonical tree of ONE
field, so the second loop is also a loop of the first system. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801 P1081

/-- What the Palm clauses give for every wall of one sample. -/
structure Good (p : Bool) (J : AuxiliaryField) (S : WallSystem) : Prop where
  valid : ValidSystem p S
  lift : ∀ W, Occurs S W → LiftAtWall J W (liftAtWall J W)
  tree : ∀ W, Occurs S W → ∀ s, ∃ D : JordanHierarchy,
    SideTree (liftAtWall J W) S W s D ∧
    RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) (liftAtWall J W))) D

theorem opp_eq {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) {u v : Side}
    (h : W.side u = V.side v) :
    W.loop.trace = V.loop.trace ∧ W.side u.opp = V.side v.opp := by
  have ht : W.loop.trace = V.loop.trace := by
    rw [← P1016.side_frontier hW u, h, P1016.side_frontier hV v]
  refine ⟨ht, ?_⟩
  have key : ∀ {X : S10.Wall} (_ : X.Valid) (s : Side),
      X.side s.opp = (X.side s ∪ X.loop.trace)ᶜ := by
    intro X hX s
    have hs := P209.sides hX s
    ext x
    constructor
    · rintro hx (h1 | h1)
      · exact hs.disj.le_bot ⟨h1, hx⟩
      · exact hs.symm.disjA.le_bot ⟨hx, h1⟩
    · intro hx
      have : x ∈ X.loop.traceᶜ := fun h1 => hx (Or.inr h1)
      rw [← hs.union] at this
      exact this.resolve_left fun h1 => hx (Or.inl h1)
  rw [key hW, key hV, h, ht]

/-- A common side carries one lift and one boundary value for both systems. -/
theorem common_lift {p : Bool} {J : AuxiliaryField} {S T : WallSystem}
    (gS : Good p J S) (gT : Good p J T) {X Y : S10.Wall} (hX : Occurs S X)
    (hY : Occurs T Y) {u v : Side} (h : X.side u = Y.side v)
    (h' : X.side u.opp = Y.side v.opp) :
    liftAtWall J X = liftAtWall J Y ∧ X.datum u.opp = Y.datum v.opp := by
  obtain ⟨hvX, -, hX0, hX4⟩ := gS.valid.1 X hX
  obtain ⟨-, -, hY0, hY4⟩ := gT.valid.1 Y hY
  obtain ⟨hl, ht⟩ := gS.lift X hX
  obtain ⟨hl', ht'⟩ := gT.lift Y hY
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 (hl.trans hl'.symm)
  have key : ∀ a b : Side, X.side a = Y.side b →
      Y.datum b = X.datum a + (j : ℝ) * commonPeriod := by
    intro a b hab
    have hc : sideChart X a = sideChart Y b := by simp only [sideChart, hab]
    have h1 := P205.trace_shift (P205.sideChart_spec hvX a).1 (ht a) ((j : ℝ) * commonPeriod)
    have h2 := ht' b
    rw [hj, ← hc] at h2
    exact P205.trace_unique h2 h1
  have e1 := key _ _ h
  have e2 := key _ _ h'
  have hsum : ∀ (Z : S10.Wall) (s : Side),
      Z.datum s + Z.datum s.opp = 2 * (Z.level * heightGap) := by
    intro Z s
    cases s <;> simp [Wall.datum, sideHeight, integerHeight, Side.sign, Side.opp] <;> ring
  have hg := heightGap_pos
  have hlev : (Y.level : ℝ) = X.level + 4 * j := by
    have := hsum X u
    have := hsum Y v
    have : heightGap * ((Y.level : ℝ) - (X.level + 4 * j)) = 0 := by
      unfold commonPeriod at e1 e2
      linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hg.ne'
    · linarith
  have hlev' : Y.level = X.level + 4 * j := by exact_mod_cast hlev
  have hj0 : j = 0 := by omega
  subst hj0
  refine ⟨?_, by simpa using e2.symm⟩
  rw [hj]
  apply Lib.N25_2.fld_ext
  intro φ
  simp [Lib.N25_2Pin.shift_apply]

/-- Two good systems with small common cells: a loop of the second one is a loop of the first. -/
theorem loop_common {p : Bool} {J : AuxiliaryField} {S T : WallSystem}
    (gS : Good p J S) (gT : Good p J T) {X Y V : S10.Wall} (hX : Occurs S X)
    (hY : Occurs T Y) {u v : Side} (h : X.side u = Y.side v) (hV : Occurs T V)
    (hd : V.loop.trace ⊆ Y.side v.opp) :
    ∃ V', Occurs S V' ∧ V'.loop.trace = V.loop.trace := by
  have hvX := (gS.valid.1 X hX).1
  have hvY := (gT.valid.1 Y hY).1
  have hvV := (gT.valid.1 V hV).1
  obtain ⟨-, h'⟩ := opp_eq hvX hvY h
  obtain ⟨hl, hc⟩ := common_lift gS gT hX hY h h'
  obtain ⟨D, hD, hr⟩ := gS.tree X hX u.opp
  obtain ⟨D', hD', hr'⟩ := gT.tree Y hY v.opp
  have hw : sideWindow X u.opp = sideWindow Y v.opp := by simp only [sideWindow, h']
  rw [hl, hc, hw] at hr
  obtain ⟨a, t, ha, haD', hdom⟩ := hD'.2.2.2 V hV hd
  have haT := (hr'.1 a).1 haD'
  have haD := (hr.1 a).2 haT
  obtain ⟨V', t', hV', hdom', -⟩ := hD.2.2.1 a ha haD
  have hvV' := (gS.valid.1 V' hV').1
  have he : pt ⁻¹' V'.side t' = pt ⁻¹' V.side t := by
    rw [hdom', hdom, ← hr.2.1 a haD, ← hr'.2.1 a haD']
  have hs : V'.side t' = V.side t :=
    ((P1080.side_subset_iff_plane hvV' hvV t' t).2 he.subset).antisymm
      ((P1080.side_subset_iff_plane hvV hvV' t t').2 he.superset)
  exact ⟨V', hV', (opp_eq hvV' hvV hs).1⟩

theorem no_component {p : Bool} {J : AuxiliaryField} {S T : WallSystem}
    (gS : Good p J S) (gT : Good p J T) (hc : SmallCommonCells univ S T)
    {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs T V) (s t : Side) :
    ¬ ProperBoundaryComponent (W.side s) (V.side t) := by
  have hvW := (gS.valid.1 W hW).1
  have hvV := (gT.valid.1 V hV).1
  have hsW := P209.sides hvW s
  rw [P1150.arc_iff hsW.openA ⟨_, P205.sideChart_spec hvV t⟩, P1016.side_frontier hvV t]
  rintro ⟨⟨x, hxV, hxW⟩, y, hyV, hyW⟩
  have hdense : ∀ {X : S10.Wall}, X.Valid → Dense X.loop.traceᶜ := by
    intro X hX
    have hs := P209.sides hX .left
    rw [← interior_eq_empty_iff_dense_compl, ← hs.frontierA, ← frontier_compl]
    exact interior_frontier hs.openA.isClosed_compl
  have hoW : IsOpen W.loop.traceᶜ := (P209.isClosed_trace W.loop).isOpen_compl
  have hoV : IsOpen V.loop.traceᶜ := (P209.isClosed_trace V.loop).isOpen_compl
  have hNo := hoW.inter hoV
  obtain ⟨Z, -, hZ, hcell⟩ := hc
  obtain ⟨z, hzN, hzZ⟩ := hZ.inter_open_nonempty _ hNo
    ((hdense hvW).inter_of_isOpen_left (hdense hvV) hoW).nonempty
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hNo z hzN
  obtain ⟨X, Y, u, v, hX, hY, he, -, hsub⟩ := hcell z ⟨hzZ, mem_univ _⟩ (ε / 2) (half_pos hε)
  have hvX := (gS.valid.1 X hX).1
  have hvY := (gT.valid.1 Y hY).1
  have hcl : closure (Y.side v) ⊆ W.loop.traceᶜ ∩ V.loop.traceᶜ := by
    rw [← he]
    refine ((closure_mono (hsub.trans inter_subset_left)).trans
      Metric.closure_ball_subset_closedBall).trans
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hb)
  have hsY := P209.sides hvY v
  have hd : V.loop.trace ⊆ Y.side v.opp := by
    intro q hq
    have hn : q ∉ closure (Y.side v) := fun h => (hcl h).2 hq
    rw [hsY.closureA] at hn
    have : q ∈ Y.loop.traceᶜ := fun h => hn (Or.inr h)
    rw [← hsY.union] at this
    exact this.resolve_left fun h => hn (Or.inl h)
  obtain ⟨V', hV', htr⟩ := loop_common gS gT hX hY he hV hd
  by_cases hl : W.loop = V'.loop
  · rw [← htr, ← hl] at hxV
    exact hsW.disjA.le_bot ⟨hxW, hxV⟩
  · have hdis := gS.valid.2.2.2 W V' hW hV' hl
    rw [htr] at hdis
    rcases hsW.side_of (P1016.trace_connected hvV).isPreconnected hdis.symm with h | h
    · exact hyW (h hyV)
    · exact hsW.disj.le_bot ⟨hxW, h hxV⟩

end CriticalFK.P1182
