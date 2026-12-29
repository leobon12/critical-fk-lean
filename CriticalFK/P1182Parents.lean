import CriticalFK.P1182Plan
import CriticalFK.P1089
import CriticalFK.P1139Topo

/-! P1182: the third piece of the short plan, `P1182.Gap3`: no wall meets the pole, and every
wall is an immediate child of the bounded side of a larger wall, with the right height. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801

/-- The geometric part, in a form which passes to the same system in another order. -/
def PoleNested (S : WallSystem) : Prop :=
  (∀ W, Occurs S W → pole ∉ W.loop.trace) ∧
  ∀ W, Occurs S W → ∀ s, pole ∈ W.side s → ∃ Y r, Occurs S Y ∧ Y.loop ≠ W.loop ∧
    Y.side r ⊆ W.side s ∧ pole ∈ Y.side r

theorem poleNested_sameSystem {S T : WallSystem} (he : SameSystem S T) (h : PoleNested S) :
    PoleNested T := by
  constructor
  · intro V hV
    obtain ⟨W, hW, hw⟩ := he.2 V hV
    rw [← hw.1]
    exact h.1 W hW
  · intro V hV s hs
    obtain ⟨W, hW, hw⟩ := he.2 V hV
    rw [← P208.sameWall_side hw s] at hs ⊢
    obtain ⟨Y, r, hY, hne, h1, h2⟩ := h.2 W hW s hs
    obtain ⟨Z, hZ, hz⟩ := he.1 Y hY
    refine ⟨Z, r, hZ, ?_, ?_, ?_⟩
    · rw [← hz.1, ← hw.1]; exact hne
    · rw [← P208.sameWall_side hz r]; exact h1
    · rw [← P208.sameWall_side hz r]; exact h2

/-- A carpet with a bounded planar trace leaves the pole in one hole. -/
theorem pole_hole {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace) {W : S10.Wall} (hW : Occurs S W) {s : Side}
    (hs : pole ∈ W.side s) {A : Set ℂ} (hA : pt '' A = sideCarpet S W s \ {pole})
    (hb : Bornology.IsBounded A) : ∃ Y r, Occurs S Y ∧ Y.loop ≠ W.loop ∧
      Y.side r ⊆ W.side s ∧ pole ∈ Y.side r := by
  have hWv := P202.valid_of hS hW
  obtain ⟨r, hr⟩ := hb.subset_closedBall 0
  have hK : IsClosed (pt '' closedBall (0 : ℂ) r) :=
    ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  have hpK : pole ∉ pt '' closedBall (0 : ℂ) r := by
    rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz
  obtain ⟨N, hN, hNo, hpN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    inferInstance pole _ (((P209.sides hWv s).openA.inter hK.isOpen_compl).mem_nhds ⟨hs, hpK⟩)
  have hoff : ∀ x ∈ N, x ≠ pole → x ∉ sideCarpet S W s := by
    intro x hx hxp hc
    obtain ⟨z, hz, rfl⟩ : x ∈ pt '' A := hA ▸ ⟨hc, hxp⟩
    exact (hN hx).2 (mem_image_of_mem _ (hr hz))
  obtain ⟨n, hn⟩ := P209.exists_rp hNo hNc.nonempty
  have hhol : P209.rp n ∈ P209.hol S W s := by
    by_contra h
    refine hoff _ hn (OnePoint.coe_ne_infty _) ?_
    rw [P209.sideCarpet_eq hS hW]
    exact ⟨subset_closure (hN hn).1, h⟩
  obtain ⟨Y, w, hY, hnY⟩ := hhol
  obtain ⟨X, v, hX, hXc, hYX⟩ := P209.exists_child hS hW hY
  have hdis : Disjoint N X.loop.trace := disjoint_left.2 fun x hx ht =>
    hoff x hx (fun e => hp X hX.1 (e ▸ ht)) (P202.trace_sub_sideCarpet hS hXc ht)
  refine ⟨X, v, hX.1, hX.2.1, hX.2.2, ?_⟩
  rcases (P209.sides (P202.valid_of hS hX.1) v).side_of hNc.isPreconnected hdis with h | h
  · exact h hpN
  · exact ((P209.sides (P202.valid_of hS hX.1) v).disj.le_bot ⟨hYX hnY, h hn⟩).elim

/-- A direct child has a one-letter address. -/
theorem direct_address {p : Bool} {h : PlaneField} {S : WallSystem} (hS : ValidSystem p S)
    {W P : S10.Wall} (hW : Occurs S W) {s v : Side} {D : JordanHierarchy}
    (hD : SideTree h S W s D) (hP : DirectChild S W s P) (hv : P.side v ⊆ W.side s) :
    ∃ i, D.tree.active [i] ∧ P.side v = D.tree.domain [i] := by
  obtain ⟨a, ha, haa, he, -⟩ := P1087.wall_node hS hW hD hP.1 hP.2.1 hv
  obtain ⟨i, b, rfl⟩ := List.exists_cons_of_ne_nil ha
  by_cases hb : b = []
  · subst hb; exact ⟨i, haa, he⟩
  exfalso
  obtain ⟨Z, u, hZ, hZe, -, -, hZt, hZs⟩ :=
    P1087.node_wall hS hD hb (D.tree.parent_active i b haa)
  have hPv := P202.valid_of hS hP.1
  have hsub : P.loop.trace ⊆ Z.side u := by
    rw [hZe]
    refine (P209.sides hPv v).clA.trans ?_
    rw [he]
    exact D.tree.child_closure i b haa
  exact hP.2.2 ⟨Z, hZ, (P1139.trace_ne (P202.valid_of hS hZ) hPv hsub).symm, hZt, u, hsub, hZs⟩

theorem parents_of {p : Bool} {h : PlaneField} {S : WallSystem} (hS : ValidSystem p S)
    (hH : SphericalHierarchy h S) (hn : PoleNested S) : Parents h S := by
  intro W s hW hs
  have hWv := P202.valid_of hS hW
  obtain ⟨Y₀, r₀, hY₀, hne, hsub, hpY₀⟩ := hn.2 W hW s hs
  obtain ⟨P, v, hPi, hPc, hPs⟩ := P209.exists_child hS hW ⟨hY₀, hne, hsub⟩
  have hPv := P202.valid_of hS hPi.1
  have hpP : pole ∈ P.side v := hPs hpY₀
  have hc := P1139.child_is_parent hS hn.1 hW hPc hPi.2.2 hpP
  obtain ⟨D, hD, -⟩ := hH.2 W hW s
  obtain ⟨i, hi, he⟩ := direct_address hS hW hD hPc hPi.2.2
  refine ⟨P, v, hPi.1, hpP, hc, ?_, ?_⟩
  · have hd : Disjoint (W.side s.opp) P.loop.trace :=
      ((P209.sides hWv s).disj.mono_left hPc.2.1).symm
    have h1 : W.side s.opp ⊆ P.side v.opp := by
      refine ((P209.sides hPv v).side_of (P209.sides hWv s).connB.isPreconnected hd).resolve_left
        fun h => ?_
      obtain ⟨x, hx⟩ := (P209.sides hWv s).connB.nonempty
      exact (P209.sides hWv s).disj.le_bot ⟨hPi.2.2 (h hx), hx⟩
    rw [cl hWv]
    exact union_subset h1 hc.2.1
  · rw [P1089.outer_deep hS hH hW hD hi hPi.1 he, hD.2.1]

/-- Every full preliminary Gibbs law has the geometric part. -/
theorem ae_poleNested (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hG : FullSphereGibbs Q) : ∀ᵐ x ∂Q, PoleNested x.2 := by
  obtain ⟨hH, L, hm, he, -⟩ := hG
  have hb := P1113.Gap2_of hF p Q hQ L hm he (P1112.Gap1_of p Q hQ L hm he)
  have hp := P1013.ae_wallCampbell_iff.1
    (P1075.no_pole_of_neighbour hQ (P1089.has_neighbour hQ hH) hb)
  have hc := P1013.ae_wallCampbell_iff.1 hQ.2.2.2.2.2.2.2.2.1
  filter_upwards [hQ.2.2.1, hp, hc, P1013.ae_wallCampbell_iff.1 (hb .left),
    P1013.ae_wallCampbell_iff.1 (hb .right)] with x hv hp hc hl hr
  refine ⟨hp, fun W hW s hs => pole_hole hv.1 hp hW hs (hc W hW s) ?_⟩
  cases s
  exacts [hl W hW (hp W hW), hr W hW (hp W hW)]

theorem Gap3_of : Gap3 := by
  intro hF hb hh hg p
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hs : ∀ᵐ x ∂preliminaryLaw p, PoleNested (walls p x.1) := by
    filter_upwards [ae_poleNested hF (hb p).1 (hg p _ (hb p).1), (hh p).1.2.1] with x hx he
    exact poleNested_sameSystem he hx
  have hn : ∀ᵐ J ∂auxiliaryLaw, PoleNested (walls p J) := by
    rw [← (hb p).1.2.1]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hs
  filter_upwards [hn, (hh p).1.2.2, P1017.selected_hierarchy_rep hb hh hg p] with J h1 h2 h3
  exact ⟨h1.1, parents_of h2 h3 h1⟩

end CriticalFK.P1182
