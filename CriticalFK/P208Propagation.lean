import CriticalFK.P208SharedChildren
import CriticalFK.P209Enc

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- A property of unrooted loops which propagates to the children on both
sides propagates from any one loop to the entire locally finite system. -/
theorem propagate_children {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (R : Wall → Prop)
    (he : ∀ W V, Occurs S W → Occurs S V → W.loop = V.loop → R W → R V)
    (hc : ∀ W, Occurs S W → R W → ∀ s V, DirectChild S W s V → R V)
    {W : Wall} (hW : Occurs S W) (hRW : R W) :
    ∀ V, Occurs S V → R V := by
  intro V hV
  by_cases heq : W.loop = V.loop
  · exact he W V hW hV heq hRW
  have hw := (hS.1 W hW).1
  have hv := (hS.1 V hV).1
  obtain ⟨s, hs⟩ := P202.exists_side hw (P202.trace_connected hv).isPreconnected
    (P202.disj_of hS hV hW (Ne.symm heq))
  obtain ⟨u, hu⟩ := exists_inner_side hw hv hs
  let C : Set (Set Sph) := {A | ∃ Y y, Occurs S Y ∧ R Y ∧
    V.side u ⊆ Y.side y ∧ W.side s.opp ⊆ Y.side y.opp ∧ Y.side y = A}
  have hfin : C.Finite := (P209.sep_finite hS (P209.side_nontrivial hv u)
    (P209.side_nontrivial hw s.opp) (P209.sides hv u).connA.isPreconnected).subset (by
      rintro A ⟨Y, y, hY, -, h1, h2, hA⟩
      exact ⟨Y, y, hY, h1, h2, hA⟩)
  obtain ⟨A, ⟨Y, y, hY, hRY, hVY, hWY, rfl⟩, hmin⟩ := hfin.exists_minimal
    ⟨W.side s, W, s, hW, hRW, hu, Subset.rfl, rfl⟩
  by_cases heq' : Y.loop = V.loop
  · exact he Y V hY hV heq' hRY
  obtain ⟨Z, z, hZ, hZc, hVZ⟩ := P209.exists_child hS hY
    (show P209.Inn S Y y V u from ⟨hV, Ne.symm heq', hVY⟩)
  have hRZ := hc Y hY hRY y Z hZc
  have hZY : Z.side z = Y.side y := hZ.2.2.antisymm (hmin
    ⟨Z, z, hZ.1, hRZ, hVZ,
      hWY.trans (opposite_side_antitone (hS.1 Z hZ.1).1 (hS.1 Y hY).1 hZ.2.2), rfl⟩
    hZ.2.2)
  obtain ⟨x, hx⟩ := (P202.trace_connected (hS.1 Z hZ.1).1).nonempty
  exact ((P202.side_disj (hS.1 Z hZ.1).1 z).le_bot
    ⟨hZY ▸ P209.inn_trace hS hY hZ hx, hx⟩).elim

/-- Sharing one parent suffices when both systems have the same child
boundaries at every shared parent. No stochastic assumption is used. -/
theorem sameLoops_of_shared_loop {p q : Bool} {S T : WallSystem}
    (hS : ValidSystem p S) (hT : ValidSystem q T)
    (hc : ∀ W V, Occurs S W → Occurs T V → W.loop = V.loop →
      ∀ s X, DirectChild S W s X → ∃ Y, Occurs T Y ∧ X.loop = Y.loop)
    (hd : ∀ V W, Occurs T V → Occurs S W → V.loop = W.loop →
      ∀ s Y, DirectChild T V s Y → ∃ X, Occurs S X ∧ Y.loop = X.loop)
    (h : ∃ W V, Occurs S W ∧ Occurs T V ∧ W.loop = V.loop) : SameLoops S T := by
  obtain ⟨W, V, hW, hV, hWV⟩ := h
  constructor
  · exact propagate_children hS (fun X => ∃ Y, Occurs T Y ∧ X.loop = Y.loop)
      (by
        rintro X Y _ _ hXY ⟨Z, hZ, hXZ⟩
        exact ⟨Z, hZ, hXY.symm.trans hXZ⟩)
      (by
        rintro X hX ⟨Y, hY, hXY⟩ s Z hZ
        exact hc X Y hX hY hXY s Z hZ) hW ⟨V, hV, hWV⟩
  · have H := propagate_children hT (fun Y => ∃ X, Occurs S X ∧ Y.loop = X.loop)
      (by
        rintro X Y _ _ hXY ⟨Z, hZ, hXZ⟩
        exact ⟨Z, hZ, hXY.symm.trans hXZ⟩)
      (by
        rintro Y hY ⟨X, hX, hYX⟩ s Z hZ
        exact hd Y X hY hX hYX s Z hZ) hV ⟨W, hW, hWV.symm⟩
    intro Y hY
    obtain ⟨X, hX, hYX⟩ := H Y hY
    exact ⟨X, hX, hYX.symm⟩

theorem conditional_sameLoops_of_shared_loop (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      (∃ W V, Occurs x.2.1 W ∧ Occurs x.2.2 V ∧ W.loop = V.loop) →
        SameLoops x.2.1 x.2.2 := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsMarkovKernel (wallKernel q) := (hb q).2.1.1
  have hd := ae_conditional_swap (R := fun (_ : AuxiliaryField) (T S : WallSystem) =>
    ∀ V W, Occurs T V → Occurs S W → V.loop = W.loop →
      ∀ s Y, DirectChild T V s Y → ∃ X, DirectChild S W s X ∧ SameWall Y X)
    (conditional_shared_children hb q p)
  filter_upwards [conditional_pairs_valid_lifts hb p q,
    conditional_shared_children hb p q, hd] with x hx hc hd
  apply sameLoops_of_shared_loop hx.1.1 hx.2.1
  · intro W V hW hV he s X hX
    obtain ⟨Y, hY, hXY⟩ := hc W V hW hV he s X hX
    exact ⟨Y, hY.1, hXY.1⟩
  · intro V W hV hW he s Y hY
    obtain ⟨X, hX, hYX⟩ := hd V W hV hW he s Y hY
    exact ⟨X, hX.1, hYX.1⟩

end CriticalFK.P208
