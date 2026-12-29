import CriticalFK.P2262Settle
import CriticalFK.P2181Plan
import CriticalFK.P2261

/-! P2262, part 12: **what a bridge consumes** (`bridge_slots`): the active slot and one partner slot on the side of the jump, both with the number 0; the partner is the slot of `settled`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open I01 S08 S03 P1153 P1374 P1644 P1548 P2153 P1645 P1647 P1648 P965 P872
open P1798 (sg)
open P598 (sideOf perimOf kid BornAt)
open P1995 (TreeName Picks)
open P2036 (nd)
open P2220 (side_len)


variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {u : MosaicMarks} {h jj m : ℕ} {A c : S12.Address} {ε : ℚ}

/-- The designated step of a bridge is the step of the child which it cuts off. -/
theorem bridge_birth (S : P1860.Fit y ω) (hl : P1311.Legal y.primary ω u h) (hr : (mosaicRequests h)[jj]? = some (.bridge A ε)) (hb : TreeName (surfaceInput y ω) A c)
    (hn : Picks (surfaceInput y ω) c false ε (u.2[jj]?.getD 0) m) (hd : ∀ᶠ j in atTop, (designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A jj).isSome) :
    ∃ κ τ I, BornAt (surfaceInput y ω) c m κ τ ∧ (nd (surfaceInput y ω) (kid c m)).2.1 = false ∧ P1847.Kid y.primary ω c (nd (surfaceInput y ω) c) τ I m ∧
      ∀ᶠ j in atTop, designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A jj = some (I j) := by
  have F := P2066.facts_of S
  have hf : P873.Follows y.primary ω A c := P2135.follows_of S hl hr hb
  have hε : 0 < ε := P1311.Positive.asks (b := A) (f := false) hl.positive (List.mem_of_getElem? hr) rfl
  have des : ∀ᶠ j in atTop, designatedStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A jj = (jumpIndices (y.primary.finite j ω) c (y.primary.scale j) ε false)[u.2[jj]?.getD 0]? := by
    filter_upwards [hf] with j j2
    unfold designatedStep
    rw [hr, ← P1374.jumps_same j2]
    simp
  obtain ⟨I, τ, n', hI, hk1, hk2, hp, hn'⟩ := P2066.select S c hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := false) (r := u.2[jj]?.getD 0) ((des.and hd).mono fun j ⟨h1, h2⟩ => by rw [← h1]; exact h2).frequently
  obtain rfl := P2067.picks_unique (P2135.tree_fine S) (by exact_mod_cast hε) hn' hn
  obtain ⟨σ, ⟨k, q, h1, h2, h3, -⟩, -⟩ := id hn
  obtain ⟨g1, g2⟩ := F.jump_of h1
  obtain rfl : σ = τ := F.tree.ties c σ τ g1 (g2.symm.trans hp)
  refine ⟨k, σ, I, h1, ?_, ⟨hI, hk2⟩, (des.and hk1).mono fun j ⟨h1, h2⟩ => h1.trans h2⟩
  cases Option.some.inj ((F.node_at _).symm.trans h2)
  exact h3

/-- **The input of a bridge.** -/
theorem bridge_slots (S : P1860.Fit y ω) (E : Env y.primary ω h u) (hr : (mosaicRequests h)[jj]? = some (.bridge A ε)) (hb : TreeName (surfaceInput y ω) A c)
    (hn : Picks (surfaceInput y ω) c false ε (u.2[jj]?.getD 0) m) :
    ∃ κ τ I, BornAt (surfaceInput y ω) c m κ τ ∧ (nd (surfaceInput y ω) (kid c m)).2.1 = false ∧ P1847.Kid y.primary ω c (nd (surfaceInput y ω) c) τ I m ∧ ∃ ℓ : ℕ → ℕ, ∀ᶠ j in atTop,
      (∃ z, requestState (y.primary.finite j ω) c (I j) = some z ∧ (z.frame.sideList (sg κ))[len y.primary ω c j (I j + 1) κ + 1]? = some (ℓ j)) ∧
      (∃ d : TutteSide (ST1.representative (y.primary.finite j ω).2.1.1.1), sideNumber d = ℓ j) ∧ (ℓ j, 0) ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (jj, false, κ.val) ∧
      ∃ z, mosaicState (y.primary.finite j ω) A (stp y.primary ω h u A (.beforeJump jj) j) = some z ∧
        ∀ l < 2, ∀ a ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (jj, false, l), a.2 = 0 ∧ (a.1 = z.frame.active ∨ (l = κ.val ∧ a.1 = ℓ j)) := by
  have hl := E.set.legal
  have F := jump_facts (n := A) E hr rfl rfl
  obtain ⟨κ, τ, I, hB, hs, hI, hdes⟩ := bridge_birth S hl hr hb hn (F.mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
  refine ⟨κ, τ, I, hB, hs, hI, ?_⟩
  have hf : P873.Follows y.primary ω A c := P2135.follows_of S hl hr hb
  -- the side lengths
  have T := P2066.facts_of S
  have g := S.sam.fine.base
  have hP := g.scale
  have hv := T.tree.node c
  obtain ⟨hG, -⟩ := T.jump_of hB
  have lims : ∀ᶠ j in atTop, len y.primary ω c j (I j + 1) κ < len y.primary ω c j (I j) κ := by
    obtain ⟨p₁, q₁, b1, b2, b3, b4, b5, b6⟩ := id hB
    cases Option.some.inj ((T.node_at c).symm.trans b1)
    cases Option.some.inj ((T.node_at _).symm.trans b2)
    rw [hs] at b6
    simp only [Bool.false_eq_true, ite_false] at b6
    have nb := P143.leftNeBot b4
    have hL := leftLim_eq_of_tendsto b6
    have l1 := lim_before g hv b5 hG hI.1 le_rfl (at_tendsto g hv hI.1) (.of_forall fun _ => le_rfl) κ
    have l2 := lim_after g hv b5 hG hI.1 le_rfl ((at_next hG hI.1).tendsto g hv) (.of_forall fun _ => Nat.lt_succ_self _) κ
    have h0 : sw (nd (surfaceInput y ω) c) κ τ < Function.leftLim (sw (nd (surfaceInput y ω) c) κ) τ := by
      rw [show Function.leftLim (sw (nd (surfaceInput y ω) c) κ) τ = _ from hL]
      change sideOf _ κ τ < _
      linarith
    filter_upwards [l2.eventually_lt l1 h0, hP.eventually_gt_atTop 0] with j k1 k2
    exact_mod_cast (div_lt_div_iff_of_pos_right k2).1 k1
  have hstep : ∀ᶠ j in atTop, ∃ c' z e k, mosaicCaller (y.primary.finite j ω) A = some c' ∧ jumpAt (y.primary.finite j ω) (y.primary.scale j) h u A jj z e ∧ e.step = .bridge (sg κ) k ∧
      (pc y.primary ω h u jj (.bridge A ε) j).before = some z ∧ (pc y.primary ω h u jj (.bridge A ε) j).events = [e] ∧ requestStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A (.beforeJump jj) = I j := by
    filter_upwards [F, hl.at hr, hdes, lims, hf] with j ⟨c', z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv hd k0 hf
    obtain ⟨e1, -, -, k1, -, k2, -⟩ := P1514.bridge_dart hv
    have k3 : (mosaicTrace (y.primary.finite j ω) A)[(pc y.primary ω h u jj (.bridge A ε) j).first]? = some e := by rw [h7]; exact h4.2
    cases k3.symm.trans k1
    have eI : requestStep (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A (.beforeJump jj) = I j := by simp [requestStep, hd]
    cases hs : e.step with
    | face s runs => exact (k2 s runs hs).elim
    | bridge s k =>
      refine ⟨c', z, e, k, h1, h4, ?_, h5, h6, eI⟩
      by_contra hne
      have hne : sg κ ≠ s := fun h => hne (by rw [hs, h])
      obtain ⟨-, -, k4, -⟩ := bridge_eats h1 h2 h4.1 h4.2 hs
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      have w1 := h4.1; have w2 := h10
      rw [P873.state_same hf, eI] at w1 w2
      have := k4 _ hne
      rw [show _ = len y.primary ω c j (I j + 1) κ from side_len (i := κ) w2, show _ = len y.primary ω c j (I j) κ from side_len (i := κ) w1] at this
      omega
  -- the partner
  have part : ∀ᶠ j in atTop, ∃ ℓ : ℕ, (∃ z, requestState (y.primary.finite j ω) c (I j) = some z ∧ (z.frame.sideList (sg κ))[len y.primary ω c j (I j + 1) κ + 1]? = some ℓ) ∧
      (∃ d : TutteSide (ST1.representative (y.primary.finite j ω).2.1.1.1), sideNumber d = ℓ) ∧ (ℓ, 0) ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (jj, false, κ.val) ∧
      ∃ z, mosaicState (y.primary.finite j ω) A (stp y.primary ω h u A (.beforeJump jj) j) = some z ∧
        ∀ l < 2, ∀ a ∈ chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (jj, false, l), a.2 = 0 ∧ (a.1 = z.frame.active ∨ (l = κ.val ∧ a.1 = ℓ)) := by
    filter_upwards [hstep, hf, F] with j ⟨c', z, e, k, h1, h4, hs, h5, h6, eI⟩ hf ⟨_, _, _, _, h2, _⟩
    obtain ⟨k1, k3, k4, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hs
    obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
    have w1 := h4.1; have w2 := h10
    rw [P873.state_same hf, eI] at w1 w2
    have lA : (e.after.frame.sideList (sg κ)).length = len y.primary ω c j (I j + 1) κ := side_len (i := κ) w2
    have hlt : len y.primary ω c j (I j + 1) κ + 1 < (z.frame.sideList (sg κ)).length := by omega
    have face : ∀ l, chartInterface (y.primary.finite j ω) (y.primary.scale j) h u (jj, false, l) =
        (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[l]?).getD [] := fun l => by
      rw [port_read hr, ite_eq_right Bool.false_ne_true]
      congr 2
      change (pc y.primary ω h u jj (.bridge A ε) j).inputs = _
      unfold MosaicPiece.inputs; rw [P865.request_eq, h5, h6]; rfl
    have side : ∀ q : Fin 2, (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[q.val]?).getD [] =
        ((sideLabels z.frame (sg q)).filter fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary).map fun a => (a.1, 0) := fun q => by fin_cases q <;> rfl
    refine ⟨(z.frame.sideList (sg κ))[len y.primary ω c j (I j + 1) κ + 1], ⟨z, w1, List.getElem?_eq_getElem hlt⟩, ?_, ?_, z, h4.1, fun l hl2 a ha => ?_⟩
    · obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 ((mem_boundary (valid_state h1 h2 h4.1)).2 (.inr (.inr ⟨sg κ, _, List.getElem?_eq_getElem hlt⟩)))
      exact ⟨_, hd⟩
    · rw [face, side, List.mem_map]
      refine ⟨(_, (z.frame.sideList (sg κ)).length - (len y.primary ω c j (I j + 1) κ + 1)), ?_, rfl⟩
      rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
      exact ⟨.inr ⟨_, by omega, List.getElem?_eq_getElem hlt⟩, (k2 _ _ _ (List.getElem?_eq_getElem hlt)).2 ⟨rfl, by omega⟩⟩
    · obtain ⟨q, rfl⟩ : ∃ q : Fin 2, l = q.val := ⟨⟨l, hl2⟩, rfl⟩
      rw [face, side, List.mem_map] at ha
      obtain ⟨⟨v, d⟩, h11, rfl⟩ := ha
      refine ⟨rfl, ?_⟩
      rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at h11
      rcases h11 with ⟨⟨-, h11⟩ | ⟨q', -, h11⟩, h13⟩
      · exact .inl h11
      · obtain ⟨e1, rfl⟩ := (k2 _ _ _ h11).1 h13
        have e1 : q = κ := by
          revert e1; unfold P1798.sg; intro e1
          fin_cases q <;> fin_cases κ <;> simp_all
        subst e1
        refine .inr ⟨rfl, ?_⟩
        rw [lA, List.getElem?_eq_getElem hlt] at h11
        exact (Option.some.inj h11).symm
  obtain ⟨ℓ, hℓ⟩ := Filter.skolem.1 part
  exact ⟨ℓ, hℓ⟩

end CriticalFK.P2262
