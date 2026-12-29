import CriticalFK.P1989Firm
import CriticalFK.P1647Main

/-! P1989: the interfaces of sweeps, terminals of readers and jumps which are read. The text of `P1649Jump` with changing marks. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1989
open I01 S08 P965 P873 P872 P865 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- The labels of a port along the stages. -/
abbrev lab (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (i : ℕ) (b : Bool) (k : ℕ) (j : ℕ) : List ℕ :=
  (chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k)).map Prod.fst

theorem legal_at (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) :
    ∀ᶠ j in atTop, (readMosaicPiece (X j) (Q j) (mosaicRequests c.key.requests) (M j) i r).Valid (Q j) (mosaicRequests c.key.requests) (M j) :=
  .of_forall fun j => P1981.legal (E.draft j) hi

/-- **Sweeps**, both sides. -/
theorem sweep (E : Env c Q M X) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u)) (b : Bool) (k : ℕ) :
    Good c Q M X (lab c Q M X i b k) := by
  have C := ctx_of E
  have hn : readsTarget c n := P1981.reads_sweep hi
  have hm := List.mem_of_getElem? hi
  have ct : IsCut c.key.requests n t := .sweep_first hm
  have cu : IsCut c.key.requests n u := .sweep_last hm
  have hlt : ∀ᶠ j in atTop, stp c Q M X n t j < stp c Q M X n u j := (legal_at E hi).mono fun j hv => hv.2.2.2.2.2.1
  have e : ∀ᶠ j in atTop, ∀ z w, mosaicState (X j) n (stp c Q M X n t j) = some z → mosaicState (X j) n (stp c Q M X n u j) = some w →
      lab c Q M X i b k j = (((if b then w.freshSides z.disk.boundary else z.freshSides w.disk.boundary)[k]?).getD []).map Prod.fst := .of_forall fun j z w hz hw => by
    exact congrArg (List.map Prod.fst) (sweep_ports hi b k _ _ hz hw)
  rcases fresh_two k with ⟨s, hs⟩ | hs
  · cases b
    · exact Good.lost C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
    · exact Good.fresh C hn ct cu hlt s (e.mono fun j e z w hz hw => by rw [e z w hz hw]; exact hs _ _)
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct, C.state hn cu] with j e ⟨_, z, hz⟩ ⟨_, w, hw⟩
    rw [e z w hz hw]; cases b <;> exact hs _ _

/-- **Terminals which do not show the whole rim.** -/
theorem stop (E : Env c Q M X) (hn : readsTarget c n) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) (k : ℕ)
    (hw : ∀ᶠ j in atTop, ¬ (stp c Q M X n t j = 0 ∧ ((mosaicCaller (X j) n).map fun c : FanCaller (ST1.representative (X j).2.1.1.1) => c.fresh).getD false = true)) :
    Good c Q M X (lab c Q M X i false k) := by
  have C := ctx_of E
  have ct : IsCut c.key.requests n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ᶠ j in atTop, ∀ z, mosaicState (X j) n (stp c Q M X n t j) = some z → lab c Q M X i false k j =
      (([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD []).map Prod.fst := hw.mono fun j hw z hz => by
    rw [lab, stop_ports hi k _ _ hz, ite_eq_right hw]
  rcases k with - | - | k
  · refine Good.stop C hn ct .left true (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact List.zipIdx_map_fst _ _
  · refine Good.stop C hn ct .right false (e.mono fun j e z hz => ?_)
    rw [e z hz]; exact (List.zipIdx_map_fst _ _).trans (List.append_nil _).symm
  · refine Good.nil.congr ?_
    filter_upwards [e, C.state hn ct] with j e ⟨_, z, hz⟩
    rw [e z hz]; rfl

/-- **Designated jumps as consumers.** -/
theorem jump_in (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : r.isJump = true) (k : ℕ) :
    Good c Q M X (lab c Q M X i false k) := by
  have C := ctx_of E
  have hn : readsTarget c r.address := P1981.reads_jump hi hj
  have c1 : IsCut c.key.requests r.address (.beforeJump i) := .before hi rfl hj
  have c2 : IsCut c.key.requests r.address (.afterJump i) := .after hi rfl hj
  have F := P1981.jump_facts E hi rfl hj
  have only : ∀ {j : ℕ} {d z e}, mosaicCaller (X j) r.address = some d → 0 < (mosaicTrace (X j) r.address).length →
      jumpAt (X j) (Q j) c.key.requests (M j) r.address i z e → ∀ (L : List ℕ) (s : F14.Side), z.frame.active ∉ L → (∀ (g v : ℕ), (z.frame.sideList s)[g]? = some v → v ∈ L) →
      ((z.frame.active :: (z.frame.sideList s).reverse).filter fun a => decide (a ∉ L)) = [z.frame.active] := fun {j d z e} _ _ _ L s h1 h2 => by
    rw [List.filter_cons, ite_eq_left (by simpa using h1), List.filter_eq_nil_iff.2]
    intro a ha
    obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 ha)
    simpa using h2 g a hg
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := P1981.holds_fixed E hi rfl hj hr
    have e : ∀ᶠ j in atTop, ∃ d z e, mosaicCaller (X j) r.address = some d ∧ 0 < (mosaicTrace (X j) r.address).length ∧
        jumpAt (X j) (Q j) c.key.requests (M j) r.address i z e ∧ lab c Q M X i false k j =
        if g then (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst else [] := by
      filter_upwards [F, hg] with j ⟨d, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      refine ⟨d, z, e, h1, h2, h4, ?_⟩
      have : (P1981.pc c Q M X i r j).inputs = if (P1981.pc c Q M X i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
      rw [lab, P1647.interface_eq _ _ hi]
      change ((((P1981.pc c Q M X i r j).inputs)[k]?).getD []).map _ = _
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left (h8.2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 (h8.1 h)), ite_eq_right h9]; rfl
    by_cases h9 : g
    swap
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_right h9])
    rcases fresh_two k with ⟨s, hs⟩ | hs
    · obtain ⟨s1, hs1⟩ := P1981.ring_side E hi rfl hj hr
      refine Good.active C hn c1 ?_
      filter_upwards [e, hs1, P1981.ring_big E hi rfl hj hr 2] with j ⟨d, z, e, h1, h2, h4, h8⟩ h5 h6 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨runs, hst⟩ := h5 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.face_eats h1 h2 h4.1 h4.2 hst (h6 z e _ _ h4 hst)
      rw [h8, ite_eq_left h9, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => List.mem_append_left _ (k2 _ _ _ h)
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_left h9, hs])
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ d z e s k, mosaicCaller (X j) a = some d ∧ jumpAt (X j) (Q j) c.key.requests (M j) a i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, legal_at E hi] with j ⟨d, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (X j) a)[(P1981.pc c Q M X i (.bridge a ε) j).first]? = some e := by rw [h7]; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨d, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := P1981.bridge_side E hi rfl hj hstep 
    have e : ∀ᶠ j in atTop, ∃ d z e, mosaicCaller (X j) a = some d ∧ 0 < (mosaicTrace (X j) a).length ∧
        (designatedStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) a i).isSome ∧ jumpAt (X j) (Q j) c.key.requests (M j) a i z e ∧
        lab c Q M X i false k j = (((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD []).map Prod.fst := by
      filter_upwards [F] with j ⟨d, z, e, h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨d, z, e, h1, h2, h3, h4, ?_⟩
      have : (P1981.pc c Q M X i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
        unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
      rw [lab, P1647.interface_eq _ _ hi]
      change ((((P1981.pc c Q M X i (.bridge a ε) j).inputs)[k]?).getD []).map _ = _
      rw [this, List.getElem?_map]
      cases (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
      | none => rfl
      | some l => simp [Function.comp_def]
    rcases fresh_two k with ⟨s, hs⟩ | hs
    swap
    · exact Good.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => by rw [h, hs])
    by_cases h0 : s = s1
    · subst h0
      refine Good.two C hn c1 s (seen_add (seen_side hn c2 s) 1) ?_
      filter_upwards [e, hs1] with j ⟨d, z, e, h1, h2, h3, h4, h8⟩ h9 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, k3, -, k2⟩ := P1647.bridge_eats h1 h2 h4.1 h4.2 hst
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      have hl : (e.after.frame.sideList s).length + 1 < (z.frame.sideList s).length := by omega
      refine ⟨_, _, ?_, List.getElem?_eq_getElem hl, ?_⟩
      · change _ = ((sideLen (X j) a (requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) a (.afterJump i)) s : ℕ) : ℤ) + 1
        rw [P1645.after_eq h3, sideLen_eq h10]; push_cast; rfl
      · rw [h8, hs, List.filter_cons, ite_eq_left (by simpa using k1)]
        congr 1
        have hd := nodup_side (valid_state h1 h2 h4.1).2.1 s
        rw [List.filter_congr (q := fun w => w == (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]) fun w hw => ?_, List.filter_beq,
          List.count_eq_one_of_mem (List.nodup_reverse.2 hd) (List.mem_reverse.2 (List.getElem_mem hl))]
        · rfl
        · obtain ⟨g, hg⟩ := List.getElem?_of_mem (List.mem_reverse.1 hw)
          rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, k2 _ _ _ hg]
          obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
          rw [← h6, hd.getElem_inj_iff]; simp
    · refine Good.active C hn c1 ?_
      filter_upwards [e, hs1] with j ⟨d, z, e, h1, h2, h3, h4, h8⟩ h9 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.bridge_eats h1 h2 h4.1 h4.2 hst
      rw [h8, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => by
        by_contra h5
        exact h0 ((k2 _ _ _ h).1 h5).1

end CriticalFK.P1989
