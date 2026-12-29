import CriticalFK.P2017Rings

/-! P2017: **no break on any firm interface** (`no_break : NoBreak`). `jump_in` is the text of `P1989Jump` with `Miss` in place of `P1989.Good`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2017
open I01 S08 P965 P873 P872 P865 P1514 P1989
open P1649 hiding lab
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)
open P1925 (Step FirmPort)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {v v' : ℕ → ℕ}

/-- **Designated jumps as consumers.** -/
theorem jump_in (E : Env c Q M X) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) (hj : r.isJump = true) (k : ℕ) :
    Miss c Q M X (lab c Q M X i false k) := by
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
    · exact Miss.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_right h9])
    rcases fresh_two k with ⟨s, hs⟩ | hs
    · obtain ⟨s1, hs1⟩ := P1981.ring_side E hi rfl hj hr
      refine Miss.active C hn c1 ?_
      filter_upwards [e, hs1, P1981.ring_big E hi rfl hj hr 2] with j ⟨d, z, e, h1, h2, h4, h8⟩ h5 h6 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨runs, hst⟩ := h5 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.face_eats h1 h2 h4.1 h4.2 hst (h6 z e _ _ h4 hst)
      rw [h8, ite_eq_left h9, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => List.mem_append_left _ (k2 _ _ _ h)
    · exact Miss.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, h⟩ => by rw [h, ite_eq_left h9, hs])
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
    · exact Miss.nil.congr (e.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => by rw [h, hs])
    by_cases h0 : s = s1
    · subst h0
      refine Miss.two C hn c1 s (seen_add (seen_side hn c2 s) 1) ?_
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
    · refine Miss.active C hn c1 ?_
      filter_upwards [e, hs1] with j ⟨d, z, e, h1, h2, h3, h4, h8⟩ h9 z' hz'
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := P1647.bridge_eats h1 h2 h4.1 h4.2 hst
      rw [h8, hs]
      exact only h1 h2 h4 _ s k1 fun g v h => by
        by_contra h5
        exact h0 ((k2 _ _ _ h).1 h5).1

theorem step_zip {L : List ℕ} {a b : ℕ} (h : Next L a b) (o : ℕ) : ∃ up, Step up (L.zipIdx o) a b := by
  have m : ∀ {x i}, (x, i) ∈ L.zipIdx o ↔ o ≤ i ∧ L[i - o]? = some x := List.mk_mem_zipIdx_iff_le_and_getElem?_sub
  rcases h with h | ⟨k, h | h⟩
  · exact ⟨true, .inl fun i => ⟨fun q => h.1 (List.mem_of_getElem? (m.1 q).2), fun q => h.2 (List.mem_of_getElem? (m.1 q).2)⟩⟩
  · refine ⟨true, .inr ⟨o + k, ?_⟩⟩
    simp only [ite_true, m]
    exact ⟨⟨by omega, by rw [Nat.add_sub_cancel_left]; exact h.1⟩, by omega, by rw [show o + k + 1 - o = k + 1 by omega]; exact h.2⟩
  · refine ⟨false, .inr ⟨o + k, ?_⟩⟩
    simp only [Bool.false_eq_true, ite_false, m]
    exact ⟨⟨by omega, by rw [show o + k + 1 - o = k + 1 by omega]; exact h.2⟩, by omega, by rw [Nat.add_sub_cancel_left]; exact h.1⟩

theorem sweep_step (E : Env c Q M X) (H : Pairs c Q M X v v') {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.sweep n t u))
    (b : Bool) (k : ℕ) : ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k)) (v j) (v' j) := by
  have C := ctx_of E
  have hn : readsTarget c n := P1981.reads_sweep hi
  have hm := List.mem_of_getElem? hi
  have ct : IsCut c.key.requests n t := .sweep_first hm
  have cu : IsCut c.key.requests n u := .sweep_last hm
  have nil : ∀ a b, ∃ up, Step up [] a b := fun a b => step_miss (by simp)
  filter_upwards [step_sweep C hn ct cu H .left, step_sweep C hn ct cu H .right, step_sweep C hn cu ct H .left, step_sweep C hn cu ct H .right,
    C.state hn ct, C.state hn cu] with j h1 h2 h3 h4 ⟨_, z, hz⟩ ⟨_, w, hw⟩
  rw [sweep_ports hi b k _ _ hz hw]
  cases b
  · rcases k with - | - | k
    · exact h1 z w hz hw
    · exact h2 z w hz hw
    · exact nil _ _
  · rcases k with - | - | k
    · exact h3 w z hw hz
    · exact h4 w z hw hz
    · exact nil _ _

theorem stop_step (E : Env c Q M X) (H : Pairs c Q M X v v') (hn : readsTarget c n) {i : ℕ} {t : MosaicTime}
    (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) (k : ℕ) (hw : ∀ j, stp c Q M X n t j ≠ 0) :
    ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) (i, false, k)) (v j) (v' j) := by
  have C := ctx_of E
  have ct : IsCut c.key.requests n t := .stop (List.mem_of_getElem? hi)
  have hs := fun s => seen_side (Q := Q) (M := M) (X := X) hn ct s
  -- the two lists
  have L : Nice c Q M X fun j => ((mosaicState (X j) n (stp c Q M X n t j)).map fun z => z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).getD [] :=
    Nice.side C hn ct .left (A := fun _ => 0) (B := fun j => ((sideLen (X j) n (stp c Q M X n t j) .left + 2 : ℕ) : ℤ)) (.const n 0)
      (seen_of (P1989.seen_add (hs .left) 2) (.of_forall fun j => by push_cast; rfl)) ((C.state hn ct).mono fun j ⟨_, z, hz⟩ => by
        rw [hz]; exact dep_reads .left hz)
  have R : Nice c Q M X fun j => ((mosaicState (X j) n (stp c Q M X n t j)).map fun z => z.frame.active :: z.frame.right.reverse).getD [] :=
    Nice.side C hn ct .right (A := fun _ => 0) (B := fun j => ((sideLen (X j) n (stp c Q M X n t j) .right + 1 : ℕ) : ℤ)) (.const n 0)
      (seen_of (P1989.seen_add (hs .right) 1) (.of_forall fun j => by push_cast; rfl)) ((C.state hn ct).mono fun j ⟨_, z, hz⟩ => by
        rw [hz]; exact side_reads .right hz)
  filter_upwards [L v v' H, R v v' H, C.state hn ct] with j h1 h2 ⟨_, z, hz⟩
  rw [hz] at h1 h2
  rw [stop_ports hi k _ _ hz, ite_eq_right (fun h => hw j h.1)]
  rcases k with - | - | k
  · exact step_zip h1 0
  · exact step_zip h2 0
  · exact step_miss (by simp)

/-- A birth which is kept whole. -/
theorem birth_step (E : Env c Q M X) (H : Pairs c Q M X v v') {i : ℕ} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n .start))
    (hb : poolBirth (X 0) n = n) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) (i, false, k)) (v j) (v' j) := by
  have hn : n ∈ callers c := P1981.mem_of hi
  have L : Nice c Q M X fun j => ((mosaicCaller (X j) n).map fun d => d.disk.boundary).getD [] := by
    refine Nice.arc hn (A := fun _ => 0) (B := fun j => rimLen (X j) n) (.const n 0) (.rim n) (.of_forall fun j => ⟨le_rfl, by omega, by omega⟩) (.of_forall fun j => ?_)
    obtain ⟨d, h1⟩ := P1981.caller (E.draft j) hn
    have h3 := rim_length h1
    rw [h1]
    refine reads_rim (by simp only [Option.map_some, Option.getD_some]; omega) fun k w hw => ?_
    rw [zero_add]; exact rimZ_at h1 hw
  filter_upwards [L v v' H] with j h1
  obtain ⟨d, hd⟩ := P1981.caller (E.draft j) hn
  obtain ⟨z, hz, hz'⟩ := P1648.zero_state hd
  have hf : d.fresh = true := (P1921.fresh_iff (P1986.st' (E.draft j)) hn hd).2 ((P1981.birth_eq E hn j).trans hb)
  rw [hd] at h1
  have h0 : requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n .start = 0 := rfl
  rw [stop_ports hi k _ _ (z := z) (by rw [h0]; exact hz), ite_eq_left ⟨h0, by rw [hd]; exact hf⟩]
  rcases k with - | k
  · change ∃ up, Step up (z.disk.boundary.zipIdx) _ _
    rw [hz']; exact step_zip h1 0
  · exact step_miss (by simp)

/-- **No break on a firm interface.** -/
theorem no_break : NoBreak := by
  intro c Q M X E a hl p t t' hr hd q hq
  have H : Pairs c Q M X t t' := pairs_of (ctx_of E) hl.1 hl.2.2 hr hd
  obtain ⟨i, b, k⟩ := q
  -- interfaces which miss, and numbered lists
  have miss : Miss c Q M X (P1989.lab c Q M X i b k) → ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k)) (t j) (t' j) :=
    fun h => (h t t' H).mono fun j h => step_miss h
  have zip : Nice c Q M X (P1989.lab c Q M X i b k) → (∀ᶠ j in atTop, ∃ o, chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k) = (P1989.lab c Q M X i b k j).zipIdx o) →
      ∀ᶠ j in atTop, ∃ up, Step up (chartInterface (X j) (Q j) c.key.requests (M j) (i, b, k)) (t j) (t' j) := fun h e =>
    ((h t t' H).and e).mono fun j ⟨h, o, e⟩ => by rw [e]; exact step_zip h o
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none => exact miss (Miss.nil.congr (.of_forall fun j => lab_none i b k j hi))
  | some r =>
    cases b
    · cases r with
      | fresh a => exact miss (Miss.nil.congr (.of_forall fun j => by rw [P1989.lab, P1647.interface_eq _ _ hi]; rfl))
      | central a b => exact miss (Miss.nil.congr (.of_forall fun j => by rw [P1989.lab, P1647.interface_eq _ _ hi]; rfl))
      | sweep n t u => exact sweep_step E H hi false k
      | terminal n u =>
        by_cases hu : u = .start
        · subst hu
          have hn : n ∈ callers c := P1981.mem_of hi
          refine birth_step E H hi ?_ k
          by_contra hb
          exact hq.2 n hi ⟨hn, hb, P1981.whole_not (E.draft 0) hi⟩
        · refine stop_step E H (P1981.reads_stop hi hu) hi k fun j h => ?_
          have h1 : ValidTime (X j) (Q j) (mosaicRequests c.key.requests) (M j) n u ∧
              (u ≠ .start → 0 < (readMosaicPiece (X j) (Q j) (mosaicRequests c.key.requests) (M j) i (.terminal n u)).first) := (P1981.legal (E.draft j) hi).2.2.2
          exact (h1.2 hu).ne' h
      | bridge n ε => exact miss (jump_in E hi rfl k)
      | face n ε => exact miss (jump_in E hi rfl k)
      | chunk n ε t u => exact miss (jump_in E hi rfl k)
    · have quiet : r.isSweep = false → r.isChunk = false → Miss c Q M X (P1989.lab c Q M X i true k) := fun h1 h2 =>
        Miss.nil.congr (.of_forall fun j => by
          rw [P1989.lab, P965.quiet_port fun r' hr' => by cases hi.symm.trans hr'; exact ⟨h1, h2⟩]; rfl)
      have ring : isRing r = true → Nice c Q M X (P1989.lab c Q M X i true k) := fun hr => by
        rcases k with - | - | k
        · exact outer E hi hr
        · exact inner E hi hr
        · refine Nice.nil.congr ((legal_at E hi).mono fun j hv => ?_)
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ := P1648.face_read hi hr hv
          rw [P1989.lab, h1]; rfl
      cases r with
      | fresh a => exact miss (quiet rfl rfl)
      | central a b => exact zip (central E hi k) (central_zip E hi k)
      | sweep n t u => exact sweep_step E H hi true k
      | terminal n t => exact miss (quiet rfl rfl)
      | bridge n ε => exact miss (quiet rfl rfl)
      | face n ε => exact zip (ring rfl) (ring_zip E hi rfl k)
      | chunk n ε t u => exact zip (ring rfl) (ring_zip E hi rfl k)

end CriticalFK.P2017
