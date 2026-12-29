import CriticalFK.P2181Runs

/-! P2181, part 2: runs for every consuming interface, and for the slices of rings as sources (`slice_runs`). Proofs as in P1647Main, P1647Jump, P1648Main. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2181
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem eat_all_sweep (E : Env p ω h m) {i : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ)
    (hA : Apart p ω h m S n t ∨ Anch p ω h m S n t) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Runs p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have e : ∀ (x : PalmSample) (P : ℝ) z w, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w →
      chartInterface x P h m (i, false, k) = ((z.freshSides w.disk.boundary)[k]?).getD [] := fun x P z w hz hw => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
      | some z, some w => z.freshSides w.disk.boundary
      | _, _ => [])[k]?).getD [] = _
    rw [hz, hw]
  by_cases hk : k < 2
  · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
        ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
      interval_cases k
      · exact ⟨.left, fun z L => rfl⟩
      · exact ⟨.right, fun z L => rfl⟩
    exact eat_sweep E hi s hA hS (.of_forall fun j z w hz hw => by rw [e _ _ z w hz hw, hs])
  · refine empty_runs (hS := hS) ?_
    filter_upwards [sweep_states E hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    rw [e _ _ z w h3 h4]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
    rw [Nat.add_comm]; rfl

theorem eat_all_terminal (E : Env p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ)
    (hl : Live p ω h m n t)
    (hA : Apart p ω h m S n t ∨ (Anch p ω h m S n t ∧ ((∀ᶠ j in atTop, 0 < stp p ω h m n t j) ∨ RimOK p ω h m S n)))
    (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Runs p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) := by
  have hc : IsCut h n t := .stop (List.mem_of_getElem? hi)
  have e : ∀ (x : PalmSample) (P : ℝ) z, mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some z → chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD [] := fun x P z hz => by
    rw [interface_eq x P hi]
    change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
      | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
      | none => [])[k]?).getD [] = _
    rw [hz]
  obtain ⟨g, hg⟩ := fresh_fixed E (named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h)))
  have hv := E.set.legal.at hi
  by_cases h0 : t = .start ∧ g
  · obtain ⟨rfl, h0⟩ := h0
    have e1 : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
        mosaicState (p.finite j ω) n 0 = some z ∧ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ([z.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [hl, hg] with j ⟨c, z, h1, h2, h3⟩ h4
      refine ⟨c, z, h1, h2, h3, ?_⟩
      rw [e _ _ z h3, ite_eq_left ⟨rfl, h4.2 h0⟩]
    rcases k with - | k
    · refine rim_runs E.set (hA.imp id fun h => h.2.resolve_left fun h1 => ?_) hS (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ => ⟨c, z, h1, h2, h3, h4⟩)
      obtain ⟨j, hj⟩ := h1.exists; exact Nat.lt_irrefl _ hj
    · exact empty_runs (hS := hS) (e1.mono fun j ⟨c, z, h1, h2, h3, h4⟩ => h4)
  · have e1 : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) =
        ([(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right][k]?).getD [] := by
      filter_upwards [hv, hg] with j h1 h2 z h3
      rw [e _ _ z h3, ite_eq_right]
      rintro ⟨h4, h5⟩
      refine h0 ⟨?_, h2.1 h5⟩
      by_contra h6
      have h7 : 0 < stp p ω h m n t j := h1.2.2.2.2 h6
      exact h7.ne' h4
    have hA' := hA.imp id And.left
    rcases k with - | - | k
    · refine eat_terminal E hc hl .left True hA' hS ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
      have vz := valid_state h2 h3 hz
      rw [h1 z hz]
      constructor
      · intro v b b' h5 h6
        refine zipIdx_unique ?_ h5 h6
        have h7 := vz.2.1
        rw [SlotFrame.Valid] at h7
        have h8 := List.nodup_cons.1 h7
        have h9 := (List.nodup_append.1 h8.2).1
        rw [List.cons_append, List.nodup_cons, List.mem_append, List.nodup_append]
        rw [List.nodup_append] at h9
        refine ⟨?_, List.nodup_reverse.2 h9.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
        · rintro (h | h)
          · exact h9.2.2 _ (List.mem_reverse.1 h) _ (List.mem_singleton_self _) rfl
          · exact target_active vz.2.1 (List.mem_singleton.1 h).symm
        · rintro rfl
          rw [List.mem_singleton.1 hb] at ha
          exact h8.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_reverse.1 ha)))
      · intro v b
        have : (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx =
            sideLabels z.frame .left ++ [(z.frame.target, z.frame.left.length + 1)] := by
          rw [List.zipIdx_append]
          simp [sideLabels, SlotFrame.sideList]
        change (v, b) ∈ (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx ↔ _
        rw [this, List.mem_append, List.mem_singleton]
        simp [SlotFrame.sideList]
    · refine eat_terminal E hc hl .right False hA' hS ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩ z hz
      rw [h1 z hz]
      refine ⟨one_side (valid_state h2 h3 hz).2.1 _, fun v b => ?_⟩
      simp
    · refine empty_runs (hS := hS) ?_
      filter_upwards [e1, hl] with j h1 ⟨c, y, h2, h3, h4⟩
      rw [h1 y h4]; rfl


theorem eat_all_jump (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (k : ℕ)
    (hA : Apart p ω h m S n (.beforeJump i) ∨ Anch p ω h m S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Runs p.scale S fun j => ((pc p ω h m i r j).inputs[k]?).getD [] := by
  have F := jump_facts E hi ha hj
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := holds_fixed E hi ha hj hr
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ((pc p ω h m i r j).inputs[k]?).getD [] =
        if g then ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD [] else [] := by
      filter_upwards [F, hg] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 z' e' h4'
      cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
      have : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left (h8.2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 (h8.1 h)), ite_eq_right h9]; rfl
    by_cases hk : k < 2
    · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
          ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
        interval_cases k
        · exact ⟨.left, fun z L => rfl⟩
        · exact ⟨.right, fun z L => rfl⟩
      refine eat_jump E hi ha hj (jump_live E hi ha hj) s g False hA hS ?_
      obtain ⟨s1, hs1⟩ := ring_side E hi ha hj hr
      filter_upwards [F, e, hs1, ring_big E hi ha hj 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 h10 z' hz' v b
      cases h4.1.symm.trans hz'
      obtain ⟨runs, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
      rw [h8 z e h4, hs]
      by_cases h11 : g
      · simp only [h11, ite_true, true_and, false_and, or_false]
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
        constructor
        · rintro ⟨⟨rfl, h12⟩ | ⟨q, -, h12⟩, h13⟩
          · exact ⟨rfl, h12⟩
          · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
        · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
      · simp [h11]
    · refine empty_runs (hS := hS) ?_
      filter_upwards [F, e] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      rw [h8 z e h4]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_comm]
      split <;> rfl
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.bridge a ε) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := bridge_side E.set hi ha hj hstep (F.mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ((pc p ω h m i (.bridge a ε) j).inputs[k]?).getD [] =
        (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] := by
      filter_upwards [F] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ z' e' h4'
      cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
      congr 2
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    by_cases hk : k < 2
    · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
          (((z.freshSides L).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] = ((sideLabels z.frame s).filter fun a => a.1 ∉ L).map fun a => (a.1, 0) := by
        interval_cases k
        · exact ⟨.left, fun z L => rfl⟩
        · exact ⟨.right, fun z L => rfl⟩
      refine eat_jump E hi ha hj (jump_live E hi ha hj) s True (s = s1) hA hS ?_
      filter_upwards [F, e, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 z' hz' v b
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      rw [h8 z e h4, hs, stp, after_eq h3, sideLen_eq h10, List.mem_map]
      simp only [true_and]
      constructor
      · rintro ⟨⟨v', d⟩, h11, h12⟩
        cases h12
        refine ⟨rfl, ?_⟩
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at h11
        rcases h11 with ⟨⟨-, h11⟩ | ⟨q', -, h11⟩, h13⟩
        · exact .inl h11
        · obtain ⟨rfl, rfl⟩ := (k2 _ _ _ h11).1 h13
          exact .inr ⟨rfl, h11⟩
      · rintro ⟨rfl, rfl | ⟨rfl, h11⟩⟩
        · refine ⟨(z.frame.active, 0), ?_, rfl⟩
          rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
          exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
        · have h12 := (List.getElem?_eq_some_iff.1 h11).1
          refine ⟨(v, (z.frame.sideList s).length - ((e.after.frame.sideList s).length + 1)), ?_, rfl⟩
          rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
          exact ⟨.inr ⟨_, by omega, h11⟩, (k2 _ _ _ h11).2 ⟨rfl, rfl⟩⟩
    · refine empty_runs (hS := hS) ?_
      filter_upwards [F, e] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      rw [h8 z e h4]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_comm]; rfl


/-- **All consuming interfaces**, for labels which every working piece sees as arcs or not at all. -/
theorem eaters (E : Env p ω h m) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2)
    (H : ∀ i' r' t', Eater p ω h m i' r' t' → SeenBy p ω h m S r'.address t') (i' k' : ℕ) :
    Runs p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  cases hi : (mosaicRequests h)[i']? with
  | none => exact empty_runs (hS := hS) (.of_forall fun j => by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none])
  | some r' =>
    have hv := E.set.legal.at hi
    have jump : ∀ (hj : r'.isJump = true), Runs p.scale S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := fun hj => by
      have hc : ¬ IsCentral r' := by rintro ⟨_, _, rfl⟩; cases hj
      have W : Eater p ω h m i' r' (.beforeJump i') :=
        { get := hi, cen := hc, fre := (by rintro a rfl; cases hj), work := ⟨hi, rfl, .inr (.inl hj)⟩, cut := .before hi rfl hj
          first := by
            filter_upwards [hv] with j hv
            simp [stp, requestStep, (jump_first hj hi hv).1]
          live := jump_live E hi rfl hj }
      have := eat_all_jump E hi rfl hj k' ((H _ _ _ W).imp id And.left) hS
      simpa only [port_read hi, Bool.false_eq_true, ite_false] using this
    cases r' with
    | central a b => exact empty_runs (hS := hS) (.of_forall fun j => by rw [port_read hi]; rfl)
    | fresh a => exact empty_runs (hS := hS) (.of_forall fun j => by rw [port_read hi]; rfl)
    | sweep a t u =>
      have W : Eater p ω h m i' (.sweep a t u) t :=
        { get := hi, cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inl rfl⟩
          cut := .sweep_first (List.mem_of_getElem? hi), first := .of_forall fun j => rfl
          live := (sweep_states E hi).mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
      exact eat_all_sweep E hi k' ((H _ _ _ W).imp id And.left) hS
    | terminal a t =>
      have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
      have hl : Live p ω h m a t := live_of E hi hc (hv.mono fun j hj => hj.2.2.1)
      have W : Eater p ω h m i' (.terminal a t) t :=
        { get := hi, cen := hc, fre := (by rintro a h; cases h), work := ⟨hi, rfl, .inr (.inr ⟨t, rfl⟩)⟩
          cut := .stop (List.mem_of_getElem? hi), first := .of_forall fun j => rfl, live := hl }
      exact eat_all_terminal E hi k' hl (H _ _ _ W) hS
    | bridge a ε => exact jump rfl
    | face a ε => exact jump rfl
    | chunk a ε t u => exact jump rfl

/-- **Transports out of ring slices** at one good sample and choice of marks. -/
theorem slice_runs (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : r.isChunk = true) {k : ℕ} (hk : k < 2) (i' k' : ℕ) :
    Runs p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') := by
  have hv := E.set.legal.at hi
  by_cases hc : IsCentral r
  · obtain ⟨a, b, rfl⟩ := hc
    have G := central_ev E hi
    rcases k with - | - | k
    · refine eaters E ?_ (fun _ _ _ W => root_seen E W (.inl rfl) (blue_rim E hi).1 (blue_rim E hi).2) i' k'
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      rw [(central_read hi hv hp).2.2.1]; simpa using zip_sorted _ fun _ => true
    · refine eaters E ?_ (fun _ _ _ W => root_seen E W (.inr rfl) (red_rim E hi).1 (red_rim E hi).2) i' k'
      filter_upwards [G, hv] with j ⟨pair, _, _, hp, _⟩ hv
      rw [(central_read hi hv hp).2.2.2.1]; simpa using zip_sorted _ fun _ => true
    · omega
  have hring : isRing r = true := by
    cases r with
    | central a b => exact (hc ⟨a, b, rfl⟩).elim
    | face => rfl
    | chunk => rfl
    | _ => cases hr
  have hj := (ring_jump hring).1
  rcases k with - | - | k
  · refine eaters E ?_ (fun _ _ _ W => outer_seen E hi hj W (outer_anch E hi hring) (outer_mem E hi hring)) i' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, ⟨ρ, -, h1⟩, -⟩ := face_read hi hring hv
    rw [h1]; exact zip_sorted _ _
  · refine eaters E ?_ (fun _ _ _ W => inner_seen E hi hj W (fun n' hn' hb => inner_rim E hi hring hn' hb) (inner_mem E hi hring)) i' k'
    filter_upwards [hv] with j hv
    obtain ⟨z, e, s, runs, -, -, -, -, -, -, h1, -⟩ := face_read hi hring hv
    rw [h1]; simpa using zip_sorted _ fun _ => true
  · omega


end CriticalFK.P2181
