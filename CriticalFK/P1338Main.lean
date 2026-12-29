import CriticalFK.P1338Ports

/-! P1338: **every creating and every consuming port**: from some size on no common label, or only the active slot (or the target of a terminal which is not
at the start), or more common labels than any number. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P799 P965 P1645 P1647 P1514
open P873 (IsCentral)
open P872 (step_data)
open P865 (isRing firstAt_eq adm_of request_eq pieceAt pieces_get ring_jump)
open P1648 (Eater port_read)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S T : ℕ → List (ℕ × ℕ)}
  {i' : ℕ} {r' : MosaicRequest} {t' : MosaicTime} {A : ℕ → ℕ → Prop}

section read
variable {x : PalmSample} {P : ℝ} {i : ℕ}

theorem read_sweep {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) (k : ℕ) {v w}
    (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some v) (hw : mosaicState x n (requestStep x P (mosaicRequests h) m n u) = some w) :
    chartInterface x P h m (i, false, k) = ((v.freshSides w.disk.boundary)[k]?).getD [] := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
    | some z, some w => z.freshSides w.disk.boundary
    | _, _ => [])[k]?).getD [] = _
  rw [hz, hw]

theorem read_terminal {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) {w}
    (hz : mosaicState x n (requestStep x P (mosaicRequests h) m n t) = some w) : chartInterface x P h m (i, false, k) =
      ((if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right])[k]?).getD [] := by
  rw [interface_eq x P hi]
  change ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t) with
    | some w => if requestStep x P (mosaicRequests h) m n t = 0 ∧ ((mosaicCaller x n).map fun c : FanCaller (ST1.representative x.2.1.1.1) => c.fresh).getD false = true then [w.disk.boundary.zipIdx] else
      [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right]
    | none => [])[k]?).getD [] = _
  rw [hz]

theorem left_target (w : PeelState (ST1.representative x.2.1.1.1)) {v b : ℕ} :
    (v, b) ∈ (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx ↔
      (v, b) ∈ sideLabels w.frame .left ∨ (v = w.frame.target ∧ b = w.frame.left.length + 1) := by
  have e2 : (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx = sideLabels w.frame .left ++ [(w.frame.target, w.frame.left.length + 1)] := by
    rw [List.zipIdx_append]
    simp [sideLabels, SlotFrame.sideList]
  rw [e2, List.mem_append, List.mem_singleton, Prod.mk.injEq]
end read

/-- **A jump** reads places with the number 0 only. -/
theorem jump_dich (G : Good p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ v b, (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) → b = 0 := by
  have E := G.env
  have F := jump_facts E hi rfl hj
  have pr : ∀ j, chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ((pc p ω h m i r j).inputs[k]?).getD [] := fun j => by
    rw [port_read hi]; simp only [Bool.false_eq_true, ite_false]
  by_cases hr : isRing r = true
  · obtain ⟨s1, hs1⟩ := ring_side E hi rfl hj hr
    filter_upwards [F, hs1, ring_big E hi rfl hj 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h9 h10 v b hb
    obtain ⟨runs, hst⟩ := h9 z e h4
    obtain ⟨-, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
    have e1 : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    have side : ∀ s, (v, b) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ e.after.disk.boundary ++ e.child.boundary) → b = 0 := by
      intro s h
      obtain ⟨g1, g2⟩ := List.mem_filter.1 h
      rcases mem_sideLabels.1 g1 with ⟨h0, -⟩ | ⟨q, -, h12⟩
      · exact h0
      · exact absurd (List.mem_append_left _ (k2 _ _ _ h12)) (by simpa only [decide_eq_true_eq] using g2)
    rw [pr, e1] at hb
    split_ifs at hb
    · rcases k with - | - | k
      · exact side .left hb
      · exact side .right hb
      · exact (List.not_mem_nil hb).elim
    · exact (List.not_mem_nil hb).elim
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    filter_upwards [F] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ v b hb
    have e1 : (pc p ω h m i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    rw [pr, e1, List.getElem?_map] at hb
    cases hc : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
    | none => rw [hc] at hb; exact (List.not_mem_nil hb).elim
    | some l =>
      rw [hc] at hb
      obtain ⟨a', -, h9⟩ := List.mem_map.1 (show (v, b) ∈ l.map fun a => (a.1, 0) from hb)
      exact (Prod.mk.inj h9).2.symm

/-- On the rim of a caller which is not fresh: if the target has a common label, so has the left slot beside it. -/
theorem FatK.target (G : Good p ω h m) (H : FatK p ω h m S n) (hs0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) :
    ∀ᶠ j in atTop, (∃ d, OnRim p ω S n j (sideLen (p.finite j ω) n 0 .left + 1) d) → ∃ k d, AtS p ω h m n .start j fun z => Rel (z.frame.sideList .left) (S j) k d := by
  have hn := H.ok.here
  obtain ⟨U, hU, -, -, -, L, hL, hr⟩ := H.run
  have K := cls G.env.set n
  have kL : KK p ω h m n fun j => (sideLen (p.finite j ω) n 0 .left : ℤ) := .side n .left
  have nf : ∀ {y : Sq}, Above p ω h m n y → ∀ c : ℤ, ¬ ∀ᶠ j in atTop, y j = sideLen (p.finite j ω) n 0 .left + c := fun {y} hy c he =>
    G.no_one hn (s := .left) (f := -1) (.inr rfl) hy ⟨c, he.mono fun j hj => by dsimp only; rw [hj]; ring⟩
  have pos : ∀ᶠ j in atTop, (1 : ℤ) ≤ sideLen (p.finite j ω) n 0 .left := by
    have h1 : Sp (fun j => (sideLen (p.finite j ω) n 0 .left : ℤ)) fun _ => 0 := sp_of_sharp (G.sharp (n := n) (K.sub kL (K.const 0))) fun ⟨d, hd⟩ =>
      (nf (.const d) 0 (hd.mono fun j hj => by dsimp only at hj; omega)).elim
    rcases h1.cases with h1 | h1 | h1
    · exact (nf (.const 0) 0 (h1.mono fun j hj => by omega)).elim
    · exact (h1 1).mono fun j hj => by omega
    · obtain ⟨j, hj⟩ := (h1 1).exists; omega
  have one : ∀ a ∈ U, ∀ᶠ j in atTop, a j ≤ sideLen (p.finite j ω) n 0 .left ∨ (sideLen (p.finite j ω) n 0 .left : ℤ) + 1 < a j := by
    intro a ha
    have h1 : Sp a fun j => (sideLen (p.finite j ω) n 0 .left : ℤ) := sp_of_sharp (G.sharp (n := n) (K.sub (hU a ha).1 kL)) fun ⟨d, hd⟩ =>
      (nf (hU a ha).2.1 d (hd.mono fun j hj => by dsimp only at hj; omega)).elim
    rcases h1.cases with h1 | h1 | h1
    · exact h1.mono fun j hj => .inl hj.le
    · exact (h1 2).mono fun j hj => .inr (by omega)
    · exact (h1 0).mono fun j hj => .inl (by omega)
  have all : ∀ L : List (Sq × Sq), (∀ a ∈ L, a.1 ∈ U ∧ a.2 ∈ U) → ∀ᶠ j in atTop, ∀ a ∈ L, a.1 j ≤ sideLen (p.finite j ω) n 0 .left ∨
      (sideLen (p.finite j ω) n 0 .left : ℤ) + 1 < a.1 j := by
    intro L
    induction L with
    | nil => exact fun _ => by simp
    | cons a L ih =>
      intro h
      filter_upwards [one _ (h a List.mem_cons_self).1, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with j r1 r2 a' ha'
      rcases List.mem_cons.1 ha' with rfl | ha'
      exacts [r1, r2 a' ha']
  filter_upwards [hr, all L hL, pos, start_places G H.ok .left, hs0] with j h1 h2 h3 ⟨⟨h4, h5, h6⟩, h7⟩ h8 h9
  obtain ⟨a, ha, h10, h11⟩ := (h1 _).1 h9
  have h12 := (h1 (sideLen (p.finite j ω) n 0 .left)).2 ⟨a, ha, by have := h2 a ha; omega, by omega⟩
  refine ⟨0, (h7 0).2 ⟨⟨le_rfl, by omega⟩, ?_⟩⟩
  have e : lft (p.finite j ω) n .left 0 % rimLen (p.finite j ω) n = sideLen (p.finite j ω) n 0 .left := by
    simp only [lft]; rw [h8, Int.emod_eq_of_lt (by omega) (by omega)]; ring
  rw [e]; exact h12

/-- The target of a terminal which is not at the start. -/
def Tgt (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (r' : MosaicRequest) (j b : ℕ) : Prop :=
  ∃ a t, r' = .terminal a t ∧ t ≠ .start ∧ (b : ℤ) = sideLen (p.finite j ω) a (stp p ω h m a t j) .left + 1

/-- **A terminal.** -/
theorem terminal_dich (G : Good p ω h m) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.terminal n t)) (k : ℕ) (H : SeenF p ω h m S n t) :
    Dich S (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) (Tgt p ω h m (.terminal n t)) := by
  have E := G.env
  have hv := E.set.legal.at hi
  have hc : ¬ IsCentral (.terminal n t) := by rintro ⟨_, _, h⟩; cases h
  have hl : Live p ω h m n t := live_of E hi hc (hv.mono fun j hj => hj.2.2.1)
  -- not the rim: the two sides, the left one with the target
  have two : FatS p ω h m S n t → (∀ᶠ j in atTop, ¬ (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t = 0 ∧
      ((mosaicCaller (p.finite j ω) n).map fun c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => c.fresh).getD false = true)) →
      ((∀ᶠ j in atTop, ∀ v e b, (v, e) ∈ S j → (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) → b = 0 ∨
        ((AtS p ω h m n t j fun z => v = z.frame.target) ∧ (b : ℤ) = sideLen (p.finite j ω) n (stp p ω h m n t j) .left + 1) ∧
          ∀ k, ¬ ∃ d, AtS p ω h m n t j fun z => Rel (z.frame.sideList .left) (S j) k d) ∨
      Long S fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) := by
    intro A hnf
    rcases k with - | - | k
    · refine (side_dich (A := fun j b => (b : ℤ) = sideLen (p.finite j ω) n (stp p ω h m n t j) .left + 1)
        (T := fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, 0)) hl .left A ?_).elim (fun ⟨h1, h2⟩ => ?_) fun h1 => ?_
      · filter_upwards [hnf] with j h1 w hw
        have e1 : chartInterface (p.finite j ω) (p.scale j) h m (i, false, 0) = (w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx := by
          rw [read_terminal hi 0 hw, ite_eq_right h1]; rfl
        rw [e1]
        refine ⟨fun v b hb => (left_target w).2 (.inl hb), fun v b hb => ((left_target w).1 hb).imp_right fun ⟨h2, h3⟩ => ⟨h2, ?_⟩⟩
        rw [sideLen_eq hw, h3]; rfl
      · refine .inl ?_
        filter_upwards [h1, h2] with j r1 r2 v e b he hb
        exact (r2 v e b he hb).imp_right fun h => ⟨h, r1⟩
      · exact .inr h1
    · refine (side_dich (A := fun _ _ => False)
        (T := fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, 1)) hl .right A ?_).elim (fun ⟨h1, h2⟩ => ?_) fun h1 => ?_
      · filter_upwards [hnf] with j h1 w hw
        have e1 : chartInterface (p.finite j ω) (p.scale j) h m (i, false, 1) = sideLabels w.frame .right := by
          rw [read_terminal hi 1 hw, ite_eq_right h1]; rfl
        rw [e1]
        exact ⟨fun v b hb => hb, fun v b hb => .inl hb⟩
      · exact .inl (h2.mono fun j r2 v e b he hb => .inl ((r2 v e b he hb).resolve_right fun h => h.2))
      · exact .inr h1
    · refine .inl ?_
      filter_upwards [hnf, hl] with j h1 ⟨c, w, _, _, hw⟩ v e b he hb
      rw [read_terminal hi _ hw, ite_eq_right h1] at hb
      exact (List.not_mem_nil hb).elim
  have bdy : ∀ᶠ j in atTop, ∀ w, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some w → ∀ v b,
      (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) → v ∈ w.disk.boundary := by
    filter_upwards [hl] with j ⟨c, w, h1, h2, h3⟩ w' hw v b hb
    cases h3.symm.trans hw
    have vw := valid_state h1 h2 h3
    rw [read_terminal hi k h3] at hb
    split_ifs at hb
    · rcases k with - | k
      · exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 (show (v, b) ∈ w.disk.boundary.zipIdx from hb))
      · exact (List.not_mem_nil hb).elim
    · rcases k with - | - | k
      · rcases (left_target w).1 hb with h | ⟨h, -⟩
        · exact label_mem vw h
        · exact (mem_boundary vw).2 (.inr (.inl h))
      · exact label_mem vw (s := .right) hb
      · exact (List.not_mem_nil hb).elim
  rcases H with H | ⟨A, H⟩
  · exact .apart hl H bdy
  by_cases ht : t = .start
  swap
  · have h7 : ∀ᶠ j in atTop, 0 < stp p ω h m n t j := hv.mono fun j h1 => h1.2.2.2.2 ht
    rcases two A (h7.mono fun j h1 h2 => h1.ne' h2.1) with h1 | h1
    · exact .inr (.inl (h1.mono fun j r v e b he hb => (r v e b he hb).imp_right fun h => ⟨n, t, rfl, ht, h.1.2⟩))
    · exact .inr (.inr h1)
  subst ht
  replace H : FatR p ω h m S n := by
    rcases H with H | H
    · obtain ⟨j, hj⟩ := H.exists; exact (Nat.lt_irrefl _ hj).elim
    · exact H
  have hnm : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hc)
  obtain ⟨g, hg⟩ := fresh_fixed E hnm
  -- a fresh caller
  have fr : FatF p ω h m S n → Dich S (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, false, k)) (Tgt p ω h m (.terminal n .start)) := by
    intro F
    have rd : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c →
        chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) = ([c.disk.boundary.zipIdx][k]?).getD [] := by
      filter_upwards [F.ok.live, F.fresh] with j ⟨c, h1, h2, _⟩ ⟨c', h3, h4⟩ c'' h5
      cases h1.symm.trans h3; cases h1.symm.trans h5
      obtain ⟨w, R, hw⟩ := rim_of h1 h2
      rw [read_terminal hi k (w := w) R.state, ite_eq_left ⟨rfl, by rw [h1]; simpa using h4⟩, hw]
    rcases k with - | k
    · exact F.long G (rd.mono fun j h1 c hc => by rw [h1 c hc]; rfl)
    · refine .empty ?_
      filter_upwards [rd, F.fresh] with j h1 ⟨c, h2, _⟩
      rw [h1 c h2]; rfl
  cases H with
  | none H =>
    refine .inl ?_
    filter_upwards [H.ok.live, H.run, bdy] with j ⟨c, h1, h2, _⟩ h3 h4 v e b he hb
    obtain ⟨w, R, hw⟩ := rim_of h1 h2
    have h5 := h4 w R.state v b hb
    rw [hw] at h5
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h5
    exact h3 q e ⟨c, h1, q, v, e, rfl, rfl, hq, he⟩
  | fresh H => exact fr H
  | kid H =>
    by_cases hg0 : g
    · refine fr (H.fresh G ?_)
      filter_upwards [H.ok.live, hg] with j ⟨c, h1, _⟩ h2
      rw [h1] at h2
      exact ⟨c, h1, by simpa using h2.2 hg0⟩
    · have hs0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
        filter_upwards [H.ok.live, hg] with j ⟨c, h1, _⟩ h2
        rw [h1] at h2
        simp [sourceAt, h1, P1345.source_old n h1 (by simpa [hg0] using h2)]
      rcases two A (hg.mono fun j h1 h2 => hg0 (h1.1 h2.2)) with h1 | h1
      · refine .inr (.inl ?_)
        filter_upwards [h1, H.target G hs0, H.ok.live, hs0] with j r1 r2 ⟨c, h3, h4, _⟩ h0 v e b he hb
        refine (r1 v e b he hb).imp_right fun ⟨⟨h5, _⟩, h6⟩ => ?_
        obtain ⟨w, R, hw⟩ := rim_of h3 h4
        have h5 := (AtS.iff (R.state : mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some w)).1 h5
        have hTT := R.target
        have hTe : targetAt (p.finite j ω) n = sideLen (p.finite j ω) n 0 .left + 1 := by
          have := R.per; rcases R.tgt with h | h <;> omega
        obtain ⟨k', d, h7⟩ := r2 ⟨e, c, h3, (targetAt (p.finite j ω) n).toNat, v, e, by rw [Int.toNat_of_nonneg hTT.1, hTe], rfl, by rw [h5]; exact hTT.2.2, he⟩
        exact (h6 k' ⟨d, h7⟩).elim
      · exact .inr (.inr h1)

/-- **All ports.** From some size on no common label; or every common label has the number 0 in the consumer, or it is the target of a terminal which is not
at the start; or for every N, from some size on, more than N common labels. -/
theorem port_fat (G : Good p ω h m) {i i' : ℕ} {r r' : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hi' : (mosaicRequests h)[i']? = some r') (k k' : ℕ) :
    Dich (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k'))
      (Tgt p ω h m r') := by
  have E := G.env
  have hv := E.set.legal.at hi'
  have empty : (∀ j, chartInterface (p.finite j ω) (p.scale j) h m (i', false, k') = []) →
      Dich (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k'))
        (Tgt p ω h m r') := fun h => .empty (.of_forall h)
  have jump : r'.isJump = true → Dich (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k))
      (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, k')) (Tgt p ω h m r') := fun hj =>
    .inr (.inl ((jump_dich G hi' hj k').mono fun j h v e b _ hb => .inl (h v b hb)))
  cases r' with
  | central a b => exact empty fun j => by rw [port_read hi']; rfl
  | fresh a => exact empty fun j => by rw [port_read hi']; rfl
  | sweep a t u =>
    have W : Eater p ω h m i' (.sweep a t u) t :=
      { get := hi', cen := (by rintro ⟨_, _, h⟩; cases h), fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inl rfl⟩
        cut := .sweep_first (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl
        live := (sweep_states E hi').mono fun j ⟨c, z, w, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩ }
    have H := source_seenF G hi k W
    rcases k' with - | - | k'
    · exact sweep_dich G hi' .left H (.of_forall fun j z w hz hw => by rw [read_sweep hi' 0 hz hw]; rfl)
    · exact sweep_dich G hi' .right H (.of_forall fun j z w hz hw => by rw [read_sweep hi' 1 hz hw]; rfl)
    · refine .empty ?_
      filter_upwards [sweep_states E hi'] with j ⟨c, z, w, h1, h2, h3, h4, _⟩
      rw [read_sweep hi' _ h3 h4]; rfl
  | terminal a t =>
    have hc : ¬ IsCentral (.terminal a t) := by rintro ⟨_, _, h⟩; cases h
    have hl : Live p ω h m a t := live_of E hi' hc (hv.mono fun j hj => hj.2.2.1)
    have W : Eater p ω h m i' (.terminal a t) t :=
      { get := hi', cen := hc, fre := (by rintro a h; cases h), work := ⟨hi', rfl, .inr (.inr ⟨t, rfl⟩)⟩
        cut := .stop (List.mem_of_getElem? hi'), first := .of_forall fun j => rfl, live := hl }
    exact terminal_dich G hi' k' (source_seenF G hi k W)
  | bridge a ε => exact jump rfl
  | face a ε => exact jump rfl
  | chunk a ε t u => exact jump rfl

end CriticalFK.P1338
#print axioms CriticalFK.P1338.port_fat
