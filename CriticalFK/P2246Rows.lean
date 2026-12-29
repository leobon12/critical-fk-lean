import CriticalFK.P2246Defs
import CriticalFK.K19Bridges

/-! P2246: the labels which a jump uses up are seen in the rows of the raw block: all its input positions are 0 (`takes_same`). Kinds and order of the pieces are the same in both scenes. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2246
open I01 P1856 P2051 P2052 P2247 P2129
open P865 (request_eq)

section kinds
variable {S S' : Scene}

theorem kind_get (h : S.data = S'.data) {k : ℕ} {r} (hr : request S k = some r) : ∃ r', request S' k = some r' ∧ requestKind r = requestKind r' := by
  have h1 := kind_eq h k
  rw [hr] at h1
  obtain ⟨r', h2, h3⟩ := Option.map_eq_some_iff.1 h1.symm
  exact ⟨r', h2, h3.symm⟩

theorem central_iff (h : S.data = S'.data) {k : ℕ} (H : Central S k) : Central S' k := by
  obtain ⟨t, u, hr⟩ := H
  obtain ⟨r', h1, h2⟩ := kind_get h hr
  cases r' <;> first | exact ⟨_, _, h1⟩ | (simp [requestKind] at h2)
theorem sweep_iff (h : S.data = S'.data) {k : ℕ} (H : Sweep S k) : Sweep S' k := by
  obtain ⟨a, t, u, hr⟩ := H
  obtain ⟨r', h1, h2⟩ := kind_get h hr
  cases r' <;> first | exact ⟨_, _, _, h1⟩ | (simp [requestKind] at h2)
theorem bridge_iff (h : S.data = S'.data) {k : ℕ} (H : Bridge S k) : Bridge S' k := by
  obtain ⟨a, t, hr⟩ := H
  obtain ⟨r', h1, h2⟩ := kind_get h hr
  cases r' <;> first | exact ⟨_, _, h1⟩ | (simp [requestKind] at h2)
theorem ring_iff (h : S.data = S'.data) {k : ℕ} (H : Ring S k) : Ring S' k := by
  rcases H with ⟨a, t, hr⟩ | ⟨a, ε, t, u, hr⟩
  · obtain ⟨r', h1, h2⟩ := kind_get h hr
    cases r' <;> first | exact .inl ⟨_, _, h1⟩ | (simp [requestKind] at h2)
  · obtain ⟨r', h1, h2⟩ := kind_get h hr
    cases r' <;> first | exact .inr ⟨_, _, _, _, h1⟩ | (simp [requestKind] at h2)
theorem door_iff (h : S.data = S'.data) {k : ℕ} {c} (H : Door S k c) : Door S' k c := by
  rcases H with ⟨H, hc⟩ | H | H | H
  · exact .inl ⟨sweep_iff h H, hc⟩
  · exact .inr (.inl (bridge_iff h H))
  · exact .inr (.inr (.inl (ring_iff h H)))
  · exact .inr (.inr (.inr (central_iff h H)))

theorem piece_get (h : S.data = S'.data) {k p} (hp : S.piece k = some p) : ∃ p', S'.piece k = some p' := by
  obtain ⟨i, r, H, -⟩ := num_of_piece hp
  obtain ⟨r', h1, -⟩ := kind_get h H.req
  obtain ⟨i', H'⟩ := num_of_request h1
  exact ⟨_, H'.piece⟩

theorem elder_iff (h : S.data = S'.data) (hL : Linked S S') {D k : ℕ} : Elder S D k ↔ Elder S' D k := by
  constructor
  · rintro ⟨p, q, h1, h2, h3⟩
    obtain ⟨p', h1'⟩ := piece_get h h1
    obtain ⟨q', h2'⟩ := piece_get h h2
    exact ⟨p', q', h1', h2', (hL _ _ _ _ _ _ h1 h2 h1' h2').1.1 h3⟩
  · rintro ⟨p', q', h1', h2', h3⟩
    obtain ⟨p, h1⟩ := piece_get h.symm h1'
    obtain ⟨q, h2⟩ := piece_get h.symm h2'
    exact ⟨p, q, h1, h2, (hL _ _ _ _ _ _ h1 h2 h1' h2').1.2 h3⟩
end kinds

section takes
variable {S : Scene}

/-- What a jump finds, and the labels which it uses up. -/
theorem jump_state (hF : S.Fit) {F v : ℕ} (h : Takes S F v) : ∃ i r z e, Num S F i r ∧ r.isJump = true ∧ (pc S i r).before = some z ∧ (pc S i r).events = [e] ∧
    mosaicState S.real.sample r.address (pc S i r).first = some z ∧ (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e ∧ IsPeelEvent S.real.sample.2.1 z e ∧
    v ∈ z.disk.boundary ∧ v ∉ e.after.disk.boundary ∧ v ∉ e.child.boundary := by
  obtain ⟨hk, y, p, h⟩ := h
  have key : ∀ {i r}, Num S F i r → r.isJump = true → ((∃ a ε, r = .bridge a ε) ∨ P865.isRing r = true) → ∃ i r z e, Num S F i r ∧ r.isJump = true ∧ (pc S i r).before = some z ∧ (pc S i r).events = [e] ∧
      mosaicState S.real.sample r.address (pc S i r).first = some z ∧ (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e ∧ IsPeelEvent S.real.sample.2.1 z e ∧
      v ∈ z.disk.boundary ∧ v ∉ e.after.disk.boundary ∧ v ∉ e.child.boundary := by
    intro i r H hj hk
    have hV := (adm hF).valid i r H.2
    obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before H.2 hj hV
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h2
    obtain ⟨z', hz', hv, -, -, -⟩ := P872.step_data hc h2
    cases h1.symm.trans hz'
    refine ⟨i, r, z, e, H, hj, h3, h4, h1, h2, hv, ?_⟩
    have hin : ∃ q, (v,q) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]?).getD [] := by
      rw [H.ports] at h
      simp only [Bool.false_eq_true, ite_false] at h
      unfold MosaicPiece.inputs at h
      rw [request_eq] at h
      rcases hk with ⟨a, ε, rfl⟩ | hk
      · simp only [h3, h4, List.head?_cons, List.getElem?_map] at h
        cases h5 : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]? with
        | none => simp [h5] at h
        | some l =>
          simp only [h5, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at h
          obtain ⟨⟨v', q⟩, h6, h7, -⟩ := h
          exact ⟨q, by simpa [← h7] using h6⟩
      · cases r <;> simp only [P865.isRing, Bool.false_eq_true] at hk <;> simp only [h3, h4, List.head?_cons] at h <;> split_ifs at h <;>
          first | exact ⟨_, h⟩ | (exact absurd h (by simp))
    obtain ⟨q, hq⟩ := hin
    obtain ⟨-, h5, h6⟩ := (fresh_iff z _ y v q).1 hq
    rw [List.mem_append, not_or] at h6
    refine ⟨?_, h6⟩
    rcases P1649.mem_sideLabels.1 h5 with ⟨-, rfl⟩ | ⟨g, -, h7⟩
    · exact P874.active_boundary hv.1
    · exact (P1649.mem_boundary hv.1).2 (.inr (.inr ⟨_, g, h7⟩))
  rcases hk with ⟨a, ε, hr⟩ | ⟨a, ε, hr⟩ | ⟨a, ε, t, u, hr⟩
  · obtain ⟨i, H⟩ := num_of_request hr; exact key H rfl (.inl ⟨_, _, rfl⟩)
  · obtain ⟨i, H⟩ := num_of_request hr; exact key H rfl (.inr rfl)
  · obtain ⟨i, H⟩ := num_of_request hr; exact key H rfl (.inr rfl)

/-- An input port shows labels of the frontier. -/
theorem takes_front (hF : S.Fit) {F v : ℕ} (h : Takes S F v) : v ∈ front S F := by
  obtain ⟨i, r, z, e, H, hj, h1, -, -, -, -, h2, -⟩ := jump_state hF h
  unfold front
  rw [H.piece]
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;> simp only [Option.bind_some, request_eq, h1, Option.map_some, Option.getD_some] <;> exact h2

/-- The step at a face leaves every slot but the active one. -/
theorem face_left {x : PalmSample} {z : PeelState (mp x)} {e : PeelEvent (mp x)} (hv : IsPeelEvent x.2.1 z e) {s runs} (hs : e.step = .face s runs) {v : ℕ}
    (h : v ∈ z.disk.boundary) (ha : v ≠ z.frame.active) : v ∈ e.after.disk.boundary := by
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hs; subst hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  cases ins with
  | bridge => exact h5.elim
  | face s' k xs o =>
    change S08.faceSlots _ _ _ _ _ = _ at h4
    rw [P160.face_eq] at h4
    refine (P1649.mem_boundary hv.2.1).2 ?_
    dsimp only at h4 ⊢
    have h6 := (P1649.mem_boundary hv.1).1 h
    split_ifs at h4 with h0 h1 h2 h3
    · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      rw [← Option.some.inj h4]
      rcases h6 with h6 | h6 | ⟨τ, g, h6⟩
      · exact absurd h6 ha
      · exact .inr (.inl (by cases s' <;> exact h6))
      · have h7 := List.mem_of_getElem? h6
        by_cases hτ : τ = s'
        · subst hτ
          have hne : z.frame.sideList τ ≠ [] := List.ne_nil_of_mem h7
          rw [List.getLast?_eq_some_getLast hne] at ha'
          rw [← List.dropLast_append_getLast hne, List.mem_append, List.mem_singleton, Option.some.inj ha'] at h7
          rcases h7 with h7 | h7
          · obtain ⟨g', h8⟩ := List.mem_iff_getElem?.1 h7
            exact .inr (.inr ⟨τ, g', by cases τ <;> exact h8⟩)
          · exact .inl (by cases τ <;> exact h7)
        · exact .inr (.inr ⟨τ, g, by cases τ <;> cases s' <;> first | exact h6 | exact absurd rfl hτ⟩)
    · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
      rw [← Option.some.inj h4]
      rcases h6 with h6 | h6 | ⟨τ, g, h6⟩
      · exact absurd h6 ha
      · exact .inr (.inl (by cases s' <;> exact h6))
      · have h7 := List.mem_of_getElem? h6
        by_cases hτ : τ = s'
        · subst hτ
          obtain ⟨g', h8⟩ := List.mem_iff_getElem?.1 (List.mem_append_left xs.dropLast h7)
          exact .inr (.inr ⟨τ, g', by cases τ <;> exact h8⟩)
        · exact .inr (.inr ⟨τ, g, by cases τ <;> cases s' <;> first | exact h6 | exact absurd rfl hτ⟩)

/-- All positions of a jump are 0. -/
theorem zero_pos (hF : S.Fit) {F y v p : ℕ} (hk : Bridge S F ∨ Ring S F) (h : (v,p) ∈ port S F false y) : p = 0 := by
  obtain ⟨i, r, z, e, H, hj, h1, h2, h3, h4, hv, h5, h6, h7⟩ := jump_state hF ⟨hk, y, p, h⟩
  rw [H.ports] at h
  simp only [Bool.false_eq_true, ite_false] at h
  unfold MosaicPiece.inputs at h
  rw [request_eq] at h
  have ring : P865.isRing r = true → (v,p) ∈ ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]?).getD [] → p = 0 := by
    intro hr h
    obtain ⟨z', e', s, runs, φ, L⟩ := H.sliced hF hr
    cases h4.symm.trans L.trace
    cases h3.symm.trans L.state
    by_contra hp
    obtain ⟨-, h8, -⟩ := (fresh_iff z _ y v p).1 h
    rcases P1649.mem_sideLabels.1 h8 with ⟨h9, -⟩ | ⟨g, -, h9⟩
    · exact hp h9
    · exact h6 (face_left hv L.face h5 (P1649.active_side hv.1.2.1 h9))
  cases r with
  | bridge a ε =>
    simp only [h1, h2, List.head?_cons, List.getElem?_map] at h
    cases h5 : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[y]? with
    | none => simp [h5] at h
    | some l =>
      simp only [h5, Option.map_some, Option.getD_some, List.mem_map, Prod.mk.injEq] at h
      obtain ⟨_, -, -, h⟩ := h; exact h.symm
  | face => simp only [h1, h2, List.head?_cons] at h; split_ifs at h <;> first | exact ring rfl h | (exact absurd h (by simp))
  | chunk => simp only [h1, h2, List.head?_cons] at h; split_ifs at h <;> first | exact ring rfl h | (exact absurd h (by simp))
  | _ => simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
end takes

section two
variable {S S' : Scene}

/-- An output port is a part of the rim. -/
theorem out_rim (S : Scene) {k y v p : ℕ} (h : (v,p) ∈ port S k true y) : (v,p) ∈ P2051.rim S k y := by
  obtain ⟨-, i, hi, -⟩ := port_mem h
  cases hr : (rq S)[i]? with
  | none =>
    exfalso
    have h0 : (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = none := by
      have hr' : (mosaicRequests S.code.key.requests)[i]? = none := hr
      simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hr']
    unfold P2051.port at h
    rw [show member S k = some i from hi] at h
    simp only [Option.map_some, Option.getD_some, chartInterface, h0, List.not_mem_nil] at h
  | some r =>
    have H : Num S k i r := ⟨hi, hr⟩
    rw [H.ports, ite_eq_left rfl] at h
    rw [H.rim, request_eq]
    cases r with
    | face | chunk =>
      unfold MosaicPiece.outputs at h
      rw [request_eq] at h
      cases ha : (pc S i _).after <;> rw [ha] at h
      · simp at h
      · match y with
        | 0 => exact (List.mem_filter.1 h).1
        | 1 => exact h
        | y + 2 => simp at h
    | _ => exact h

/-- **The label at an open place which a jump uses up in S' is used up by this jump in S.** -/
theorem takes_same (hF : S.Fit) (hF' : S'.Fit) (hD : S.data = S'.data) {η Z N} (T : Twins S S' η Z N) {a : Spot} {u : Fl S} {u' : Fl S'}
    (h : S.flag a = some u) (h' : S'.flag a = some u') (ho : ∃ y p, Open S' a y p) {F : ℕ} (H : Takes S' F (label S' u')) : Takes S F (label S u) := by
  obtain ⟨y, q, u₁, h1, h2⟩ := ho
  obtain rfl := Option.some.inj (h'.symm.trans h1)
  obtain ⟨hk, y', p, h3⟩ := H
  obtain rfl := zero_pos hF' hk h3
  -- the same place of the same rim in S
  obtain ⟨u₂, h4, h5⟩ := ((T.rigid a.1).rim a.2.1 a.2.2 y q).2 ⟨u', h', out_rim S' h2⟩
  obtain rfl := Option.some.inj (h.symm.trans h4)
  have hz := (mem_values (rev := transportReversed (port S' a.1 true y) (port S' F false y'))).2 ⟨_, _, _, h2, h3, rfl⟩
  obtain ⟨j, r, g1, g2⟩ := row_of hF' (K19.plain_of hF') hz
  obtain ⟨j', -, g3, g4⟩ := row_same hD.symm j
  obtain ⟨g5, g6⟩ := row_back hF (g3.trans g1)
  rw [g4, g2] at g6
  obtain ⟨v, a₀, b₀, k1, k2, k3⟩ := mem_values.1 g6
  have hk' : Bridge S F ∨ Ring S F := hk.imp (bridge_iff hD.symm) (ring_iff hD.symm)
  obtain rfl := zero_pos hF hk' k2
  obtain rfl : q = a₀ := by split_ifs at k3 <;> push_cast at k3 <;> omega
  obtain rfl := T.facts.portOne _ _ _ _ _ (out_rim S k1) h5
  exact ⟨hk', y', 0, k2⟩
end two
end CriticalFK.P2246
