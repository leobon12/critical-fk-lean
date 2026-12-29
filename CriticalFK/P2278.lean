import CriticalFK.P2246Plan

/-! P2278: **death of a label** (`P2246.Gap3`). What an older piece uses up does not lie in the disk in which k works (`old_out`), so it is not on the frontier of k. A triangle
whose base is on the frontier of k lies outside of this disk, so its piece does not use up the base (`base_kept`), which therefore stands on an output port. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2278
open I01 S03 P1856 P2051 P2052 P872 P873 P2045 P2138 P2129 P2246
open P865 (request_eq isRing Under)

variable {S : Scene}

/-- The darts of the disk in which the piece begins to work. -/
def Fr (S : Scene) (i : ℕ) (r : MosaicRequest) : Darts S.real.sample := St S.real.sample r.address (pc S i r).first

/-- A piece ends after it begins. -/
theorem jump_le {i r} (h : r.isJump = true) : (pc S i r).first ≤ (pc S i r).last := by
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h
  all_goals
    simp only [readMosaicPiece]
    split
    · exact le_rfl
    · exact Nat.le_succ _

/-- A sweep or a terminal of the same caller which begins before k ends before k begins. -/
theorem ends_before (hF : S.Fit) {F i r k i' r'} (H : Num S F i r) (H' : Num S k i' r') (hi : i ≠ i') (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t)
    (hr' : (∃ n t u, r' = .sweep n t u) ∨ (∃ n t, r' = .terminal n t) ∨ r'.isJump = true) (hn : r.address = r'.address) (hl : (pc S i r).first < (pc S i' r').first) :
    (∃ n t u, r = .sweep n t u) ∧ (pc S i r).last ≤ (pc S i' r').first := by
  have hs := (adm hF).separate i r i' r' H.2 H'.2 hi
  have h1 : (∃ n t, r' = .terminal n t) ∨ (pc S i' r').first ≤ (pc S i' r').last := by
    rcases hr' with ⟨n, t, u, rfl⟩ | h | h
    · obtain ⟨z, w, W⟩ := H'.swept hF; exact .inr W.lt.le
    · exact .inl h
    · exact .inr (jump_le h)
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩
  · refine ⟨⟨_, _, _, rfl⟩, ?_⟩
    have key : ((pc S i (.sweep n t u)).last ≤ (pc S i' r').first ∨ (pc S i' r').last ≤ (pc S i (.sweep n t u)).first ∨
        (false = true ∧ r'.isJump = true ∧ (pc S i (.sweep n t u)).first = (pc S i' r').first ∧ ((pc S i (.sweep n t u)).outerStop ≤ (pc S i' r').outerStart ∨
          (pc S i' r').outerStop ≤ (pc S i (.sweep n t u)).outerStart))) → (¬ ∃ n t, r' = .terminal n t) → (pc S i (.sweep n t u)).last ≤ (pc S i' r').first := by
      rintro (h | h | h) ht
      · exact h
      · have := h1.resolve_left ht; exact absurd (hl.trans_le (this.trans h)) (lt_irrefl _)
      · cases h.1
    rcases hr' with ⟨n', t', u', rfl⟩ | ⟨n', t', rfl⟩ | h
    · exact key (hs hn) (by simp)
    · exact hs hn
    · cases r' <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h <;> exact key (hs hn) (by simp)
  · exfalso
    have key : (pc S i' r').last ≤ (pc S i (.terminal n t)).first → (¬ ∃ n t, r' = .terminal n t) → False := fun h ht =>
      absurd (hl.trans_le ((h1.resolve_left ht).trans h)) (lt_irrefl _)
    rcases hr' with ⟨n', t', u', rfl⟩ | ⟨n', t', rfl⟩ | h
    · exact key (hs hn.symm) (by simp)
    · exact hs hn
    · cases r' <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at h <;> exact key (hs hn.symm) (by simp)

/-! ### The frontier -/
/-- The frontier of a piece is the rim of the disk in which it begins. -/
theorem front_mem (hF : S.Fit) {k i r} (H : Num S k i r) {t : Fl S} (h : label S t ∈ front S k) : bs S.map t ∈ Fr S i r ∧ .inl t ∉ Fr S i r := by
  have hV := (adm hF).valid i r H.2
  have key : ∀ {o : Option (PeelState S.map)}, o = mosaicState S.real.sample r.address (pc S i r).first → front S k = (o.map (·.disk.boundary)).getD [] →
      bs S.map t ∈ Fr S i r ∧ .inl t ∉ Fr S i r := by
    intro o ho hf
    rw [hf] at h
    cases o with
    | none => simp at h
    | some z =>
      have f := P1118.state_fit ho.symm
      obtain ⟨h1, h2⟩ := (bd_iff f.exact f.injective).1 h
      exact ⟨⟨z, ho.symm, h1⟩, fun ⟨z', hz', h3⟩ => by cases ho.trans hz'; exact h2 h3⟩
  have hf : front S k = match r with
      | .terminal _ _ => ((pc S i r).after.map (·.disk.boundary)).getD []
      | _ => ((pc S i r).before.map (·.disk.boundary)).getD [] := by
    unfold front; rw [H.piece]; simp only [Option.bind_some, request_eq]; cases r <;> rfl
  cases r with
  | terminal a t => exact key (o := (pc S i (.terminal a t)).after) rfl hf
  | sweep a t u => exact key (o := (pc S i (.sweep a t u)).before) rfl hf
  | fresh a => exact key (o := (pc S i (.fresh a)).before) rfl hf
  | central t u => exact key (o := (pc S i (.central t u)).before) rfl hf
  | bridge a ε => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact key (h3.trans h1.symm) hf
  | face a ε => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact key (h3.trans h1.symm) hf
  | chunk a ε t u => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact key (h3.trans h1.symm) hf

/-! ### What a piece uses up -/
/-- Pieces which use up darts. -/
def Eats (r : MosaicRequest) : Prop := Real r ∨ ∃ a ε, r = .bridge a ε

theorem eats_of {i r} {d} (h : d ∈ Cs S i r) : Eats r := by
  rcases sweep_or r with (h' | h') | ⟨a, rfl⟩ | h' | ⟨a, b, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, b, c, rfl⟩
  · exact .inl (.inl h')
  · exact .inl (.inr (.inl h'))
  · exact h.elim
  · exact .inr h'
  · exact h.elim
  · exact .inl (.inr (.inr rfl))
  · exact .inl (.inr (.inr rfl))

theorem Eats.central {r} (h : Eats r) : ¬ P874.IsCentral r := by
  rcases h with h | ⟨a, ε, rfl⟩
  · exact not_central h
  · rintro ⟨t, u, h⟩; cases h

theorem Eats.occurs {k i r} (h : Eats r) (H : Num S k i r) : P865.Occurs (rq S) r.address := ⟨r, List.mem_of_getElem? H.2, h.central, .refl⟩

theorem jump_cons {i r} (h : isRing r = true ∨ ∃ a ε, r = .bridge a ε) {d} : d ∈ Cs S i r ↔ ∃ e, (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = some e ∧
    d ∈ At S.real.sample r.address (pc S i r).first \ range e.child.dart := by
  rcases h with h | ⟨a, ε, rfl⟩
  · exact ring_cons h
  · exact Iff.rfl

/-- A piece works in its disk. -/
theorem cons_fr (hF : S.Fit) {k i r} (H : Num S k i r) {c} (hc : mosaicCaller S.real.sample r.address = some c) {d} (h : d ∈ Cs S i r) : d ∈ Fr S i r := by
  have hv := (adm hF).valid i r H.2
  have key : ∀ l, (pc S i r).first ≤ l → d ∈ At S.real.sample r.address l → d ∈ Fr S i r := by
    rintro l hl hd
    obtain ⟨z, hz, h1⟩ := at_sub _ hd
    have hz0 : (mosaicState S.real.sample r.address (pc S i r).first).isSome := by
      rcases Nat.eq_zero_or_pos (pc S i r).first with h0 | h0
      · rw [h0, P874.requestState_zero hc]; rfl
      · obtain ⟨m, hm⟩ : ∃ m, (pc S i r).first = m + 1 := ⟨(pc S i r).first - 1, by omega⟩
        obtain ⟨-, e, -, he, -, -⟩ := hd
        have := (List.getElem?_eq_some_iff.1 he).1
        obtain ⟨-, -, -, -, -, hw⟩ := step_data hc (List.getElem?_eq_getElem (show m < (mosaicTrace S.real.sample r.address).length by omega))
        rw [hm, hw]; rfl
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hz0
    exact ⟨w, hw, (state_anti hc hl hw hz).2 h1⟩
  rcases eats_of h with (⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ | hr) | hr
  · obtain ⟨l, h1, -, h2⟩ := h; exact key l h1 h2
  · exact h
  · obtain ⟨e, -, h1, -⟩ := (jump_cons (.inl hr)).1 h; exact key _ le_rfl h1
  · obtain ⟨e, -, h1, -⟩ := (jump_cons (.inr hr)).1 h; exact key _ le_rfl h1

/-- **A label which a piece uses up**: its base is used up, its triangle lies outside. -/
theorem uses_cons (hF : S.Fit) {F v} (h : Uses S F v) : ∃ i r t, Num S F i r ∧ label S t = v ∧ bs S.map t ∈ Cs S i r := by
  rcases h with ⟨y, n, h⟩ | h
  · obtain ⟨t, rfl⟩ := slot_base hF F y n v h
    obtain ⟨i, r, H, hr⟩ := num_of_slot h
    exact ⟨i, r, t, H, rfl, ((H.slot_iff hF hr t).1 ⟨y, n, h⟩).1⟩
  · obtain ⟨i, r, z, e, H, hj, -, -, h3, h4, -, h5, h6, h7⟩ := jump_state hF h
    have f := P1118.state_fit h3
    obtain ⟨t, rfl⟩ := rim_base f.exact h5
    obtain ⟨c, hc⟩ := P1118.caller_of_trace h4
    obtain ⟨z', hz', -, -, hs, hw⟩ := step_data hc h4
    cases h3.symm.trans hz'
    have fa := P1118.state_fit hw
    have fc := P1118.child_fit h4
    obtain ⟨h8, h9⟩ := (bd_iff f.exact f.injective).1 h5
    refine ⟨i, r, t, H, rfl, (jump_cons ?_).2 ⟨e, h4, ⟨z, e, h3, h4, h8, fun h => h6 ?_⟩, fun h => h7 ?_⟩⟩
    · cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;> first | exact .inl rfl | exact .inr ⟨_, _, rfl⟩
    · exact (bd_iff fa.exact fa.injective).2 ⟨h, fun h' => h9 (hs.after h')⟩
    · exact (bd_iff fc.exact fc.injective).2 ⟨h, fun h' => h9 (hs.child h')⟩

/-- The active edge belongs to a bridge. -/
theorem bridge_owns (hF : S.Fit) {k i a ε} (H : Num S k i (.bridge a ε)) : ∃ d, d ∈ (pc S i (.bridge a ε)).ownedDarts ∧ d ∈ Cs S i (.bridge a ε) := by
  obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before H.2 rfl ((adm hF).valid i _ H.2)
  obtain ⟨c, hc⟩ := P1118.caller_of_trace h2
  obtain ⟨z', hz', hv, hx, hs, -⟩ := step_data hc h2
  cases h1.symm.trans hz'
  obtain ⟨t, ht⟩ := rim_base hx (P874.active_boundary hv.1)
  have f := P1118.state_fit h1
  have h5 := ((bd_iff f.exact f.injective).1 (show sideNumber (bs S.map t) ∈ z.disk.boundary from ht ▸ P874.active_boundary hv.1)).1
  have h6 : bs S.map t ∉ range e.child.dart := fun h => hs.slot _ (.inl h) ht
  have h7 : bs S.map t ∉ range e.after.disk.dart := fun h => hs.slot _ (.inr h) ht
  refine ⟨bs S.map t, ?_, (jump_cons (.inr ⟨a, ε, rfl⟩)).2 ⟨e, h2, ⟨z, e, h1, h2, h5, h7⟩, h6⟩⟩
  unfold MosaicPiece.ownedDarts
  rw [request_eq]
  refine ⟨⟨z, h3, h5⟩, fun e' he' => ?_⟩
  rw [h4, List.mem_singleton] at he'
  exact he' ▸ ⟨h6, h7⟩

/-- No piece with a triangle and no bridge works in a disk which lies as a whole in another piece. -/
theorem not_inside (hF : S.Fit) {F i r k i' r'} (H : Num S F i r) (H' : Num S k i' r') (hne : F ≠ k) (hk : Solid S k) (hr' : ¬ P874.IsCentral r')
    (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) {A : Darts S.real.sample} (h1 : A ⊆ Cs S i r) (h2 : A ⊆ (pc S i r).ownedDarts)
    (h3 : nameDarts S.real.sample r'.address ⊆ A) : False := by
  have hi : i ≠ i' := fun h => hne (K19.member_unique hF H.1 (h ▸ H'.1))
  obtain ⟨c, hc⟩ := P865.caller_of ((adm hF).valid i' r' H'.2) hr'
  have sub : ∀ {d}, d ∈ Cs S i' r' → d ∈ A := fun h => h3 (st_sub hc _ (cons_fr hF H' hc h))
  rcases hk with ⟨a, t, rfl, ht⟩ | ⟨a, ε, hb⟩
  · have g := (H'.place t).1 ⟨a, rfl, ht⟩
    exact hne (apart hF H H' (H.cons_side hF hr (h1 (sub (H'.side_cons hF (fun t u h => hr' ⟨t, u, h⟩) g)))) g)
  · obtain rfl := Option.some.inj (H'.req.symm.trans hb)
    obtain ⟨d, h4, h5⟩ := bridge_owns hF H'
    exact disjoint_left.1 ((adm hF).apart i r i' _ H.2 H'.2 hi).1 (h2 (sub h5)) h4

/-- **What an older piece uses up does not lie in the disk of k.** -/
theorem old_out (hF : S.Fit) {F i r k i' r'} (H : Num S F i r) (H' : Num S k i' r') (hk : Solid S k) (hr' : ¬ P874.IsCentral r')
    (h1 : r.address <+: r'.address) (h2 : r.address = r'.address → (pc S i r).first < (pc S i' r').first) {d} (hd : d ∈ Cs S i r) (hd' : d ∈ Fr S i' r') : False := by
  have A := adm hF
  have hv := A.valid i r H.2
  have hv' := A.valid i' r' H'.2
  have hr := eats_of hd
  obtain ⟨c, hc⟩ := P865.caller_of hv hr.central
  obtain ⟨c', hc'⟩ := P865.caller_of hv' hr'
  have hne : F ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (H.1.symm.trans H'.1)
    obtain rfl := Option.some.inj (H.2.symm.trans H'.2)
    exact lt_irrefl _ (h2 rfl)
  have hi : i ≠ i' := fun h => hne (K19.member_unique hF H.1 (h ▸ H'.1))
  by_cases hn : r.address = r'.address
  · have hl := h2 hn
    have hn' : r'.address = r.address := hn.symm
    unfold Fr at hd'
    rw [hn'] at hd'
    have kr : (∃ n t u, r' = .sweep n t u) ∨ (∃ n t, r' = .terminal n t) ∨ r'.isJump = true := by
      rcases hk with ⟨a, t, rfl, ht⟩ | ⟨a, ε, hb⟩
      · rcases H'.real hF ((H'.place t).1 ⟨a, rfl, ht⟩) (fun t u h => hr' ⟨t, u, h⟩) with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (P865.ring_jump h).1)
      · obtain rfl := Option.some.inj (H'.req.symm.trans hb); exact .inr (.inr rfl)
    -- the steps of F come before the first step of k
    rcases hr with (g | g | g) | g
    · obtain ⟨⟨n, t, u, rfl⟩, h3⟩ := ends_before hF H H' hi (.inl g) kr hn hl
      obtain ⟨l, -, g2, g3⟩ := hd
      exact disjoint_left.1 (at_st hc (g2.trans_le h3)) g3 hd'
    · obtain ⟨⟨n, t, u, rfl⟩, h3⟩ := ends_before hF H H' hi (.inr g) kr hn hl
      obtain ⟨_, _, g⟩ := g; cases g
    all_goals
      obtain ⟨e, -, g1, -⟩ := (jump_cons (by first | exact .inl g | exact .inr g)).1 hd
      exact disjoint_left.1 (at_st hc hl) g1 hd'
  · have hO' : P865.Occurs (rq S) r'.address := ⟨r', List.mem_of_getElem? H'.2, hr', .refl⟩
    rcases P865.nest A.unique (hr.occurs H) hO' hc hc' with h | h | h
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hn h
      obtain ⟨c₁, hc₁, h3⟩ := P865.under_some hw hc'
      obtain ⟨l, e, he, -, h4, h5⟩ := P865.child_darts hc₁
      rw [h4] at h3
      have h6 : d ∈ range e.child.dart := h3 (st_sub hc' _ hd')
      rcases hr with (⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ | g) | g
      · obtain ⟨l', g1, g2, g3⟩ := id hd
        obtain rfl : l' = l := by by_contra hl; exact disjoint_left.1 (at_disj hc hl) g3 (h5 h6)
        refine not_inside hF H H' hne hk hr' (.inl ⟨_, _, _, rfl⟩) (fun x hx => ⟨l', g1, g2, h5 hx⟩) (fun x hx => ?_) h3
        unfold MosaicPiece.ownedDarts
        rw [request_eq]
        refine ⟨e, ?_, hx⟩
        have : (pc S i (.sweep n t u)).events = ((mosaicTrace S.real.sample n).drop (pc S i (.sweep n t u)).first).take ((pc S i (.sweep n t u)).last - (pc S i (.sweep n t u)).first) := rfl
        rw [this]
        refine List.mem_of_getElem? (i := l' - (pc S i (.sweep n t u)).first) ?_
        rw [List.getElem?_take_of_lt (Nat.sub_lt_sub_right g1 g2), List.getElem?_drop, Nat.add_sub_cancel' g1]; exact he
      · have h7 : (pc S i (.terminal n t)).first ≤ l := by
          by_contra hl; exact disjoint_left.1 (at_st hc (not_le.1 hl)) (h5 h6) hd
        have h8 : range e.child.dart ⊆ Cs S i (.terminal n t) := fun x hx => by
          obtain ⟨z, hz, h9⟩ := at_sub _ (h5 hx)
          obtain ⟨w, hw, -⟩ := (show d ∈ St S.real.sample n (pc S i (.terminal n t)).first from hd)
          exact ⟨w, hw, (state_anti hc h7 hw hz).2 h9⟩
        refine not_inside hF H H' hne hk hr' (.inr ⟨_, _, rfl⟩) h8 (fun x hx => ?_) h3
        obtain ⟨w, hw, h9⟩ := h8 hx
        have : (pc S i (.terminal n t)).after = some w := hw
        unfold MosaicPiece.ownedDarts
        rw [request_eq]
        simp only [this, Option.map_some, Option.getD_some]; exact h9
      all_goals
        obtain ⟨e', he', g1, g2⟩ := (jump_cons (by first | exact .inl g | exact .inr g)).1 hd
        obtain rfl : (pc S i r).first = l := by by_contra hl; exact disjoint_left.1 (at_disj hc hl) g1 (h5 h6)
        cases he.symm.trans he'
        exact g2 h6
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hn h.symm
      · have a1 := child_length r'.address s
        have a2 := (P865.Under.length hw).1
        have a3 := h1.length_le
        omega
    · exact disjoint_left.1 h (st_sub hc _ (cons_fr hF H hc hd)) (st_sub hc' _ hd')

/-- The two root disks have no dart in common. -/
theorem roots_apart {x : PalmSample} {n : S12.Address} {c} (hc : mosaicCaller x n = some c) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  rw [(P865.root_darts hp).1, (P865.root_darts hp).2]; exact (P874.central_split x hp).1

/-- **A triangle outside of the disk of k whose base lies in this disk**: its own piece does not use up the base. -/
theorem base_kept (hF : S.Fit) {k i r a i' r'} (H : Num S k i r) (hk : Solid S k) (H' : Num S a i' r') {t : Fl S} (ht : Side (P1856.rawSides (pc S i' r')) t)
    (h1 : bs S.map t ∈ Fr S i r) (h2 : .inl t ∉ Fr S i r) (hb : bs S.map t ∈ Cs S i' r') : False := by
  have A := adm hF
  have ha := eats_of hb
  have hs : .inl t ∈ Cs S i' r' := H'.side_cons hF (fun t u h => ha.central ⟨t, u, h⟩) ht
  obtain ⟨c', hc'⟩ := P865.caller_of (A.valid i' r' H'.2) ha.central
  have b1 := cons_fr hF H' hc' hb
  have s1 := cons_fr hF H' hc' hs
  obtain ⟨z, hz, -⟩ := id h1
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  -- the piece works below k
  have low : Under r.address r'.address → (r.address = r'.address → (pc S i r).first ≤ (pc S i' r').first) → False := by
    intro h h3
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
    · obtain ⟨w, hw, h4⟩ := s1
      rw [← h] at hw
      exact h2 ⟨z, hz, (state_anti hc (h3 h) hz hw).2 h4⟩
    · obtain ⟨c₁, hc₁, h4⟩ := P865.under_some hw hc'
      obtain ⟨l, e, he, -, h5, h6⟩ := P865.child_darts hc₁
      rw [h5] at h4
      have h7 : (pc S i r).first ≤ l := by
        by_contra hl; exact disjoint_left.1 (at_st hc (not_le.1 hl)) (h6 (h4 (st_sub hc' _ b1))) h1
      obtain ⟨w, hw, h8⟩ := at_sub _ (h6 (h4 (st_sub hc' _ s1)))
      exact h2 ⟨z, hz, (state_anti hc h7 hz hw).2 h8⟩
  by_cases hr : P874.IsCentral r
  · obtain ⟨u, v, rfl⟩ := hr
    rcases P865.under_root r'.address with h | h
    · exact low h fun _ => Nat.zero_le _
    · obtain ⟨c₀, hc₀, h3⟩ := P865.under_some h hc'
      exact disjoint_left.1 (roots_apart hc₀) (st_sub hc _ h1) (h3 (st_sub hc' _ b1))
  · rcases P865.nest A.unique ⟨r, List.mem_of_getElem? H.2, hr, .refl⟩ (ha.occurs H') hc hc' with h | h | h
    · by_cases h3 : r.address = r'.address → (pc S i r).first ≤ (pc S i' r').first
      · exact low h h3
      · push Not at h3
        exact old_out hF H' H hk hr (h3.1 ▸ List.prefix_rfl) (fun _ => h3.2) hb h1
    · by_cases h3 : r.address = r'.address
      · by_cases h4 : (pc S i r).first ≤ (pc S i' r').first
        · exact low (h3 ▸ .refl) fun _ => h4
        · exact old_out hF H' H hk hr (h3 ▸ List.prefix_rfl) (fun _ => not_le.1 h4) hb h1
      · refine old_out hF H' H hk hr ?_ (fun h => absurd h.symm h3) hb h1
        have := (P865.Under.length h).2
        exact this ▸ List.take_prefix _ _
    · exact disjoint_left.1 h (st_sub hc _ h1) (st_sub hc' _ b1)

/-- **`P2246.Gap3`: death of a label.** -/
theorem Gap3_of : CriticalFK.P2246.Gap3 := by
  intro _ S hF _
  constructor
  · rintro F k v ⟨p, q, hp, hq, h1, h2⟩ hk hu hv
    obtain ⟨i, r, t, H, rfl, hb⟩ := uses_cons hF hu
    obtain ⟨i', r', H', rfl⟩ := num_of_piece hq
    obtain rfl := Option.some.inj (H.piece.symm.trans hp)
    rw [request_eq, request_eq] at h1 h2
    refine old_out hF H H' hk ?_ h1 h2 hb (front_mem hF H' hv).1
    rintro ⟨a, b, rfl⟩
    exact central_first ⟨a, b, H'.req⟩ F ⟨_, _, hp, hq, by rw [request_eq, request_eq]; exact h1, by rw [request_eq, request_eq]; exact h2⟩
  · intro k a t hk ha hv
    obtain ⟨i', r', H', h1⟩ := num_of_flag ha
    have hK : ∃ i r, Num S k i r := by
      rcases hk with ⟨c, u, rfl, hu⟩ | ⟨_, _, hb⟩
      · obtain ⟨i, r, H, -⟩ := num_of_flag hu; exact ⟨i, r, H⟩
      · obtain ⟨i, H⟩ := num_of_request hb; exact ⟨i, _, H⟩
    obtain ⟨i, r, H⟩ := hK
    obtain ⟨h2, h3⟩ := front_mem hF H hv
    rcases H'.used_or_open hF h1 with h4 | ⟨y, p, h4⟩
    · exact (base_kept hF H hk H' h1 h2 h3 h4).elim
    · exact ⟨y, p, t, ha, h4⟩

end CriticalFK.P2278
#print axioms CriticalFK.P2278.Gap3_of
