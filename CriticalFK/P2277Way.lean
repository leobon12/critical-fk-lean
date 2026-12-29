import CriticalFK.P2277List

/-! P2277: the ways from one state of the exploration to a later one, down the callers (`Way`), and the piece which uses up a dart at a step of such a way (`owner`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2277
open I01 S03 P1856 P2051 P2052 P872 P873 P2045 P2138 P2129 P2246
open P865 (request_eq isRing Under Occurs)

/-- A state: a caller and the number of its next step. -/
abbrev Pos := S12.Address × ℕ

section ways
variable {x : PalmSample}

/-- One step: to the survivor, or into the disk which is cut off. -/
inductive Go (x : PalmSample) : Pos → Pos → Prop
  | on {n l e} (he : (mosaicTrace x n)[l]? = some e) : Go x (n,l) (n,l+1)
  | down {n l s e d} (he : (mosaicTrace x n)[l]? = some e) (hd : mosaicCaller x (child n s) = some d) (h : d.disk = e.child) : Go x (n,l) (child n s,0)

abbrev Way (x : PalmSample) : Pos → Pos → Prop := Relation.ReflTransGen (Go x)

theorem st_name {n : S12.Address} {c} (hc : mosaicCaller x n = some c) : St x n 0 = nameDarts x n := by
  rw [P865.nameDarts_eq hc]
  ext d
  exact ⟨fun ⟨z, hz, h⟩ => by cases (P874.requestState_zero hc).symm.trans hz; exact h, fun h => ⟨_, P874.requestState_zero hc, h⟩⟩

theorem Go.sub {p q : Pos} (h : Go x p q) : St x q.1 q.2 ⊆ St x p.1 p.2 := by
  cases h with
  | on he =>
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    obtain ⟨z, hz, -, -, -, hw⟩ := step_data hc he
    rintro d ⟨w, hw', h⟩
    exact ⟨z, hz, (state_anti hc (Nat.le_succ _) hz hw').2 h⟩
  | down he hd h =>
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    rw [st_name hd, P865.nameDarts_eq hd, h]
    exact (child_at hc he).trans (at_sub _)

theorem Way.sub {p q : Pos} (h : Way x p q) : St x q.1 q.2 ⊆ St x p.1 p.2 := by
  induction h with
  | refl => exact subset_rfl
  | tail _ h ih => exact h.sub.trans ih

theorem way_on {n : S12.Address} {l l' : ℕ} {z} (hz : mosaicState x n l' = some z) (hl : l ≤ l') : Way x (n,l) (n,l') := by
  have h := P1374.state_length (by rw [hz]; rfl : (mosaicState x n l').isSome)
  clear hz
  induction l', hl using Nat.le_induction with
  | base => exact .refl
  | succ m hm ih => exact (ih (by omega)).tail (.on (List.getElem?_eq_getElem (by omega)))

theorem way_down {m n : S12.Address} (h : Under m n) {d} (hd : mosaicCaller x n = some d) : Way x (m,0) (n,0) := by
  induction h generalizing d with
  | refl => exact .refl
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    obtain ⟨c, l, e, hc, he, hde⟩ := P865.child_step hd
    obtain ⟨z, hz, -⟩ := step_data hc he
    exact ((ih hc).trans (way_on hz (Nat.zero_le _))).tail (.down he hd hde)

/-- Seen from the end of a way: the same caller, or its whole disk lies in the first state. -/
theorem Way.shape {p q : Pos} (h : Way x p q) : (p.1 = q.1 ∧ p.2 ≤ q.2) ∨ nameDarts x q.1 ⊆ St x p.1 p.2 := by
  induction h with
  | refl => exact .inl ⟨rfl, le_rfl⟩
  | tail h1 h ih =>
    cases h with
    | on he => exact ih.imp (fun h => ⟨h.1, h.2.trans (Nat.le_succ _)⟩) id
    | down he hd h =>
      refine .inr ?_
      rw [← st_name hd]
      exact (Go.down he hd h).sub.trans (Way.sub h1)

/-- K lies below the child which step l of the caller n cuts off. -/
def Below (x : PalmSample) (n : S12.Address) (l : ℕ) (a : S12.Address) : Prop := ∃ s e, (mosaicTrace x n)[l]? = some e ∧ Under (child n s) a ∧ nameDarts x (child n s) = range e.child.dart

/-- Seen from the start of a way. -/
theorem Way.below {p q : Pos} (h : Way x p q) : (p.1 = q.1 ∧ p.2 ≤ q.2) ∨ ∃ l, p.2 ≤ l ∧ Below x p.1 l q.1 := by
  induction h with
  | refl => exact .inl ⟨rfl, le_rfl⟩
  | tail h1 h ih =>
    cases h with
    | on he => exact ih.imp (fun h => ⟨h.1, h.2.trans (Nat.le_succ _)⟩) id
    | @down n l s e d he hd h =>
      refine .inr ?_
      rcases ih with ⟨rfl, h2⟩ | ⟨l', h2, s', e', h3, h4, h5⟩
      · exact ⟨l, h2, s, e, he, .refl, by rw [P865.nameDarts_eq hd, h]⟩
      · exact ⟨l', h2, s', e', h3, h4.tail ⟨s, rfl⟩, h5⟩

theorem Below.ne {n l a} (h : Below x n l a) : n ≠ a := by
  rintro rfl
  obtain ⟨s, e, -, h, -⟩ := h
  have := h.length.1; rw [P873.child_length] at this; omega

/-- After a step. -/
theorem after_go {m : S12.Address} {j : ℕ} {q K : Pos} (g : Go x (m,j) q) (h : Way x q K) : (m = K.1 ∧ j < K.2) ∨ ∃ l, j ≤ l ∧ Below x m l K.1 := by
  cases g with
  | on he => exact h.below.imp (fun h => ⟨h.1, h.2⟩) fun ⟨l, h1, h2⟩ => ⟨l, by simp only at h1; omega, h2⟩
  | @down _ _ s e d he hd h' =>
    refine .inr ⟨j, le_rfl, s, e, he, ?_, by rw [P865.nameDarts_eq hd, h']⟩
    rcases h.below with ⟨h1, -⟩ | ⟨l, -, s', e', -, h2, -⟩
    · exact h1 ▸ .refl
    · exact .trans (.single ⟨s', rfl⟩) h2

theorem under_prefix {n a : S12.Address} (h : Under n a) : n <+: a := by
  rw [List.prefix_iff_eq_take]; exact h.length.2.symm

theorem Below.under {n l a} (h : Below x n l a) : Under n a := by
  obtain ⟨s, e, -, h, -⟩ := h; exact .trans (.single ⟨s, rfl⟩) h

theorem Below.sub {n l a c} (h : Below x n l a) (hc : mosaicCaller x a = some c) : ∃ e, (mosaicTrace x n)[l]? = some e ∧ nameDarts x a ⊆ range e.child.dart := by
  obtain ⟨s, e, h1, h, h2⟩ := h; exact ⟨e, h1, h2 ▸ (P865.under_some h hc).choose_spec.2⟩
end ways

section scene
variable {S : Scene}

/-- The state in which a piece begins. -/
abbrev Ks (S : Scene) (i : ℕ) (r : MosaicRequest) : Pos := (r.address,(pc S i r).first)

/-- A kind of piece which can be `Solid` and has a caller. -/
theorem kind_of (hF : S.Fit) {k i r} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) : Real r ∨ ∃ a ε, r = .bridge a ε := by
  rcases hs with ⟨c, u, h1, h2⟩ | ⟨a, ε, h⟩
  · exact .inl (H.real hF ((H.place u).1 ⟨c, h1, h2⟩) hc)
  · exact .inr ⟨a, ε, Option.some.inj (H.req.symm.trans h)⟩

theorem not_c {r : MosaicRequest} (h : Real r ∨ ∃ a ε, r = .bridge a ε) : ¬ P873.IsCentral r := by
  rcases h with h | ⟨a, ε, rfl⟩
  · exact P2129.not_central h
  · rintro ⟨_, _, h⟩; cases h

/-- **The frontier of a piece is the rim of the state in which it begins.** -/
theorem front_state (hF : S.Fit) {k i r} (H : Num S k i r) (hk : Real r ∨ ∃ a ε, r = .bridge a ε) : ∃ z, mosaicState S.real.sample r.address (pc S i r).first = some z ∧ front S k = z.disk.boundary := by
  have hV := (adm hF).valid i r H.2
  have jump : r.isJump = true → ∃ z, mosaicState S.real.sample r.address (pc S i r).first = some z ∧ front S k = z.disk.boundary := by
    intro hj
    obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 hj hV
    refine ⟨z, h1, ?_⟩
    unfold front; rw [H.piece]
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj <;> simp only [Option.bind_some, request_eq, h3, Option.map_some, Option.getD_some]
  rcases hk with (⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ | h) | ⟨a, ε, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    refine ⟨z, W.before, ?_⟩
    unfold front; rw [H.piece]
    have : (pc S i (.sweep n t u)).before = some z := W.before
    simp only [Option.bind_some, request_eq, this, Option.map_some, Option.getD_some]
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.2.1
    refine ⟨z, hz, ?_⟩
    unfold front; rw [H.piece]
    simp only [Option.bind_some, request_eq, hz, Option.map_some, Option.getD_some]
  · exact jump (P865.ring_jump h).1
  · exact jump rfl

/-- A piece uses up darts of the state in which it begins. -/
theorem cons_st (hF : S.Fit) {k i r} (H : Num S k i r) {d} (hd : d ∈ Cs S i r) : d ∈ St S.real.sample r.address (pc S i r).first := by
  cases r with
  | sweep n t u =>
    obtain ⟨z, w, W⟩ := H.swept hF
    exact ⟨z, W.before, (W.cons.1 hd).1⟩
  | terminal n t => exact hd
  | central t u => exact hd.elim
  | fresh n => exact hd.elim
  | _ => obtain ⟨e, -, h, -⟩ := hd; exact at_sub _ h

/-- **A piece which is solid does not begin inside of a terminal disk, nor inside of a disk which a sweep cuts off.** -/
theorem own_out (hF : S.Fit) {k i r F i' r'} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) (H' : Num S F i' r') (hne : F ≠ k)
    (h : ((∃ n t, r' = .terminal n t) ∧ St S.real.sample r.address (pc S i r).first ⊆ Cs S i' r') ∨
      ((∃ n t u, r' = .sweep n t u) ∧ ∃ l e, (pc S i' r').first ≤ l ∧ l < (pc S i' r').last ∧ (mosaicTrace S.real.sample r'.address)[l]? = some e ∧
        St S.real.sample r.address (pc S i r).first ⊆ range e.child.dart)) : False := by
  have A := adm hF
  have hsub : St S.real.sample r.address (pc S i r).first ⊆ Cs S i' r' := by
    rcases h with h | ⟨⟨n, t, u, rfl⟩, l, e, h1, h2, h3, h4⟩
    · exact h.2
    · obtain ⟨c, hc⟩ := P1118.caller_of_trace h3
      exact h4.trans fun d hd => ⟨l, h1, h2, child_at hc h3 hd⟩
  have hr' : (∃ n t u, r' = .sweep n t u) ∨ ∃ n t, r' = .terminal n t := h.symm.imp (·.1) (·.1)
  rcases hs with ⟨c, u, h1, h2⟩ | ⟨a, ε, hb⟩
  · have h3 := (H.place u).1 ⟨c, h1, h2⟩
    exact hne (apart hF H' H (H'.cons_side hF hr' (hsub (cons_st hF H (H.side_cons hF hc h3)))) h3)
  · obtain rfl := Option.some.inj (H.req.symm.trans hb)
    have hV := A.valid i _ H.2
    obtain ⟨z, e, j1, j2, j3, j4⟩ := P865.jump_before H.2 rfl hV
    obtain ⟨c, hca⟩ := P1118.caller_of_trace j2
    obtain ⟨z', hz', hv, -, hsp, -⟩ := step_data hca j2
    cases j1.symm.trans hz'
    obtain ⟨b, -, hb⟩ := P1312.mem_boundary.1 (P874.active_boundary hv.1)
    have hi : i ≠ i' := fun h => hne (K19.member_unique hF H'.1 (h ▸ H.1))
    have hd : z.disk.dart b ∈ St S.real.sample (MosaicRequest.bridge a ε).address (pc S i (.bridge a ε)).first := ⟨z, j1, b, rfl⟩
    have g := (A.apart i _ i' r' H.2 H'.2 hi).1
    refine Set.disjoint_left.1 g (?_ : z.disk.dart b ∈ _) ?_
    · unfold MosaicPiece.ownedDarts
      rw [request_eq]
      refine ⟨⟨z, j3, b, rfl⟩, fun e' he' => ?_⟩
      rw [show (readMosaicPiece S.real.sample S.real.scale (rq S) S.real.marks i (.bridge a ε)).events = [e] from j4] at he'
      obtain rfl := List.mem_singleton.1 he'
      exact ⟨fun h => hsp.slot _ (.inl h) hb, fun h => hsp.slot _ (.inr h) hb⟩
    · rcases h with ⟨⟨n, t, rfl⟩, h⟩ | ⟨⟨n, t, u, rfl⟩, l, e', h1, h2, h3, h4⟩
      · obtain ⟨w, hw, h5⟩ := h hd
        unfold MosaicPiece.ownedDarts
        rw [request_eq]
        simp only [show (readMosaicPiece S.real.sample S.real.scale (rq S) S.real.marks i' (.terminal n t)).after = some w from hw, Option.map_some, Option.getD_some]
        exact h5
      · unfold MosaicPiece.ownedDarts
        rw [request_eq]
        refine ⟨e', ?_, h4 hd⟩
        change e' ∈ ((mosaicTrace S.real.sample n).drop (pc S i' (.sweep n t u)).first).take ((pc S i' (.sweep n t u)).last - (pc S i' (.sweep n t u)).first)
        refine List.mem_of_getElem? (i := l - (pc S i' (.sweep n t u)).first) ?_
        rw [List.getElem?_take, List.getElem?_drop, ite_eq_left (by omega), Nat.add_sub_cancel' h1]
        exact h3
end scene
end CriticalFK.P2277
