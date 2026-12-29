import CriticalFK.P2276Splice

/-! P2276: which piece does a step above the piece k. `Above`: the step l of the caller n comes before k, or cuts off a disk in which k works. `owner`: a piece which uses up a dart of this step, not
in the disk which the step cuts off, is this step itself or a sweep which contains it. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2276
open I01 S03 P1856 P2051 P2052 P2129 P2246 P872 P873
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

abbrev Trc (S : Scene) (n : S12.Address) := mosaicTrace S.real.sample n
abbrev Stt (S : Scene) (n : S12.Address) (l : ℕ) := mosaicState S.real.sample n l

/-- Kinds of the pieces which use up darts. -/
def Jump (r : MosaicRequest) : Prop := isRing r = true ∨ ∃ a ε, r = .bridge a ε

/-- What a piece uses up. -/
theorem cons_kind {i r d} (hd : d ∈ Cs S i r) :
    ((∃ n a b, r = .sweep n a b) ∧ ∃ l, (pc S i r).first ≤ l ∧ l < (pc S i r).last ∧ d ∈ At S.real.sample r.address l) ∨
    ((∃ n a, r = .terminal n a) ∧ d ∈ St S.real.sample r.address (pc S i r).first) ∨
    (Jump r ∧ ∃ e, (Trc S r.address)[(pc S i r).first]? = some e ∧ d ∈ At S.real.sample r.address (pc S i r).first ∧ d ∉ range e.child.dart) := by
  cases r with
  | sweep n a b => exact .inl ⟨⟨_, _, _, rfl⟩, hd⟩
  | terminal n a => exact .inr (.inl ⟨⟨_, _, rfl⟩, hd⟩)
  | fresh n => exact hd.elim
  | central a b => exact hd.elim
  | bridge n ε => obtain ⟨e, h1, h2, h3⟩ := hd; exact .inr (.inr ⟨.inr ⟨_, _, rfl⟩, e, h1, h2, h3⟩)
  | face n ε => obtain ⟨e, h1, h2, h3⟩ := hd; exact .inr (.inr ⟨.inl rfl, e, h1, h2, h3⟩)
  | chunk n ε a b => obtain ⟨e, h1, h2, h3⟩ := hd; exact .inr (.inr ⟨.inl rfl, e, h1, h2, h3⟩)

theorem cons_not_central {i r d} (hd : d ∈ Cs S i r) : ¬ P874.IsCentral r := by rintro ⟨a, b, rfl⟩; exact hd

/-- The piece k, and a dart of its own. -/
structure Own (S : Scene) (k i₀ : ℕ) (r₀ : MosaicRequest) (d₀ : TutteSide S.map) : Prop where
  num : Num S k i₀ r₀
  notCentral : ¬ P874.IsCentral r₀
  mem : d₀ ∈ St S.real.sample r₀.address (pc S i₀ r₀).first
  sub : Cs S i₀ r₀ ⊆ St S.real.sample r₀.address (pc S i₀ r₀).first
  /-- k does not work inside of a sweep or a terminal disk. -/
  off : ∀ {E i r}, Num S E i r → E ≠ k → ∀ {l e}, (Trc S r.address)[l]? = some e → d₀ ∈ range e.child.dart → (pc S i r).first ≤ l →
    ((∃ n a, r = .terminal n a) ∨ ((∃ n a b, r = .sweep n a b) ∧ l < (pc S i r).last)) → False

theorem child_state {n l e} (he : (Trc S n)[l]? = some e) : range e.child.dart ⊆ St S.real.sample n l := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  exact (child_at hc he).trans (at_sub _)

theorem st_anti {n l l'} (h : l ≤ l') : St S.real.sample n l' ⊆ St S.real.sample n l := by
  rintro d ⟨z, hz, hd⟩
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  have hl := P1374.state_length (by rw [hz]; rfl)
  rcases h.eq_or_lt with rfl | h'
  · exact ⟨z, hz, hd⟩
  obtain ⟨w, hw, -⟩ := step_data hc (List.getElem?_eq_getElem (show l < (mosaicTrace S.real.sample n).length by omega))
  exact ⟨w, hw, (state_anti hc h hw hz).2 hd⟩

/-- **Every piece with a triangle, and every bridge, has a dart of its own.** -/
theorem own_of (hF : S.Fit) {k} (hs : Solid S k) (hc : ¬ Central S k) : ∃ i r d, Own S k i r d := by
  have A := adm hF
  rcases hs with ⟨a, u, rfl, hu⟩ | ⟨n, ε, hr⟩
  · obtain ⟨i, r, H, h⟩ := num_of_flag hu
    have hc' : ∀ a b, r ≠ .central a b := by rintro a b rfl; exact hc ⟨a, b, H.req⟩
    have hd := H.side_cons hF hc' h
    have hsub : Cs S i r ⊆ St S.real.sample r.address (pc S i r).first := fun d hd => by
      rcases cons_kind hd with ⟨-, l, h1, -, h3⟩ | ⟨-, h⟩ | ⟨-, e, -, h, -⟩
      · exact st_anti h1 (at_sub _ h3)
      · exact h
      · exact at_sub _ h
    refine ⟨i, r, _, H, fun ⟨a, b, h⟩ => hc' a b h, hsub hd, hsub, fun {E i' r'} H' hne {l e} he hd' hl hk => ?_⟩
    obtain ⟨c, hca⟩ := P1118.caller_of_trace he
    have h1 : .inl u ∈ Cs S i' r' := by
      rcases hk with ⟨n, a, rfl⟩ | ⟨⟨n, a, b, rfl⟩, h2⟩
      · exact st_anti hl (child_state he hd')
      · exact ⟨l, hl, h2, child_at hca he hd'⟩
    refine hne (apart hF H' H (H'.cons_side hF ?_ h1) h)
    rcases hk with ⟨n, a, rfl⟩ | ⟨⟨n, a, b, rfl⟩, -⟩
    · exact .inr ⟨_, _, rfl⟩
    · exact .inl ⟨_, _, _, rfl⟩
  · obtain ⟨i, H⟩ := num_of_request hr
    have hV := A.valid i _ H.2
    obtain ⟨z, e, h1, h2, h3, h4⟩ := P865.jump_before H.2 rfl hV
    obtain ⟨c, hca⟩ := P1118.caller_of_trace h2
    obtain ⟨z', hz', hv, hx, hsp, -⟩ := step_data hca h2
    cases h1.symm.trans hz'
    obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (P874.active_boundary hv.1)
    refine ⟨i, _, z.disk.dart d, H, (by rintro ⟨a, b, h⟩; cases h), ⟨z, h1, ⟨d, rfl⟩⟩, fun d hd => ?_, fun {E i' r'} H' hne {l e'} he hd' hl hk => ?_⟩
    · obtain ⟨e, -, h, -⟩ := hd; exact at_sub _ h
    · have hii : i' ≠ i := fun h => hne (K19.member_unique hF H'.1 (h ▸ H.1))
      refine disjoint_left.1 (A.apart i' r' i _ H'.2 H.2 hii).1 (show z.disk.dart d ∈ _ from ?_) ?_
      · unfold MosaicPiece.ownedDarts
        rw [request_eq]
        rcases hk with ⟨n', a, rfl⟩ | ⟨⟨n', a, b, rfl⟩, h5⟩
        · obtain ⟨w, hw, h6⟩ := st_anti hl (child_state he hd')
          have : (pc S i' (.terminal n' a)).after = some w := hw
          simp only [this, Option.map_some, Option.getD_some]; exact h6
        · refine ⟨e', ?_, hd'⟩
          refine List.mem_iff_getElem?.2 ⟨l - (pc S i' (.sweep n' a b)).first, ?_⟩
          change (((Trc S n').drop (pc S i' (.sweep n' a b)).first).take ((pc S i' (.sweep n' a b)).last - (pc S i' (.sweep n' a b)).first))[_]? = _
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' hl]
          exact he
      · unfold MosaicPiece.ownedDarts
        rw [request_eq]
        refine ⟨⟨z, h3, ⟨d, rfl⟩⟩, fun e₁ he₁ => ?_⟩
        rw [h4, List.mem_singleton] at he₁
        subst he₁
        exact ⟨fun h => hsp.slot _ (.inl h) hd, fun h => hsp.slot _ (.inr h) hd⟩

section above
variable {k i₀ : ℕ} {r₀ : MosaicRequest} {d₀ : TutteSide S.map}

/-- The step l of the caller n comes before the piece r₀, or cuts off a disk in which this piece works, or comes before such a step. -/
def Above (S : Scene) (i₀ : ℕ) (r₀ : MosaicRequest) (n : S12.Address) (l : ℕ) : Prop :=
  (n = r₀.address ∧ l < (pc S i₀ r₀).first) ∨
    ∃ s m e, Under (child n s) r₀.address ∧ (Trc S n)[m]? = some e ∧ nameDarts S.real.sample (child n s) = range e.child.dart ∧ (∃ c, mosaicCaller S.real.sample (child n s) = some c) ∧ l ≤ m

theorem Above.under {n l} (h : Above S i₀ r₀ n l) : Under n r₀.address := by
  rcases h with ⟨rfl, -⟩ | ⟨s, m, e, h, -⟩
  · exact .refl
  · exact .head ⟨s, rfl⟩ h

/-- The darts of k lie in the state after the step, or in the disk which the step cuts off. -/
theorem low {n l} (h : Above S i₀ r₀ n l) {d} (hd : d ∈ St S.real.sample r₀.address (pc S i₀ r₀).first) :
    d ∈ St S.real.sample n l ∧ ∀ e, (Trc S n)[l]? = some e → d ∈ At S.real.sample n l → d ∈ range e.child.dart := by
  rcases h with ⟨rfl, h⟩ | ⟨s, m, e, h, he, hn, ⟨c, hc⟩, hl⟩
  · refine ⟨st_anti h.le hd, fun e he h' => ?_⟩
    obtain ⟨c, hc⟩ := P1118.caller_of_trace he
    exact absurd hd (disjoint_left.1 (at_st hc h) h')
  · have h1 : d ∈ range e.child.dart := by
      rw [← hn]
      obtain ⟨z, hz, -⟩ := id hd
      obtain ⟨c', hc'⟩ := P1118.caller_of_state hz
      exact (P865.under_some h hc').choose_spec.2 (st_sub hc' _ hd)
    refine ⟨st_anti hl (child_state he h1), fun e' he' h' => ?_⟩
    obtain ⟨c0, hc0⟩ := P1118.caller_of_trace he
    obtain rfl : l = m := by
      by_contra hne; exact disjoint_left.1 (at_disj hc0 hne) h' (child_at hc0 he h1)
    cases he.symm.trans he'
    exact h1

/-- **The piece which does a step above k.** -/
theorem Own.owner (hF : S.Fit) (O : Own S k i₀ r₀ d₀) {n l e} (hA : Above S i₀ r₀ n l) (he : (Trc S n)[l]? = some e) {d} (h1 : d ∈ At S.real.sample n l)
    (h2 : d ∉ range e.child.dart) {E i r} (H : Num S E i r) (hd : d ∈ Cs S i r) :
    E ≠ k ∧ r.address = n ∧ (((∃ n a b, r = .sweep n a b) ∧ (pc S i r).first ≤ l ∧ l < (pc S i r).last) ∨ (Jump r ∧ (pc S i r).first = l)) := by
  have A := adm hF
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  have hne : E ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (H.1.symm.trans O.num.1)
    obtain rfl := Option.some.inj (H.2.symm.trans O.num.2)
    exact h2 ((low hA (O.sub hd)).2 e he h1)
  have hd0 := (low hA O.mem).1
  have occ : Occurs (rq S) n := ⟨r₀, List.mem_of_getElem? O.num.2, O.notCentral, hA.under⟩
  have occ' : Occurs (rq S) r.address := ⟨r, List.mem_of_getElem? H.2, cons_not_central hd, .refl⟩
  have hK := cons_kind hd
  -- the caller of the piece
  obtain ⟨c', hc', hdn⟩ : ∃ c', mosaicCaller S.real.sample r.address = some c' ∧ d ∈ nameDarts S.real.sample r.address := by
    have key : ∀ m, d ∈ St S.real.sample r.address m → ∃ c', mosaicCaller S.real.sample r.address = some c' ∧ d ∈ nameDarts S.real.sample r.address := fun m hm => by
      obtain ⟨z, hz, -⟩ := id hm
      obtain ⟨c', hc'⟩ := P1118.caller_of_state hz
      exact ⟨c', hc', st_sub hc' _ hm⟩
    rcases hK with ⟨-, l, -, -, h⟩ | ⟨-, h⟩ | ⟨-, e, -, h, -⟩
    · exact key _ (at_sub _ h)
    · exact key _ h
    · exact key _ (at_sub _ h)
  have hn : n = r.address := by
    by_contra hnn
    rcases P865.nest A.unique occ occ' hc hc' with h | h | h
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hnn h
      · obtain ⟨c₁, hc₁, h3⟩ := P865.under_some hw hc'
        obtain ⟨m, e', he', -, h4, h5⟩ := P865.child_darts hc₁
        have h6 : d ∈ range e'.child.dart := h4 ▸ h3 hdn
        obtain rfl : l = m := by
          by_contra hne; exact disjoint_left.1 (at_disj hc hne) h1 (h5 h6)
        cases he.symm.trans he'
        exact h2 h6
    · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hnn h.symm
      · obtain ⟨c₁, hc₁, h3⟩ := P865.under_some hw hc
        obtain ⟨m, e', he', -, h4, h5⟩ := P865.child_darts hc₁
        have h6 : d ∈ range e'.child.dart := h4 ▸ h3 (st_sub hc _ (at_sub _ h1))
        have h7 : d₀ ∈ range e'.child.dart := h4 ▸ h3 (st_sub hc _ hd0)
        rcases hK with ⟨hs, l', g1, g2, g3⟩ | ⟨ht, g⟩ | ⟨-, e₁, g1, g2, g3⟩
        · obtain rfl : l' = m := by
            by_contra hne; exact disjoint_left.1 (at_disj hc' hne) g3 (h5 h6)
          exact O.off H hne he' h7 g1 (.inr ⟨hs, g2⟩)
        · refine O.off H hne he' h7 ?_ (.inl ht)
          by_contra hlt; exact disjoint_left.1 (at_st hc' (not_le.1 hlt)) (h5 h6) g
        · have h8 : (pc S i r).first = m := by
            by_contra hne; exact disjoint_left.1 (at_disj hc' hne) g2 (h5 h6)
          rw [h8] at g1
          cases he'.symm.trans g1
          exact g3 h6
    · exact disjoint_left.1 h (st_sub hc _ (at_sub _ h1)) hdn
  subst hn
  refine ⟨hne, rfl, ?_⟩
  rcases hK with ⟨hs, l', g1, g2, g3⟩ | ⟨ht, g⟩ | ⟨hj, e₁, g1, g2, g3⟩
  · obtain rfl : l' = l := by
      by_contra hne; exact disjoint_left.1 (at_disj hc hne) g3 h1
    exact .inl ⟨hs, g1, g2⟩
  · exfalso
    have h5 : (pc S i r).first ≤ l := by
      by_contra hlt; exact disjoint_left.1 (at_st hc (not_le.1 hlt)) h1 g
    rcases hA with ⟨hn, h6⟩ | ⟨s, m, e', h, he', hn, ⟨c₁, hc₁⟩, hl⟩
    · have hii : i ≠ i₀ := fun h => hne (K19.member_unique hF H.1 (h ▸ O.num.1))
      have hS := A.separate i r i₀ r₀ H.2 O.num.2 hii
      obtain ⟨n, a, rfl⟩ := ht
      have hlast : (pc S i₀ r₀).first ≤ (pc S i₀ r₀).last := by
        have hV := A.valid i₀ r₀ O.num.2
        cases r₀ with
        | sweep => exact (O.num.swept hF).choose_spec.choose_spec.lt.le
        | terminal => exact le_rfl
        | fresh => exact le_rfl
        | central => exact le_rfl
        | _ => simp only [readMosaicPiece]; split <;> simp
      have : (pc S i₀ r₀).last ≤ (pc S i (.terminal n a)).first ∨ (∃ n, r₀ = .fresh n) := by
        unfold MosaicPiece.Separate at hS
        rw [request_eq, request_eq] at hS
        cases r₀ with
        | central a b => exact absurd ⟨a, b, rfl⟩ O.notCentral
        | fresh n => exact .inr ⟨n, rfl⟩
        | terminal b t => exact absurd hn hS
        | _ => exact .inl (hS hn.symm)
      rcases this with h7 | ⟨n, rfl⟩
      · omega
      · exact absurd h6 (Nat.not_lt_zero _)
    · obtain ⟨z, hz, -⟩ := id O.mem
      obtain ⟨c₂, hc₂⟩ := P1118.caller_of_state hz
      have h7 : d₀ ∈ range e'.child.dart := hn ▸ (P865.under_some h hc₂).choose_spec.2 (st_sub hc₂ _ O.mem)
      exact O.off H hne he' h7 (h5.trans hl) (.inl ht)
  · refine .inr ⟨hj, ?_⟩
    by_contra hne; exact disjoint_left.1 (at_disj hc hne) g2 h1
end above
end CriticalFK.P2276
