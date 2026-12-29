import CriticalFK.P1629Compiler
import CriticalFK.P1649Loc

/-! P1805: `P1629.Gap9`. A slot of a row passes from the rim of a caller to the rim of its child number `n`: the child is cut off by one designated
bridge, the same in all realizations (`first_born`, `SameWalk.born`), and the two places differ by an affine expression. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1805
open I01 P865 P873 P872 P1649 P1514
open P866 (AffineOn)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {a : S12.Address} {s v : ℕ}

/-! ### Addresses -/

theorem under_append {a : S12.Address} (h : a ≠ []) (l : S12.Address) : Under a (a ++ l) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton l s ih =>
    refine ih.tail ⟨s, ?_⟩
    rw [child, ite_eq_right (by simp [h]), List.append_assoc]

theorem under_prefix {a b : S12.Address} (h : a ≠ []) (hp : a <+: b) : Under a b := by
  obtain ⟨l, rfl⟩ := hp; exact under_append h l

theorem next_cases (a : S12.Address) (n : ℕ) : (a = [] ∧ n = 0) ∨ ∃ s, a ++ [n] = child a s := by
  by_cases h : a = []
  · subst h
    rcases n with _ | n
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨n, by simp [child]⟩
  · exact .inr ⟨n, by simp [child, h]⟩

/-! ### Places on the rim -/

theorem rim_place {p : ℕ} (h : Rim x a p v) : v ∈ P866.rim x a ∧ P866.rimPos x a v = p := by
  obtain ⟨d, hd, h⟩ := h
  have hr : P866.rim x a = d.disk.boundary := by simp [P866.rim, hd]
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨hr ▸ List.mem_of_getElem? h, ?_⟩
  rw [P866.rimPos, hr, ← h2, (P656.boundary_nodup _ (caller_valid d hd).1).idxOf_getElem]

theorem place_rim (h : v ∈ P866.rim x a) : ∃ p, Rim x a p v := by
  unfold P866.rim at h
  cases hd : mosaicCaller x a with
  | none => simp [hd] at h
  | some d =>
    rw [hd] at h
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 h
    exact ⟨p, d, hd, hp⟩

theorem rim_length : ((P866.rim x a).length : ℤ) = P965.rimLen x a := by
  unfold P866.rim P965.rimLen
  cases mosaicCaller x a <;> rfl

theorem rim_bd (h : v ∈ P866.rim x a) : Bd x a 0 v := by
  obtain ⟨p, d, hd, hp⟩ := place_rim h
  exact ⟨_, P874.requestState_zero hd, List.mem_of_getElem? hp⟩

/-- The difference of the two places: `D` change of the side, `S` source, `R` perimeter, `k` perimeter of the child, `b` place before the source. -/
def jump (σ : F14.Side) (b : Prop) (D S R k : ℤ) : ℤ :=
  match σ with
  | .left => D - 1 - S + (if b then R else 0)
  | .right => k - S - D - (if b then 0 else R)

/-- **One sample.** -/
theorem place_step (hc : ∃ d, mosaicCaller x (child a s) = some d) (hv : v ∈ P866.rim x a) (hL : Lies x (child a s) v) :
    ∃ e σ k, (mosaicTrace x a)[birthStep x a s]? = some e ∧ e.step = .bridge σ k ∧ v ∈ P866.rim x (child a s) ∧
      P866.rimPos x (child a s) v - P866.rimPos x a v =
        jump σ (P866.rimPos x a v < P866.sourceAt x a) (P965.sideLen x a (birthStep x a s) σ - P965.sideLen x a 0 σ) (P866.sourceAt x a)
          (P866.rim x a).length (P866.rim x (child a s)).length := by
  obtain ⟨d, hd⟩ := id hc
  obtain ⟨e0, c0, hc0, he0, -⟩ := birth_data hd
  have H : Alive x a := ⟨⟨c0, hc0⟩, by have := (List.getElem?_eq_some_iff.1 he0).1; omega⟩
  obtain ⟨R, T, S, F⟩ := start_of H caller_valid
  obtain ⟨p, hp⟩ := place_rim hv
  obtain ⟨e, he, h1, h2, h3⟩ := child_rel H hc
  have hb0 := rim_bd hv
  obtain ⟨p', hp'⟩ := ((h1 v hL).1 0 (Nat.zero_le _) hb0).2
  have hsrc : P866.sourceAt x a = S := F.src_eq
  rcases hs : e.step with ⟨σ, k⟩ | ⟨σ, r⟩
  swap
  · exact absurd hb0 (h2 σ r hs 0 v hL)
  obtain ⟨k1, -, k3, k4⟩ := h3 σ k hs
  obtain ⟨hk, hon⟩ := (k4 p' v).1 hp'
  obtain ⟨o1, o2⟩ := hon.old H (Nat.zero_le _) (hb0.imp fun _ h => h.1)
  have hon0 := o2 (o1.1 hb0)
  refine ⟨e, σ, k, he, hs, (rim_place hp').1, ?_⟩
  have hlen : ((P866.rim x (child a s)).length : ℤ) = k := by
    simp only [P866.rim, hd, Option.map_some, Option.getD_some, k3 d hd]
  rw [(rim_place hp').2, (rim_place hp).2, hsrc, hlen, rim_length, F.rim_eq]
  have g1 := F.hT; have g2 := F.hS; have g3 := F.len; have g4 := F.cyc
  cases σ with
  | left =>
    simp only [ite_true] at hon0
    obtain ⟨g5, g6⟩ := (F.left _ _).1 hon0
    have g7 := F.inj hp g6
    simp only [jump]
    rcases Nat.lt_or_ge (T + R - 1 - (P965.sideLen x a (birthStep x a s) .left - 1 - p')) R with h | h
    · rw [Nat.mod_eq_of_lt h] at g7
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at g7
      split_ifs <;> omega
  | right =>
    simp only [reduceCtorEq, ite_false] at hon0
    obtain ⟨g5, g6⟩ := (F.right _ _).1 hon0
    have g7 := F.inj hp g6
    simp only [jump]
    rcases Nat.lt_or_ge (T + 1 + (P965.sideLen x a (birthStep x a s) .right - k + p')) R with h | h
    · rw [Nat.mod_eq_of_lt h] at g7
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)] at g7
      split_ifs <;> omega

/-! ### All realizations -/

/-- The slot of a row lies in the disk of every caller above its consumer. -/
theorem slot_lies {q : P866.Row} (hq : q.In c) (hx : c.Realized x P m) {b : S12.Address} (hb : b ≠ []) (hp : b <+: q.address c) :
    (∃ d, mosaicCaller x b = some d) ∧ Lies x b (P866.slot c q x P m) := by
  have A := adm_of hx.1
  obtain ⟨g, -, -, hcons, -⟩ := P866.row_origin hq hx
  obtain ⟨hf, -⟩ := P866.port_kind hcons
  have hw := P866.wit_mem hq hx
  unfold P866.pairs at hw
  obtain ⟨u, hu, hw⟩ := List.mem_flatMap.1 hw
  obtain ⟨t, ht, hw⟩ := List.mem_map.1 hw
  obtain ⟨ht, hut⟩ := List.mem_filter.1 ht
  have hut : t.1 = u.1 := of_decide_eq_true hut
  have hsl : P866.slot c q x P m = t.1 := by rw [P866.slot, ← hw, hut]
  unfold P866.Row.address at hp
  cases hr : (P866.reqs c)[q.consumer.1]? with
  | none => rw [hr] at hp; exact absurd (List.prefix_nil.1 hp) hb
  | some r =>
    rw [hr] at hp
    have hp : b <+: r.address := hp
    have hnc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; exact hb (List.prefix_nil.1 hp)
    obtain ⟨d', hd'⟩ := caller_of (A.valid _ _ hr) hnc
    obtain ⟨w, hw1, hw2⟩ := outer_label (y := q.consumer.2.2) A hr hnc (l := t.1) (b := t.2) (by rw [← hf]; exact ht)
    obtain ⟨d, hd, hsub⟩ := under_some (under_prefix hb hp) hd'
    exact ⟨⟨d, hd⟩, w, hsub hw1, hw2.trans hsl.symm⟩

theorem roots_apart {d} (hd : mosaicCaller x a = some d) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := cut_of hd
  rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1

/-- The step number `i` of `a` cuts off the child in one realization: a designated jump. -/
theorem first_born (hx : c.Realized x P m) (hC : Chains c) (hocc : Occurs (P866.reqs c) (child a s)) (ha : Occurs (P866.reqs c) a) :
    ∃ i r, (P866.reqs c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧ P866.Born c x P m i (child a s) := by
  have A := adm_of hx.1
  obtain ⟨_, _, i1, t, hi1, -⟩ := hC _ hocc
  obtain ⟨S, J, hS⟩ := hC a ha
  obtain ⟨d, hd, -⟩ := A.darts hi1
  obtain ⟨e, c0, hc0, he, hde, hN, hsub, -⟩ := birth_data hd
  obtain ⟨j, hj, hjl⟩ := birth_step A hi1 hS (l := birthStep x a s) (hN ▸ hsub)
  obtain ⟨_, _, -, hch⟩ := hS
  obtain ⟨r, hr, hju, hra⟩ := (chain_ledger A.toFine hch).2.2.2.2.1 j hj
  obtain ⟨z, e', -, h2, -, h4⟩ := jump_before hr hju (A.valid _ _ hr)
  rw [← firstAt_eq hr, hra, hjl] at h2
  obtain rfl := Option.some.inj (h2.symm.trans he)
  have hpc : P866.piece c x P m j = some (readMosaicPiece x P (P866.reqs c) m j r) := by
    rw [P866.piece, pieces_get, pieceAt, hr]; rfl
  exact ⟨j, r, hr, hju, hra, e', d, by simp [P866.jumpEvent, hpc, h4], hd, by rw [hde]⟩

/-- The designated jump number `i` of `a` cuts off the child: its step and the state before it. -/
theorem born_at (hx : c.Realized x P m) {i : ℕ} {r} (hi : (P866.reqs c)[i]? = some r) (hj : r.isJump = true) (ha : r.address = a)
    (hB : P866.Born c x P m i (child a s)) (hv : v ∈ P866.rim x (child a s)) :
    ∃ e, (mosaicTrace x a)[birthStep x a s]? = some e ∧ P866.jumpEvent c x P m i = some e ∧
      ∀ σ, P866.sideLen ((P866.piece c x P m i).bind (·.before)) σ = P965.sideLen x a (birthStep x a s) σ := by
  subst ha
  have A := adm_of hx.1
  obtain ⟨e, d, hev, hd, hk⟩ := hB
  obtain ⟨z, e', h1, h2, h3, h4⟩ := jump_before hi hj (A.valid _ _ hi)
  have hpc : P866.piece c x P m i = some (readMosaicPiece x P (P866.reqs c) m i r) := by
    rw [P866.piece, pieces_get, pieceAt, hi]; rfl
  obtain rfl : e' = e := by simpa [P866.jumpEvent, hpc, h4] using hev
  obtain ⟨e0, c0, hc0, he0, hde, hN, hsub, -⟩ := birth_data hd
  have hvd : v ∈ d.disk.boundary := by simpa [P866.rim, hd] using hv
  have hstep : (readMosaicPiece x P (P866.reqs c) m i r).first = birthStep x r.address s := by
    by_contra hne
    obtain ⟨w, -, hw⟩ := P1312.mem_boundary.1 hvd
    obtain ⟨w', -, hw'⟩ := P1312.mem_boundary.1 ((boundary_perm hk v).1 hvd)
    have hww := P656.sideNumber_injective (hw.trans hw'.symm)
    have g1 : d.disk.dart w ∈ At x r.address (readMosaicPiece x P (P866.reqs c) m i r).first := child_at hc0 h2 ⟨w', hww.symm⟩
    exact Set.disjoint_left.1 (at_disj hc0 hne) g1 (hsub (by rw [← hN, nameDarts_eq hd]; exact ⟨w, rfl⟩))
  refine ⟨e', hstep ▸ h2, hev, fun σ => ?_⟩
  rw [hpc, Option.bind_some, h3, sideLen_eq (z := z) (by rw [← hstep]; exact h1)]
  rfl

theorem Gap9_of : CriticalFK.P1629.Gap9 := by
  intro c hN hS hLi hLe q hq a n hpre hon
  have hne : a ++ [n] ≠ [] := by simp
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨fun x P m h => (hex ⟨x, P, m, h⟩).elim, .empty (fun x P m h => hex ⟨x, P, m, h⟩) _⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  have hap : a <+: q.address c := (List.prefix_append _ _).trans hpre
  rcases next_cases a n with ⟨rfl, rfl⟩ | ⟨s, hs⟩
  · -- the red root is no child of the blue one
    obtain ⟨⟨d, hd⟩, w, hw, hwv⟩ := slot_lies hq h0 hne hpre
    obtain ⟨p, hp⟩ := place_rim (hon x0 P0 m0 h0)
    obtain ⟨w', hw', hwv'⟩ := hp.lies
    obtain rfl := P656.sideNumber_injective (hwv.trans hwv'.symm)
    exact absurd hw (Set.disjoint_left.1 (roots_apart hd) hw')
  rw [hs] at hpre hne ⊢
  -- the request of the consumer
  obtain ⟨r, hr, hra⟩ : ∃ r ∈ P866.reqs c, child a s <+: r.address := by
    have hp := hpre
    unfold P866.Row.address at hp
    cases h : (P866.reqs c)[q.consumer.1]? with
    | none => rw [h] at hp; exact absurd (List.prefix_nil.1 hp) hne
    | some r => rw [h] at hp; exact ⟨r, List.mem_of_getElem? h, hp⟩
  have hocc : Occurs (P866.reqs c) (child a s) :=
    ⟨r, hr, by rintro ⟨_, _, rfl⟩; exact hne (List.prefix_nil.1 hra), under_prefix hne hra⟩
  have hlies := fun x P m (hx : c.Realized x P m) => slot_lies hq hx hne hpre
  have hstep := fun x P m (hx : c.Realized x P m) => place_step (hlies x P m hx).1 (hon x P m hx) (hlies x P m hx).2
  refine ⟨fun x P m hx => (hstep x P m hx).choose_spec.choose_spec.choose_spec.2.2.1, ?_⟩
  have hKs : P866.Known c (child a s) := ⟨r, hr, hra⟩
  obtain ⟨i, r', hi, hju, hra', hB0⟩ := first_born h0 hN.chains hocc (hocc.up (.single ⟨s, rfl⟩))
  have hborn := fun x P m (hx : c.Realized x P m) => born_at hx hi hju hra'
    (((hS.1 _ _ _ _ _ _ h0 hx).born i r' _ hi hju hKs).1 hB0) (hstep x P m hx).choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨e0, he0, hj0, -⟩ := hborn _ _ _ h0
  obtain ⟨e0', σ, k0, he0', hs0, -⟩ := hstep _ _ _ h0
  obtain rfl := Option.some.inj (he0.symm.trans he0')
  have hKa : P866.Known c a := ⟨_, List.mem_of_getElem? hi, hra' ▸ List.prefix_rfl⟩
  have aS := hLe.source a hKa (.inl ⟨_, List.mem_of_getElem? hi, hra', by cases r' <;> first | rfl | cases hju⟩)
  have aD := hLe.before i _ σ hi (by cases r' <;> first | rfl | cases hju)
  rw [hra'] at aD
  have aR := hLe.perimeter a hKa
  have ak := hLe.perimeter _ hKs
  -- the consumer is no terminal at the birth of `a`
  have hnb : ¬ P866.AtBirth c q.consumer.1 a := by
    intro h
    have : q.address c = a := by
      have h : (P866.reqs c)[q.consumer.1]? = _ := h
      rw [P866.Row.address, h]; rfl
    have h1 := hpre.length_le
    rw [this, child_length] at h1
    omega
  set b : Prop := P866.rimPos x0 a (P866.slot c q x0 P0 m0) < P866.sourceAt x0 a with hb
  have main : AffineOn c fun x P m => jump σ b (P866.sideLen ((P866.piece c x P m i).bind (·.before)) σ - P866.sideLen (mosaicState x a 0) σ)
      (P866.sourceAt x a) (P866.rim x a).length (P866.rim x (child a s)).length := by
    cases σ with
    | left => exact ((aD.sub (.const 1)).sub aS).add (by by_cases h : b <;> simp only [h, ite_true, ite_false]; exacts [aR, .const 0])
    | right => exact ((ak.sub aS).sub aD).sub (by by_cases h : b <;> simp only [h, ite_true, ite_false]; exacts [.const 0, aR])
  refine main.congr fun x P m hx => ?_
  obtain ⟨e, he, hj, hbef⟩ := hborn _ _ _ hx
  obtain ⟨e', σ', k, he', hs', -, hval⟩ := hstep _ _ _ hx
  obtain rfl := Option.some.inj (he.symm.trans he')
  have hside := (hS.1 _ _ _ _ _ _ h0 hx).side i _ hi hju
  rw [hj0, hj] at hside
  obtain rfl : σ = σ' := by simpa [hs0, hs', F14.Step.side] using hside
  have hbb : b = (P866.rimPos x a (P866.slot c q x P m) < P866.sourceAt x a) :=
    propext ((hLi q hq _ _ _ _ _ _ h0 hx).lift a hap (hon _ _ _ h0) fun h => hnb h.1).1
  have hzero : P866.sideLen (mosaicState x a 0) σ = P965.sideLen x a 0 σ := by
    unfold P866.sideLen P965.sideLen
    cases mosaicState x a 0 <;> rfl
  rw [hval, hbef, hzero, hbb]

end CriticalFK.P1805
#print axioms CriticalFK.P1805.Gap9_of
