import CriticalFK.P2247Slice

/-! P2247: two slices of the ring of a step (`two_face`) and of the central ring (`two_central`) are two arcs of one loop. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 I01.Wiring S03 S08 P1856 P2051 P2128 P2129 P865

section face
variable {S : Scene}

theorem ring_piece (hF : S.Fit) {k p} (hk : S.piece k = some p) (c : isRing p.request = true) : ∃ z e s runs, mosaicState S.real.sample p.request.address p.first = some z ∧
    (mosaicTrace S.real.sample p.request.address)[p.first]? = some e ∧ Go S.real.sample.2.1 z e ∧ z.disk.blue = addressBlue p.request.address ∧ e.step = .face s runs ∧
    p.outerStart < p.outerStop ∧ p.outerStop ≤ runs.length ∧ (FoundRight p ↔ s = .right) ∧ p.panel = facePanel S.real.sample.2.1 z e ∧ P2128.rawSides p = p.panel.sides p.outerStart p.outerStop := by
  obtain ⟨i, r, H, hp⟩ := num_of_piece hk
  have hq : p.request = r := by rw [hp]; exact request_eq _ _
  have hV := (adm hF).valid i r H.2
  rw [hq] at c ⊢
  obtain ⟨a, ε, hr⟩ : ∃ a ε, r = .face a ε ∨ ∃ t u, r = .chunk a ε t u := by
    cases r <;> simp only [isRing, Bool.false_eq_true] at c
    · exact ⟨_, _, .inl rfl⟩
    · exact ⟨_, _, .inr ⟨_, _, rfl⟩⟩
  have hadd : r.address = a := by rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl
  obtain ⟨z, e, s, runs, -, hb, he, -, G, hblue, hs, -, h2, h3⟩ := jump_go hF hk H.req hr
  obtain ⟨z', e', j1, j2, j3, j4⟩ := jump_before H.2 (ring_jump c).1 hV
  change (pc S i r).before = _ at j3
  change (pc S i r).events = _ at j4
  change mosaicState S.real.sample r.address (pc S i r).first = _ at j1
  change (mosaicTrace S.real.sample r.address)[(pc S i r).first]? = _ at j2
  rw [← hp] at j1 j2 j3 j4
  obtain rfl := Option.some.inj (hb.symm.trans j3)
  obtain rfl : e = e' := by simpa using he.symm.trans j4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hlt, -⟩ := ring_read c hV
  change (pc S i r).outerStart < (pc S i r).outerStop at hlt
  rw [← hp] at hlt
  have hP : p.panel = facePanel S.real.sample.2.1 z e := by
    unfold MosaicPiece.panel; rw [hq, hb, he]
    rcases hr with rfl | ⟨t, u, rfl⟩ <;> rfl
  obtain ⟨δ, A, R⟩ := ringed_of G hs
  have ho : p.panel.outer = runs.length := by rw [hP, R.panel]; rfl
  refine ⟨z, e, s, runs, j1, j2, G, hadd ▸ hblue, hs, hlt, h2, ?_, hP, ?_⟩
  · unfold FoundRight; rw [hq, he]
    rcases hr with rfl | ⟨t, u, rfl⟩ <;> simp [hs, F14.Step.side]
  · unfold P2128.rawSides MosaicPiece.sides; rw [hq]
    rcases hr with rfl | ⟨t, u, rfl⟩
    · dsimp only; rw [(h3 rfl).1, (h3 rfl).2, ho]
    · rfl

/-- Two different slices of one ring are disjoint. -/
theorem slices_apart (hF : S.Fit) {k l p q} (hk : S.piece k = some p) (hl : S.piece l = some q) (hne : k ≠ l) (c : p.request.isChunk = true) (c' : q.request.isChunk = true)
    (cc : IsC p ↔ IsC q) (ha : p.request.address = q.request.address) (hf : p.first = q.first) (hl' : ¬ IsC p → p.first < p.last ∧ q.first < q.last) :
    p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart := by
  obtain ⟨i, r, H, hp⟩ := num_of_piece hk
  obtain ⟨j, r', H', hq⟩ := num_of_piece hl
  have hij : i ≠ j := fun h => hne (K19.member_unique hF H.1 (h ▸ H'.1))
  have hs : _ := (adm hF).separate i r j r' H.2 H'.2 hij
  change (pc S i r).Separate (pc S j r') at hs
  rw [← hp, ← hq] at hs
  unfold IsC at cc hl'
  unfold MosaicPiece.Separate at hs
  cases h1 : p.request <;> cases h2 : q.request <;> simp only [h1, h2, MosaicRequest.isChunk, Bool.false_eq_true, reduceCtorEq, exists_false, not_false_eq_true,
      true_implies, iff_false, false_iff, not_exists, MosaicRequest.address, MosaicRequest.central.injEq] at c c' cc ha hs hl' <;>
    first
    | exact hs
    | (have h5 := hs ha
       have h6 := hl'
       rcases h5 with h | h | ⟨-, -, -, h⟩
       · omega
       · omega
       · exact h)
    | simp at cc

variable {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map}

theorem two_face (hF : S.Fit) {k l p q} (hk : S.piece k = some p) (hl : S.piece l = some q) (c : isRing p.request = true) (c' : isRing q.request = true)
    (ha : p.request.address = q.request.address) (hf : p.first = q.first) (hlast : p.last = q.last) (hlt : p.first < p.last) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (s e s' e' : ℕ), Two S k l p q (addressBlue p.request.address) w δ s e s' e' := by
  obtain ⟨z, e, s, runs, a1, a2, G, a3, a4, a5, a6, a7, a8, a9⟩ := ring_piece hF hk c
  obtain ⟨z', e', s', runs', b1, b2, -, -, b4, b5, b6, -, b8, b9⟩ := ring_piece hF hl c'
  rw [← ha, ← hf] at b1 b2
  obtain rfl := Option.some.inj (a1.symm.trans b1)
  obtain rfl := Option.some.inj (a2.symm.trans b2)
  obtain ⟨rfl, rfl⟩ : s = s' ∧ runs = runs' := by simpa using a4.symm.trans b4
  obtain ⟨δ, A, R⟩ := ringed_of G a4
  have hloop : Loop S.map (rw' s runs) δ (addressBlue p.request.address) := a3 ▸ R.loop
  have ringC : ∀ r : MosaicRequest, isRing r = true → r.isChunk = true ∧ ¬ ∃ t u, r = .central t u := by intro r h; cases r <;> simp_all [isRing, MosaicRequest.isChunk]
  obtain ⟨d1, d2⟩ := ringC _ c
  obtain ⟨d1', d2'⟩ := ringC _ c'
  have f1 : front S p = 0 := by unfold front; exact ite_eq_right fun h => d2 h.1
  have f2 : front S q = 0 := by unfold front; exact ite_eq_right fun h => d2' h.1
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := bounds (f := fb s runs) (L := runs.length) (rev := back s) (fun i => by
    have := word_le i; have := word_pos i; rw [fb_eq]; split_ifs <;> omega) (fun k hk => by obtain ⟨i, hi, -⟩ := fb_one (s := s) hk; exact ⟨i, hi⟩) fb_mono
  have arc {k p} (hk : S.piece k = some p) (h5 : p.outerStart < p.outerStop) (h6 : p.outerStop ≤ runs.length) (h8 : p.panel = facePanel S.real.sample.2.1 z e)
      (h9 : P2128.rawSides p = p.panel.sides p.outerStart p.outerStop) :
      Arc S k (rw' s runs) δ (lowEnd (back s) (runWord s runs).length r p.outerStart p.outerStop) (highEnd (back s) (runWord s runs).length r p.outerStart p.outerStop) 0 := by
    obtain ⟨g1, g2⟩ := ends_lt r1 r5 (back s) h5 h6
    refine arc_of hloop (J := cutOf (fb s runs) p.outerStart p.outerStop) g1 g2 (by omega) (fun n j => by rw [cut_get r1 r2 g2, turn_zero]) fun n b => ?_
    refine (flag_piece hk n b).trans ?_
    rw [h9, h8, R.panel]; exact congrArg (fun L => fl L n b) (sides_panel hloop _ _ _ _)
  refine ⟨_, _, δ, _, _, _, _, hloop, f1 ▸ arc hk a5 a6 a8 a9, f2 ▸ arc hl b5 b6 b8 b9, ?_, fun hne => ?_, ?_⟩
  · rintro rfl; cases hk.symm.trans hl; exact ⟨rfl, rfl, rfl⟩
  · exact ends_apart r1 r5 (back s) a5 a6 b5 b6 (slices_apart hF hk hl hne d1 d1' ⟨fun h => absurd h d2, fun h => absurd h d2'⟩ ha hf fun _ => ⟨hlt, by omega⟩)
  · rw [ends_next r1 r3 r4 r5 (back s) a5 a6 b5 b6]
    have o1 : p.panel.outer = runs.length := by rw [a8, R.panel]; rfl
    have o2 : q.panel.outer = runs.length := by rw [b8, R.panel]; rfl
    unfold Follows Wiring.Joined
    rw [o1, o2]
    by_cases hr : s = .right
    · rw [ite_eq_left (a7.2 hr), show back s = true from decide_eq_true hr, ite_eq_left rfl]
      exact ⟨fun h => ⟨d1', d1, ha.symm, hf.symm, hlast.symm, h⟩, fun h => h.2.2.2.2.2⟩
    · rw [ite_eq_right fun h => hr (a7.1 h), show back s = false from decide_eq_false hr, ite_eq_right (by simp)]
      exact ⟨fun h => ⟨d1, d1', ha, hf, hlast, h⟩, fun h => h.2.2.2.2.2⟩
end face

section central
variable {S : Scene}

theorem while_first {N : ℕ} {w : Fin N → Bool} {c : Fin N} (hc : w c = true) (h : ∀ i < c, w i = false) : ((List.finRange N).takeWhile fun i => !w i).length = c.val := by
  have h1 : c.val < (List.finRange N).length := by simp
  have e : List.finRange N = (List.finRange N).take c.val ++ c :: (List.finRange N).drop (c.val+1) := by
    conv_lhs => rw [← List.take_append_drop c.val (List.finRange N), List.drop_eq_getElem_cons h1]
    simp
  rw [e, List.takeWhile_append_of_pos, List.takeWhile_cons_of_neg (by simp [hc]), List.append_nil, List.length_take, min_eq_left h1.le]
  intro a ha
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem ha
  rw [List.length_take] at hn
  have : w ((List.finRange N).take c.val)[n] = false := h _ (Fin.lt_def.2 (by rw [List.getElem_take]; simp; omega))
  rw [this]; rfl

theorem two_central (hF : S.Fit) {k l p q} (hk : S.piece k = some p) (hl : S.piece l = some q) (c : IsC p) (c' : IsC q) :
    ∃ (N : ℕ) (w : Fin N → Bool) (δ : Fin N → Bool → TutteSide S.map) (s e s' e' : ℕ), Two S k l p q true w δ s e s' e' := by
  obtain ⟨N, w, δ, h1, h2, h3⟩ := central_loop hF.1.2
  have hcnt : cnt w N = palmBlue S.real.sample := cnt_card.trans h3
  have rd {k p} (hk : S.piece k = some p) (c : IsC p) : p.outerStart < p.outerStop ∧ p.outerStop ≤ palmBlue S.real.sample ∧ p.panel = panelOf w δ (palmBlue S.real.sample) (fun i => cnt w (i.val+1) - 1) ∧
      P2128.rawSides p = rl w δ (headOf w (fun i => cnt w (i.val+1) - 1) p.outerStart p.outerStop) ∧ p.request.isChunk = true ∧ p.request.address = [] ∧ p.first = 0 ∧ p.last = 0 := by
    obtain ⟨t, u, hq⟩ := c
    have hV := piece_valid hF hk
    unfold MosaicPiece.Valid at hV
    rw [hq] at hV
    obtain ⟨-, -, -, -, -, -, -, -, -, hlt, hle⟩ := hV
    have hP : p.panel = panelOf w δ (palmBlue S.real.sample) fun i => cnt w (i.val+1) - 1 := by unfold MosaicPiece.panel; rw [hq]; exact h1
    obtain ⟨i, r, H, hp⟩ := num_of_piece hk
    obtain rfl : r = .central t u := by rw [← hq, hp]; exact (request_eq _ _).symm
    refine ⟨hlt, hle, hP, ?_, by rw [hq]; rfl, by rw [hq]; rfl, by rw [hp]; rfl, by rw [hp]; rfl⟩
    have e : P2128.rawSides p = P2128.headSides p := by unfold P2128.rawSides; rw [hq]
    rw [e]
    unfold P2128.headSides
    rw [hP]
    refine (flags_map h2 _).trans (congrArg (List.map _) ?_)
    unfold headOf cutOf
    dsimp only [panelOf]
    congr 1
    exact List.filter_congr fun i _ => decide_not.symm
  obtain ⟨a5, a6, a8, a9, a10, a11, a12, a13⟩ := rd hk c
  obtain ⟨b5, b6, b8, b9, b10, b11, b12, b13⟩ := rd hl c'
  obtain ⟨r, r1, r2, r3, r4, r5⟩ := bounds (f := fun i : Fin N => cnt w (i.val+1) - 1) (L := palmBlue S.real.sample) (rev := false) (fun i => by
    have := cnt_mono (w := w) (show i.val+1 ≤ N from i.isLt); omega) (fun k hk => by obtain ⟨i, hi, -⟩ := one_cnt (w := w) (k := k) (by rw [hcnt]; exact hk); exact ⟨i, hi⟩)
    (fun i j h => by simpa using mono_cnt (w := w) i j h)
  have arc {k p} (hk : S.piece k = some p) (c : IsC p) (h5 : p.outerStart < p.outerStop) (h6 : p.outerStop ≤ palmBlue S.real.sample)
      (h9 : P2128.rawSides p = rl w δ (headOf w (fun i => cnt w (i.val+1) - 1) p.outerStart p.outerStop)) :
      Arc S k w δ (lowEnd false N r p.outerStart p.outerStop) (highEnd false N r p.outerStart p.outerStop) (front S p) := by
    obtain ⟨g1, g2⟩ := ends_lt r1 r5 false h5 h6
    obtain ⟨o, o1, o2, o3⟩ := one_cnt (w := w) (k := p.outerStart) (by rw [hcnt]; omega)
    dsimp only at o1 o3
    have hq : ∀ i : Fin N, (w i = true ∧ cnt w (i.val+1) - 1 = p.outerStart) ↔ i = o := fun i => ⟨fun h => o3 i h.2 h.1, by rintro rfl; exact ⟨o2, o1⟩⟩
    have m1 := (cut_iff (f := fun i : Fin N => cnt w (i.val+1) - 1) r1 r2 p.outerStart p.outerStop o).1 ⟨o1.ge, by omega⟩
    have hfront : o.val = lowEnd false N r p.outerStart p.outerStop + front S p := by
      by_cases h0 : p.outerStart = 0
      · have e1 : front S p = inner S := by unfold front; exact ite_eq_left ⟨c, h0⟩
        have e2 : inner S = o.val := by
          unfold inner; rw [h1]
          refine while_first (w := w) o2 fun i hi => ?_
          by_contra hw
          have hw : w i = true := by simpa using hw
          have := mono_cnt (w := w) i o hi.le
          exact absurd (o3 i (by omega) hw) hi.ne
        rw [e1, e2, low_f, h0, r3, Nat.zero_add]
      · have e1 : front S p = 0 := by unfold front; exact ite_eq_right fun h => h0 h.2
        rw [e1, Nat.add_zero]
        by_contra hne
        have hlt : lowEnd false N r p.outerStart p.outerStop < o.val := by omega
        set i : Fin N := ⟨lowEnd false N r p.outerStart p.outerStop, by omega⟩ with hi
        have hio : i ≤ o := Fin.le_def.2 hlt.le
        have m2 := (cut_iff (f := fun i : Fin N => cnt w (i.val+1) - 1) r1 r2 p.outerStart p.outerStop i).2 ⟨le_rfl, g1⟩
        have m3 := mono_cnt (w := w) i o hio
        have m4 : cnt w (i.val+1) - 1 = p.outerStart := by omega
        cases hw : w i with
        | true => have := congrArg Fin.val (o3 i m4 hw); rw [hi] at this; dsimp only at this; omega
        | false => exact absurd (lead_cnt (w := w) (k := p.outerStart) (.inl (Nat.pos_of_ne_zero h0)) o i o1 m4 o2 hw) (not_lt.2 hio)
    have hh : front S p < highEnd false N r p.outerStart p.outerStop - lowEnd false N r p.outerStart p.outerStop := by omega
    refine arc_of h2 g1 g2 hh (head_get r1 r2 g2 hh hfront hq) fun n b => ?_
    refine (flag_piece hk n b).trans ?_
    rw [h9]
  refine ⟨N, w, δ, _, _, _, _, h2, arc hk c a5 a6 a9, arc hl c' b5 b6 b9, ?_, fun hne => ?_, ?_⟩
  · rintro rfl; cases hk.symm.trans hl; exact ⟨rfl, rfl, rfl⟩
  · exact ends_apart r1 r5 false a5 a6 b5 b6 (slices_apart hF hk hl hne a10 b10 ⟨fun _ => c', fun _ => c⟩ (a11.trans b11.symm) (a12.trans b12.symm) fun h => absurd c h)
  · rw [ends_next r1 r3 r4 r5 false a5 a6 b5 b6]
    have hr : ¬ FoundRight p := by obtain ⟨t, u, hq⟩ := c; unfold FoundRight; rw [hq]; exact id
    unfold Follows Wiring.Joined
    rw [ite_eq_right hr, a8, ite_eq_right (by simp)]
    exact ⟨fun h => ⟨a10, b10, a11.trans b11.symm, a12.trans b12.symm, a13.trans b13.symm, h⟩, fun h => h.2.2.2.2.2⟩
end central
end CriticalFK.P2247
