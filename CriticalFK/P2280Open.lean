import CriticalFK.P2246Plan

/-! P2280: **a label which a bridge uses up is open** (`open_of_eaten`): the piece which holds its triangle has not used it up. The bridge owns the dart, and it does not work inside of another piece. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2280
open I01 S03 P1856 P2051 P872 P873 P2129
open P2045 (Side)
open P2138
open P865 (request_eq isRing)
variable {S : Scene}

theorem bridge_last {i a ε} (_ : (rq S)[i]? = some (.bridge a ε)) (hv : (pc S i (.bridge a ε)).Valid S.real.scale (rq S) S.real.marks) :
    (pc S i (.bridge a ε)).last = (pc S i (.bridge a ε)).first + 1 := by
  cases hm : mosaicJump S.real.sample a S.real.scale ε false (S.real.marks.2[i]?.getD 0) with
  | none => simp [readMosaicPiece, MosaicRequest.address, hm, MosaicPiece.Valid] at hv
  | some je => simp [readMosaicPiece, MosaicRequest.address, hm]

theorem not_eaten (hF : S.Fit) {k i a ε k' i' r'} (H : Num S k i (.bridge a ε)) (H' : Num S k' i' r') {t} (ht : Side (P1856.rawSides (pc S i' r')) t) {z e}
    (h1 : mosaicState S.real.sample a (pc S i (.bridge a ε)).first = some z) (h2 : (mosaicTrace S.real.sample a)[(pc S i (.bridge a ε)).first]? = some e)
    (h3 : (pc S i (.bridge a ε)).before = some z) (h4 : (pc S i (.bridge a ε)).events = [e]) {d} (hz : d ∈ range z.disk.dart) (ha : d ∉ range e.after.disk.dart)
    (hc : d ∉ range e.child.dart) (hd : d ∈ Cs S i' r') : False := by
  have A := adm hF
  have hv := A.valid i _ H.2
  have hv' := A.valid i' r' H'.2
  have hn' : ∀ t u, r' ≠ .central t u := by rintro x y rfl; exact hd
  have hr' := H'.real hF ht hn'
  obtain ⟨c', hc', hd'⟩ := cons_sub hv' hr' hd
  obtain ⟨c, hca⟩ := P1118.caller_of_trace h2
  have hat : d ∈ At S.real.sample a (pc S i (.bridge a ε)).first := ⟨z, e, h1, h2, hz, ha⟩
  have hn : ¬ P874.IsCentral (MosaicRequest.bridge a ε) := by rintro ⟨t, u, h⟩; cases h
  have hne : r' ≠ .bridge a ε := by rintro rfl; rcases hr' with ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | h <;> cases h
  have hi : i ≠ i' := by rintro rfl; exact hne (Option.some.inj (H'.2.symm.trans H.2))
  have own : d ∈ (pc S i (.bridge a ε)).ownedDarts := by
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    refine ⟨⟨z, h3, hz⟩, fun e' he' => ?_⟩
    rw [h4, List.mem_singleton] at he'
    exact he' ▸ ⟨hc, ha⟩
  have no : d ∉ (pc S i' r').ownedDarts := disjoint_left.1 (A.apart i _ i' r' H.2 H'.2 hi).1 own
  by_cases hq : a = r'.address
  · have hs := A.separate i _ i' r' H.2 H'.2 hi
    have hl := bridge_last H.2 hv
    rcases hr' with g | ⟨n, u, rfl⟩ | g
    · obtain ⟨l, b1, b2, b3⟩ := cons_span hv' (.inl g) hd
      obtain ⟨n, x, y, rfl⟩ := g
      obtain rfl : a = n := hq
      obtain rfl : l = (pc S i (.bridge a ε)).first := by by_contra hl; exact disjoint_left.1 (at_disj hca hl) b3 hat
      unfold MosaicPiece.Separate at hs
      rw [request_eq, request_eq] at hs
      have b1 : (pc S i' (.sweep a x y)).first ≤ (pc S i (.bridge a ε)).first := b1
      have b2 : (pc S i (.bridge a ε)).first < (pc S i' (.sweep a x y)).last := b2
      rcases hs rfl with h | h | ⟨-, h, -⟩
      · have h : (pc S i (.bridge a ε)).last ≤ (pc S i' (.sweep a x y)).first := h
        omega
      · have h : (pc S i' (.sweep a x y)).last ≤ (pc S i (.bridge a ε)).first := h
        omega
      · cases h
    · obtain rfl : a = n := hq
      unfold MosaicPiece.Separate at hs
      rw [request_eq, request_eq] at hs
      have h : (pc S i (.bridge a ε)).last ≤ (pc S i' (.terminal a u)).first := hs rfl
      exact disjoint_left.1 (at_st hca (show (pc S i (.bridge a ε)).first < (pc S i' (.terminal a u)).first by omega)) hat hd
    · obtain ⟨e', g1, g2, -⟩ := (ring_cons g).1 hd
      rw [← hq] at g1 g2
      have e1 : (pc S i (.bridge a ε)).first = (pc S i' r').first := by by_contra hl; exact disjoint_left.1 (at_disj hca hl) hat g2
      obtain ⟨_, e₁, _, s, runs, -, g3, -, -, -, g4, -⟩ := P865.ring_read g hv'
      obtain ⟨e₂, s', j, -, g5, -, g6⟩ := P865.bridge_kind hv
      rw [← hq] at g3
      rw [show (mosaicTrace S.real.sample a)[(pc S i' r').first]? = some e₂ from e1 ▸ g6] at g3
      cases g3
      rw [g4] at g5; cases g5
  · rcases P865.nest A.unique ⟨_, List.mem_of_getElem? H.2, hn, .refl⟩ (H'.occurs hr') hca hc' with h | h | h
    · -- the triangle lies below the disk which the bridge cuts off
      rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hq h
      obtain ⟨c₁, hc₁, g1⟩ := P865.under_some hw hc'
      obtain ⟨l, e', he, -, g2, g3⟩ := P865.child_darts hc₁
      have g4 := g2 ▸ g1 hd'
      obtain rfl : l = (pc S i (.bridge a ε)).first := by by_contra hl; exact disjoint_left.1 (at_disj hca hl) (g3 g4) hat
      cases he.symm.trans h2
      exact hc g4
    · -- the bridge lies in a disk which the other piece cuts off
      rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
      · exact hq h.symm
      obtain ⟨c₁, hc₁, g1⟩ := P865.under_some hw hca
      obtain ⟨l, e', he, -, g2, g3⟩ := P865.child_darts hc₁
      have g4 : d ∈ range e'.child.dart := g2 ▸ g1 (st_sub hca _ (at_sub _ hat))
      rcases hr' with g | ⟨n, u, rfl⟩ | g
      · obtain ⟨l', b1, b2, b3⟩ := cons_span hv' (.inl g) hd
        obtain ⟨n, x, y, rfl⟩ := g
        obtain rfl : l' = l := by by_contra hl; exact disjoint_left.1 (at_disj hc' hl) b3 (g3 g4)
        refine no ?_
        unfold MosaicPiece.ownedDarts
        rw [request_eq]
        refine ⟨e', ?_, g4⟩
        change e' ∈ ((mosaicTrace S.real.sample n).drop (pc S i' (.sweep n x y)).first).take ((pc S i' (.sweep n x y)).last - (pc S i' (.sweep n x y)).first)
        refine List.mem_of_getElem? (i := l' - (pc S i' (.sweep n x y)).first) ?_
        have b1 : (pc S i' (.sweep n x y)).first ≤ l' := b1
        have b2 : l' < (pc S i' (.sweep n x y)).last := b2
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' b1]; exact he
      · refine no ?_
        obtain ⟨w, hw, h9⟩ := (show d ∈ St S.real.sample n (pc S i' (.terminal n u)).first from hd)
        have : (pc S i' (.terminal n u)).after = some w := hw
        unfold MosaicPiece.ownedDarts
        rw [request_eq]
        simp only [this, Option.map_some, Option.getD_some]; exact h9
      · obtain ⟨e₁, g5, g6, g7⟩ := (ring_cons g).1 hd
        obtain rfl : (pc S i' r').first = l := by by_contra hl; exact disjoint_left.1 (at_disj hc' hl) g6 (g3 g4)
        cases he.symm.trans g5
        exact g7 g4
    · exact disjoint_left.1 h (st_sub hca _ (at_sub _ hat)) hd'

/-- **A label which a bridge uses up stands on an output port**, at each place of its triangle. -/
theorem open_of_eaten (hF : S.Fit) {k : ℕ} (hb : P2246.Bridge S k) {a : Spot} {t : Fl S} (ha : S.flag a = some t) (h : P2246.Takes S k (label S t)) : ∃ y p, Open S a y p := by
  obtain ⟨n, ε, hr⟩ := hb
  obtain ⟨i, r, z, e, H, -, h3, h4, h1, h2, hv, h5, h6, h7⟩ := P2246.jump_state hF h
  obtain rfl := Option.some.inj (H.req.symm.trans hr)
  obtain ⟨i', r', H', g⟩ := num_of_flag ha
  rcases H'.used_or_open hF g with h8 | ⟨y, p, h8⟩
  swap
  · exact ⟨y, p, t, ha, h8⟩
  exfalso
  have f := P1118.state_fit h1
  obtain ⟨c, hc⟩ := P1118.caller_of_trace h2
  obtain ⟨z', hz', -, -, hs, hw⟩ := step_data hc h2
  cases h1.symm.trans hz'
  have fa := P1118.state_fit hw
  have fc := P1118.child_fit h2
  obtain ⟨b1, b2⟩ := (bd_iff f.exact f.injective).1 h5
  exact not_eaten hF H H' g h1 h2 h3 h4 b1 (fun h => h6 ((bd_iff fa.exact fa.injective).2 ⟨h, fun h' => b2 (hs.after h')⟩))
    (fun h => h7 ((bd_iff fc.exact fc.injective).2 ⟨h, fun h' => b2 (hs.child h')⟩)) h8
end CriticalFK.P2280
