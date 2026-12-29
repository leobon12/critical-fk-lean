import CriticalFK.P2129Defs

/-! P2129: the flags of a piece. A flag has a place in the piece number k exactly if it is a side of the piece or the other half of one (`place_iff`); then the whole
triangle lies in the cell (`side_range`), so different pieces have no common flag (`apart`). `Cons`: the darts which a piece uses up. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm adm_of request_eq centreOf centre_cases caller_of)

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}

abbrev mp (x : PalmSample) : ST1.Decorated (ST4.size x.1) := ST1.representative x.2.1.1.1

abbrev Ev (x : PalmSample) := PeelEvent (mp x)

/-- The darts which a piece uses up: those which its caller has before and not after it. -/
def Cons (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : Darts x :=
  let p := readMosaicPiece x P q m i r
  match r with
  | .sweep n _ _ => Between x n p.first p.last
  | .terminal n _ => St x n p.first
  | .face n _ | .chunk n _ _ _ | .bridge n _ => {d | ∃ e, (mosaicTrace x n)[p.first]? = some e ∧ d ∈ At x n p.first \ range e.child.dart}
  | .central _ _ | .fresh _ => ∅

/-! ### Closure -/

theorem st_flip {n l} (hx : ∀ z, mosaicState x n l = some z → Exact z.disk) {d} : tutteFlip (mp x) d ∈ St x n l ↔ d ∈ St x n l := by
  constructor <;> rintro ⟨z, hz, h⟩
  · exact ⟨z, hz, (flip_iff (hx z hz)).1 h⟩
  · exact ⟨z, hz, (flip_iff (hx z hz)).2 h⟩

theorem st_exact {n l} {z} (hz : mosaicState x n l = some z) : Exact z.disk := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  exact (state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).1

theorem st_seam {n l} {t} : .inl (seam (mp x) t) ∈ St x n l ↔ .inl t ∈ St x n l := by
  constructor <;> rintro ⟨z, hz, h⟩
  · exact ⟨z, hz, (seam_iff (st_exact hz)).1 h⟩
  · exact ⟨z, hz, (seam_iff (st_exact hz)).2 h⟩

theorem at_iff {n l} {d} {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) : d ∈ At x n l ↔ d ∈ St x n l ∧ d ∉ range e.after.disk.dart :=
  ⟨fun ⟨z, e', hz, he', h1, h2⟩ => by cases he.symm.trans he'; exact ⟨⟨z, hz, h1⟩, h2⟩, fun ⟨⟨z, hz, h1⟩, h2⟩ => ⟨z, e, hz, he, h1, h2⟩⟩

theorem after_exact {n} {l : ℕ} {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) : Exact e.after.disk := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨-, -, -, -, -, h⟩ := step_data hc he
  exact st_exact h

theorem at_flip {n l} {d} : tutteFlip (mp x) d ∈ At x n l ↔ d ∈ At x n l := by
  constructor
  all_goals
    rintro ⟨z, e, hz, he, h1, h2⟩
    refine ⟨z, e, hz, he, ?_, ?_⟩
  · exact (flip_iff (st_exact hz)).1 h1
  · exact fun h => h2 ((flip_iff (after_exact he)).2 h)
  · exact (flip_iff (st_exact hz)).2 h1
  · exact fun h => h2 ((flip_iff (after_exact he)).1 h)

theorem at_seam {n l} {t} : .inl (seam (mp x) t) ∈ At x n l ↔ .inl t ∈ At x n l := by
  constructor
  all_goals
    rintro ⟨z, e, hz, he, h1, h2⟩
    refine ⟨z, e, hz, he, ?_, ?_⟩
  · exact (seam_iff (st_exact hz)).1 h1
  · exact fun h => h2 ((seam_iff (after_exact he)).2 h)
  · exact (seam_iff (st_exact hz)).2 h1
  · exact fun h => h2 ((seam_iff (after_exact he)).1 h)

theorem child_exact {n} {l : ℕ} {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) : Exact e.child := (P1118.child_fit he).exact

theorem cons_flip {d} : tutteFlip (mp x) d ∈ Cons x P q m i r ↔ d ∈ Cons x P q m i r := by
  cases r with
  | sweep n t u => simp only [Cons, Between, mem_ofPred_eq, at_flip]
  | terminal n t => exact st_flip fun z hz => st_exact hz
  | central t u => simp [Cons]
  | fresh n => simp [Cons]
  | _ =>
    simp only [Cons, mem_ofPred_eq, mem_sdiff, at_flip]
    exact exists_congr fun e => and_congr_right fun he => and_congr_right fun _ => not_congr (flip_iff (child_exact he))

theorem cons_seam {t} : .inl (seam (mp x) t) ∈ Cons x P q m i r ↔ .inl t ∈ Cons x P q m i r := by
  cases r with
  | sweep n t u => simp only [Cons, Between, mem_ofPred_eq, at_seam]
  | terminal n t => exact st_seam
  | central t u => simp [Cons]
  | fresh n => simp [Cons]
  | _ =>
    simp only [Cons, mem_ofPred_eq, mem_sdiff, at_seam]
    exact exists_congr fun e => and_congr_right fun he => and_congr_right fun _ => not_congr (seam_iff (child_exact he))

/-! ### Triangles and cells -/

/-- The triangle lies in the piece. -/
abbrev whole (p : MosaicPiece x) (t : ST1.Flag (ST4.size x.1)) : Prop := range (ST1.flagInclusion (mp x).1.val t) ⊆ p.cell

/-- What a sweep or a terminal uses up lies in its cell. -/
theorem cons_whole (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) (hv : (readMosaicPiece x P q m i r).Valid P q m) {t} (h : .inl t ∈ Cons x P q m i r) :
    whole (readMosaicPiece x P q m i r) t := by
  rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩
  · obtain ⟨l, h1, h2, z, e, hz, he, h3, h4⟩ := h
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz
    obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    refine Subset.trans ?_ (P872.sweep_covers hc P q m i a b h1 h2 he hz)
    obtain ⟨g1, g2, g3⟩ := P874.event_cover hx.good hv
    rcases g3 t h3 with h5 | h5 | ⟨⟨s, runs, hs⟩, h5⟩
    · exact (g1.range_subset h5).trans subset_union_left
    · exact absurd h5 h4
    · refine h5.trans (Subset.trans ?_ subset_union_right)
      unfold exposedOperation; rw [hs]; exact subset_union_left
  · obtain ⟨z, hz, h⟩ := h
    have : (readMosaicPiece x P q m i (.terminal n a)).after = some z := hz
    unfold whole MosaicPiece.cell
    rw [request_eq, this]
    exact (st_exact hz).good.range_subset h

theorem slice_range {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {lo hi : ℕ} {t} (h : Side (r.sides lo hi) t) :
    range (ST1.flagInclusion M.1.val t) ⊆ r.slice lo hi := by
  obtain ⟨u, h1, h2⟩ := h
  obtain ⟨u', g1, h3⟩ := List.mem_map.1 h1
  obtain rfl := Sum.inl.inj h3
  obtain ⟨j, h3, h4⟩ := List.mem_filterMap.1 g1
  have h5 := (List.mem_filter.1 h3).2
  simp only [decide_eq_true_eq] at h5
  refine subset_iUnion₂_of_subset t ⟨j, h5.1, h5.2, u', h4, ?_⟩ subset_rfl
  rcases h2 with rfl | rfl
  · rfl
  · exact P70.triangleOf_seam M u'

theorem sweep_or (r : MosaicRequest) : ((∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) ∨ (∃ a, r = .fresh a) ∨ (∃ a ε, r = .bridge a ε) ∨
    (∃ t u, r = .central t u) ∨ (∃ a ε, r = .face a ε) ∨ ∃ a ε t u, r = .chunk a ε t u := by
  cases r <;> simp

/-! ### One scene -/
section scene
variable {S : Scene}

/-- The requests of the scene. -/
abbrev rq (S : Scene) : MosaicRequests := mosaicRequests S.code.key.requests
/-- The piece at the request number i. -/
abbrev pc (S : Scene) (i : ℕ) (r : MosaicRequest) : MosaicPiece S.real.sample := readMosaicPiece S.real.sample S.real.scale (rq S) S.real.marks i r
abbrev Cs (S : Scene) (i : ℕ) (r : MosaicRequest) : Darts S.real.sample := Cons S.real.sample S.real.scale (rq S) S.real.marks i r

/-- The piece number k of the block is the request number i, and this is r. -/
def Num (S : Scene) (k i : ℕ) (r : MosaicRequest) : Prop := member S k = some i ∧ (rq S)[i]? = some r

theorem Num.get {k i r} (H : Num S k i r) : (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = some (pc S i r) := P1159.piece_at H.2
theorem Num.piece {k i r} (H : Num S k i r) : S.piece k = some (pc S i r) := (piece_of H.1).trans H.get
theorem Num.req {k i r} (H : Num S k i r) : request S k = some r := Option.bind_eq_some_iff.2 ⟨i, H.1, H.2⟩

theorem adm (hF : S.Fit) : Adm S.real.sample S.real.scale (rq S) S.real.marks := adm_of hF.2.1

theorem num_of_piece {k p} (h : S.piece k = some p) : ∃ i r, Num S k i r ∧ p = pc S i r := by
  obtain ⟨i, hi, hp⟩ := Option.bind_eq_some_iff.1 (show ((S.code.groups.getD S.block.val [])[k]?).bind _ = some p from h)
  have h1 := hp
  rw [P865.pieces_get, P865.pieceAt] at h1
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h1
  exact ⟨i, r, ⟨hi, hr⟩, rfl⟩

theorem num_of_request {k r} (h : request S k = some r) : ∃ i, Num S k i r := by
  obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.1 h; exact ⟨i, h1, h2⟩

/-- **Places and sides.** -/
theorem Num.place {k i r} (H : Num S k i r) (t) : (∃ a : Spot, a.1 = k ∧ S.flag a = some t) ↔ Side (P1856.rawSides (pc S i r)) t := by
  constructor
  · rintro ⟨⟨k', n, b⟩, rfl, h⟩
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨d, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    rw [show S.piece (k',n,b).1 = _ from H.piece, Option.bind_some] at h3
    rw [P874.crossed_some h4] at h3
    refine ⟨u, List.mem_of_getElem? h3, ?_⟩
    cases b
    · exact .inl h2.symm
    · exact .inr h2.symm
  · rintro ⟨u, h1, h2⟩
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h1
    have hf : ∀ b, S.flag (k,n,b) = some (if b then seam S.map u else u) := fun b => by
      simp only [Scene.flag, H.piece, Option.bind_some, hn, crossedFlag, Option.map_some]
    rcases h2 with rfl | rfl
    · exact ⟨_, rfl, hf false⟩
    · exact ⟨_, rfl, hf true⟩

theorem num_of_flag {a t} (h : S.flag a = some t) : ∃ i r, Num S a.1 i r ∧ Side (P1856.rawSides (pc S i r)) t := by
  obtain ⟨u, h1, -⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨d, h3, -⟩ := Option.bind_eq_some_iff.1 h1
  obtain ⟨p, h5, -⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨i, r, H, -⟩ := num_of_piece h5
  exact ⟨i, r, H, (H.place t).1 ⟨a, rfl, h⟩⟩

theorem side_seam {n : ℕ+} {M : ST1.Decorated n} {L : List (TutteSide M)} {t} (h : Side L t) : Side L (seam M t) := by
  obtain ⟨u, h1, rfl | rfl⟩ := h
  · exact ⟨_, h1, .inr rfl⟩
  · exact ⟨u, h1, .inl (P70.seam_involutive M u)⟩

theorem central_or {r} : P874.IsCentral r ∨ ¬ P874.IsCentral r := em _

/-- What stands in the list of sides is used up. -/
theorem Num.side_cons (hF : S.Fit) {k i r} (H : Num S k i r) (hc : ∀ t u, r ≠ .central t u) {t} (h : Side (P1856.rawSides (pc S i r)) t) : .inl t ∈ Cs S i r := by
  have hv := (adm hF).valid i r H.2
  have key : ∀ u, .inl u ∈ P1856.rawSides (pc S i r) → .inl u ∈ Cs S i r := fun u hu => by
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hu
    have h1 := side_cell H.get hn
    have h2 := centre_cases hv (fun ⟨t, u, h⟩ => hc t u h) (h1 ⟨P874.centre, rfl⟩)
    rcases h2 with ⟨⟨a, b, e⟩, h2⟩ | ⟨⟨a, e⟩, h2⟩ | ⟨hj, h2⟩
    · generalize r.address = n at e h2; subst e; exact h2
    · generalize r.address = n at e h2; subst e; exact h2
    · cases r <;> first | exact h2 | cases hj
  obtain ⟨u, h1, rfl | rfl⟩ := h
  · exact key _ h1
  · exact cons_seam.2 (key _ h1)

/-- **What a sweep or a terminal uses up stands in its list.** -/
theorem Num.cons_side (hF : S.Fit) {k i r} (H : Num S k i r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) {t} (h : .inl t ∈ Cs S i r) :
    Side (P1856.rawSides (pc S i r)) t :=
  mid_piece H.get (cons_whole hr ((adm hF).valid i r H.2) h ⟨_, rfl⟩)

theorem Num.side_whole (hF : S.Fit) {k i r} (H : Num S k i r) {t} (h : Side (P1856.rawSides (pc S i r)) t) : whole (pc S i r) t := by
  have hv := (adm hF).valid i r H.2
  rcases sweep_or r with hr | ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, b, c, rfl⟩
  · refine cons_whole hr hv (H.side_cons hF ?_ h)
    rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ <;> simp
  · obtain ⟨u, h, -⟩ := h; simp [P1856.rawSides, MosaicPiece.sides, request_eq] at h
  · exfalso
    obtain ⟨u, h, -⟩ := h
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 h
    have h1 := side_cell H.get hn ⟨P874.centre, rfl⟩
    unfold MosaicPiece.cell at h1
    rw [request_eq] at h1
    dsimp only at h1
    cases hb : (pc S i (.bridge a ε)).before with
    | none => simp [hb] at h1
    | some z => rw [hb] at h1; exact P874.edge_centre h1
  · obtain ⟨u, h1, h2⟩ := h
    have h1 := (P1856.raw_central (request_eq ..)).mem_iff.1 h1
    unfold whole MosaicPiece.cell
    simp only [request_eq]
    exact slice_range ⟨u, h1, h2⟩
  all_goals
    unfold whole MosaicPiece.cell
    simp only [P1856.rawSides, MosaicPiece.sides, request_eq] at h ⊢
    exact slice_range h

/-- **A flag belongs to one piece.** -/
theorem apart (hF : S.Fit) {k i r k' i' r'} (H : Num S k i r) (H' : Num S k' i' r') {t} (h : Side (P1856.rawSides (pc S i r)) t) (h' : Side (P1856.rawSides (pc S i' r')) t) : k = k' := by
  by_cases hi : i = i'
  · subst hi; exact K19.member_unique hF H.1 H'.1
  · exact absurd ⟨H.side_whole hF h, H'.side_whole hF h'⟩ (((adm hF).apart i r i' r' H.2 H'.2 hi).2 t)

theorem held_apart (hF : S.Fit) (a c : Spot) (t) (h : S.flag a = some t) (h' : S.flag c = some t) : a.1 = c.1 := by
  obtain ⟨i, r, H, h1⟩ := num_of_flag h
  obtain ⟨i', r', H', h1'⟩ := num_of_flag h'
  exact apart hF H H' h1 h1'
end scene
end CriticalFK.P2129
