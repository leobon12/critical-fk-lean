import CriticalFK.P2047Row
import CriticalFK.P2047Sound

/-! P2047, one scene: every triangle of the block stands in a terminal disk or in a cell of a sweep or ring (`placed`), and it lies in its cell (`held`); cells of a sweep are not
empty (`filled`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2047
open I01 S03 P1856 P2138 P2051
open P2129 (Ringed Num pc rq adm num_of_piece)
open P865 (request_eq)

section
variable {S : Scene}

theorem kinds_at {k i r} (H : Num S k i r) : (kindsOf S.data.1)[k]? = some (some (requestKind r,addressBlue r.address)) := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  rw [hK]
  unfold blockKinds
  have h1 : (S.code.groups.getD S.block.val [])[k]? = some i := H.1
  have h2 : (mosaicRequests S.code.key.requests)[i]? = some r := H.2
  rw [List.getElem?_map, h1, Option.map_some]
  simp only [h2, Option.map_some]

theorem kind_num {k i r} (H : Num S k i r) : kindAt S.data.1 k (requestKind r) := ⟨_, kinds_at H⟩

theorem kind_of_num {k i r κ} (H : Num S k i r) (h : kindAt S.data.1 k κ) : requestKind r = κ := by
  obtain ⟨d, h⟩ := h
  have := Option.some.inj (Option.some.inj ((kinds_at H).symm.trans h))
  exact congrArg Prod.fst this

theorem row_or (r : MosaicRequest) : (∃ a t u, r = .sweep a t u) ∨ IsRow r ∨ (∃ a t, r = .terminal a t) ∨ (∃ a, r = .fresh a) ∨ ∃ a ε, r = .bridge a ε := by
  unfold IsRow; cases r <;> simp

theorem long_of {r : MosaicRequest} (h : (∃ a t u, r = .sweep a t u) ∨ IsRow r) : Long (requestKind r) := by
  rcases h with ⟨a, t, u, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩ <;> simp [Long, requestKind]

theorem of_long {r : MosaicRequest} (h : Long (requestKind r)) : (∃ a t u, r = .sweep a t u) ∨ IsRow r := by
  unfold IsRow; cases r <;> simp_all [Long, requestKind]

/-- No triangle belongs to a bridge or to the fresh disk. -/
theorem no_side {k i r} (H : Num S k i r) (hr : (∃ a, r = .fresh a) ∨ ∃ a ε, r = .bridge a ε) {n : ℕ} {v : ST1.Flag (ST4.size S.real.sample.1)}
    (h : (P1856.rawSides (pc S i r))[n]? = some (.inl v)) : False := by
  have hm := List.mem_of_getElem? h
  rcases hr with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩
  · simp [P1856.rawSides, MosaicPiece.sides, request_eq] at hm
  · have hq : (pc S i (.bridge a ε)).request = .bridge a ε := request_eq ..
    simp only [P1856.rawSides, MosaicPiece.sides, hq] at hm
    cases hJ : mosaicJump S.real.sample a S.real.scale ε false (S.real.marks.2[i]?.getD 0) with
    | none =>
      have h1 : (pc S i (.bridge a ε)).before = none := by simp only [readMosaicPiece, MosaicRequest.address, hJ]
      simp [h1] at hm
    | some y =>
      obtain ⟨l, e⟩ := y
      have h1 : (pc S i (.bridge a ε)).before = mosaicState S.real.sample a l := by simp only [readMosaicPiece, MosaicRequest.address, hJ]
      obtain ⟨-, he, -⟩ := P874.requestJump_spec hJ
      obtain ⟨c, hc⟩ := P1118.caller_of_trace he
      obtain ⟨z, hz, hv, hx, -⟩ := P872.step_data hc he
      rw [h1, hz] at hm
      exact active_base (P874.active_boundary hv.1) hx hm

/-- The terminal piece number k is a terminal disk of the block, and all its sides belong to it. -/
theorem in_terminal (hF : S.Fit) {k i a t} (H : Num S k i (.terminal a t)) {n v} (h : (P1856.rawSides (pc S i (.terminal a t)))[n]? = some (.inl v)) :
    ∃ r, placeIn (kindsOf S.data.1) 6 r = some k ∧ InDisk r S k n := by
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  have h2 : (mosaicRequests S.code.key.requests)[i]? = some (.terminal a t) := H.2
  have h1 : i ∈ (compiledLayout S.code S.block).terminals := by
    rw [terminals_eq hF, List.mem_filterMap]
    exact ⟨i, List.mem_of_getElem? H.1, by simp [termOf, retainedTerminal, h2]⟩
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨k', a', t', g1, g2, g3⟩ := terminal_place hF hr
  obtain rfl := K19.member_unique hF g2 H.1
  refine ⟨r, hK ▸ g1, ?_⟩
  set A := actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks with hA
  obtain ⟨hr1, hr2⟩ := List.getElem?_eq_some_iff.1 hr
  have h3 : (blockDisks A)[r]? = some (A.2 ⟨r,hr1⟩,(false,r,0)) := by
    unfold blockDisks
    rw [List.getElem?_append_left (by simpa using hr1), List.getElem?_ofFn, dite_eq_left hr1]
  have h4 : ¬ (blockDisks A).length ≤ r := not_le.2 (List.getElem?_eq_some_iff.1 h3).1
  have h5 : blockDiskAt A r = (A.2 ⟨r,hr1⟩,(false,r,0)) := by unfold blockDiskAt; rw [h3]; rfl
  have hq : (pc S i (.terminal a t)).request = .terminal a t := request_eq ..
  simp only [P1856.rawSides, hq] at h
  cases hD : (pc S i (.terminal a t)).terminalCell with
  | none => simp [hD] at h
  | some D =>
    simp only [hD, Option.map_some, Option.getD_some] at h
    obtain ⟨d, hd⟩ := mem_sides.1 (List.mem_of_getElem? h)
    refine ⟨D, (P1340.actualDisk_iff h4 D).2 ?_, _, H.piece, d, ?_⟩
    · rw [h5]
      simp only [Bool.false_eq_true, ite_false, hr, Option.bind_some]
      rw [show (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks)[i]? = _ from H.get, Option.bind_some, hD]
    · simp only [P1856.rawSides, hq, hD, Option.map_some, Option.getD_some]
      rw [h, hd]

theorem at_num {k i r n l} (H : Num S k i r) : At S k n l ↔ Sits (pc S i r) n l :=
  ⟨fun ⟨p, h1, h2⟩ => by cases H.piece.symm.trans h1; exact h2, fun h => ⟨_, H.piece, h⟩⟩
theorem count_num {k i r} (H : Num S k i r) : count S k = size (pc S i r) := by unfold count; rw [H.piece]; rfl
theorem drawn_num {k i r} (H : Num S k i r) (lo hi : ℕ) : drawn S k lo hi = S.real.placement '' run (pc S i r) lo hi := by unfold drawn; rw [H.piece]; rfl

theorem sits_sweep {k i a t u n l} (_ : Num S k i (.sweep a t u)) : Sits (pc S i (.sweep a t u)) n l ↔ ∃ e l', (pc S i (.sweep a t u)).events[l]? = some e ∧
    l' < fullLen (eventDecoration e) ∧ n = ((((pc S i (.sweep a t u)).events.map eventDecoration).take l).map fullLen).sum + l' := Iff.rfl
end

/-- **Every triangle has a cell.** -/
theorem placed : Placed := by
  intro S hF k n t h
  obtain ⟨p, h1, h2⟩ := flag_side h
  obtain ⟨i, r, H, rfl⟩ := num_of_piece h1
  rcases row_or r with ⟨a, b, u, rfl⟩ | hr | ⟨a, b, rfl⟩ | hr | hr
  · right
    obtain ⟨l, z, e, l', G, g1, g2⟩ := (sweep_get (request_eq ..) rfl n (.inl t)).1 h2
    obtain ⟨g3, -⟩ := List.getElem?_eq_some_iff.1 G.event
    refine ⟨l, 1, (at_num H).2 ⟨e, l', G.event, ?_, g2⟩, ?_, kind_num H, .inl rfl⟩
    · rw [← step_length G.exact G.valid]; exact (List.getElem?_eq_some_iff.1 g1).1
    · rw [count_num H]; exact g3
  · right
    obtain ⟨φ, R⟩ := piece_ringed hF H hr
    choose b hb using R.flag
    obtain ⟨L, g1, g2, g3⟩ := ring_sides (p := pc S i r) (by rw [request_eq]; exact hr) hb
    rw [g1, List.getElem?_map] at h2
    obtain ⟨j, h3, -⟩ := Option.map_eq_some_iff.1 h2
    have h4 := g2 j (List.mem_of_getElem? h3)
    have h5 := (List.mem_filter.1 h4).2
    simp only [decide_eq_true_eq] at h5
    refine ⟨(pc S i r).panel.baseIndex j - base (pc S i r), requestKind r, (at_num H).2 ((sits_row (by rw [request_eq]; exact hr)).2 ?_), ?_, kind_num H, long_of (.inr hr)⟩
    · rw [← g3, List.getElem?_map, h3, Option.map_some]; congr 1; omega
    · rw [count_num H]; omega
  · exact .inl (in_terminal hF H h2)
  · exact (no_side H (.inl hr) h2).elim
  · exact (no_side H (.inr hr) h2).elim

theorem spots_mem {S : Scene} {k i r n} (H : Num S k i r) (hn : n < (P1856.rawSides (pc S i r)).length) : (k,n) ∈ spots S := by
  have h1 : (S.code.groups.getD S.block.val [])[k]? = some i := H.1
  refine List.mem_flatMap.2 ⟨k, List.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, List.mem_map.2 ⟨n, List.mem_range.2 ?_, rfl⟩⟩
  rw [H.piece]; exact hn

theorem flag_num {S : Scene} {k i r n v} (H : Num S k i r) (h : S.flag (k,n,false) = some v) : (P1856.rawSides (pc S i r))[n]? = some (.inl v) := by
  obtain ⟨p, h1, h2⟩ := flag_side h
  obtain rfl := Option.some.inj (h1.symm.trans H.piece)
  exact h2

/-- The disk e which the step l cuts off: the step is there, and its child is the disk. -/
theorem cut_read {S : Scene} (hF : S.Fit) {k i a t u e l} (H : Num S k i (.sweep a t u)) (h : CutBy S k e l) {v} (hv : (pc S i (.sweep a t u)).events[l]? = some v) :
    actualBlockDisk S.code S.block S.real.sample S.real.scale S.real.marks e = some v.child ∧
      ∃ D r, blockDiskAt (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks) e = (D,(true,r,l)) ∧
        ∃ s, (compiledLayout S.code S.block).sweeps[r]? = some s ∧
          pieceWithSweep (finiteMosaicPieces S.real.sample S.real.scale S.code.key.requests S.real.marks) s = some (pc S i (.sweep a t u)) := by
  obtain ⟨D, r, h1, h2⟩ := h
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  set A := actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks with hA
  rw [show rawDisks S.data.2 = blockDisks A from raw_disks A] at h1
  rw [hK] at h2
  have h4 : ¬ (blockDisks A).length ≤ e := not_le.2 (List.getElem?_eq_some_iff.1 h1).1
  have h5 : blockDiskAt A e = (D,(true,r,l)) := by unfold blockDiskAt; rw [h1]; rfl
  obtain ⟨r', hr'⟩ : ∃ s, (compiledLayout S.code S.block).sweeps[r]? = some s := by
    rcases P1295.blockDisk_mem (List.mem_of_getElem? h1) with ⟨r', h6⟩ | ⟨r', s, h6⟩
    · simp at h6
    · simp only [Prod.mk.injEq, true_and] at h6
      exact ⟨_, (congrArg _ h6.2.1).trans (List.getElem?_eq_getElem r'.isLt)⟩
  obtain ⟨k', i', a', t', u', g1, g2, g3, g5⟩ := sweep_place hF hr'
  obtain rfl : k' = k := Option.some.inj (g1.symm.trans h2)
  obtain rfl : i' = i := Option.some.inj (g2.symm.trans H.1)
  have g6 := P865.sweep_value (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) H.2 rfl
  rw [← g5] at g6
  refine ⟨(P1340.actualDisk_iff h4 _).2 ?_, D, r, h5, r', hr', g6⟩
  rw [h5]
  simp only [ite_true, hr', Option.bind_some, g6]
  rw [show (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i' (.sweep a t u)).events[l]? = _ from hv]; rfl

theorem no_cut {S : Scene} {k i r e l} (H : Num S k i r) (hr : IsRow r) (h : CutBy S k e l) : False := by
  obtain ⟨D, s, -, h2⟩ := h
  have h3 := kind_of_num H (kind_of_place h2)
  rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩ <;> simp [requestKind] at h3

/-- **A triangle lies in its cell.** -/
theorem held : Held := by
  intro S hF k n l h
  obtain ⟨p, hp, hs⟩ := h
  obtain ⟨i, r, H, rfl⟩ := num_of_piece hp
  rcases row_or r with ⟨a, b, u, rfl⟩ | hr | ⟨a, b, rfl⟩ | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨v, l', h1, h2, h3⟩ := hs
    obtain ⟨z, G⟩ := step_of rfl h1
    rw [← step_length G.exact G.valid] at h2
    have h4 := List.getElem?_eq_getElem h2
    have h5 : (P1856.rawSides (pc S i (.sweep a b u)))[n]? = _ := (sweep_get (request_eq ..) rfl n _).2 ⟨l, z, v, l', G, h4, h3⟩
    refine ⟨spots_mem H (List.getElem?_eq_some_iff.1 h5).1, fun t ht => ?_⟩
    rw [Option.some.inj (h5.symm.trans (flag_num H ht))] at h4
    have hc := (step_get G _ _).1 h4
    constructor
    · rw [drawn_num H]
      refine image_mono fun y hy => ⟨l, v, le_rfl, Nat.lt_succ_self l, h1, ?_⟩
      rcases hc with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
      · exact absurd h5 (active_base (P874.active_boundary G.valid.1) G.exact)
      · exact .inr ⟨z, G.before, ring_side h5 hy⟩
      · exact .inl (disk_side (P1118.child_fit G.trace).exact (mem_sides.1 (List.mem_of_getElem? h5)) hy)
    · intro e he
      obtain ⟨c1, D, r, c2, s, c3, c4⟩ := cut_read hF H he h1
      rcases hc with ⟨-, h5 | h5, -⟩ | ⟨l', -, h5⟩
      · exact absurd h5 (active_base (P874.active_boundary G.valid.1) G.exact)
      · obtain ⟨_, _, -, h5⟩ := h5
        refine .inr ?_
        unfold OnRing
        dsimp only
        rw [c2]
        exact ⟨rfl, _, H.piece, ⟨s, c3, c4⟩, z, v, .inl t, G.before, h1, h5, flag_num H ht⟩
      · obtain ⟨d, hd⟩ := mem_sides.1 (List.mem_of_getElem? h5)
        exact .inl ⟨_, c1, _, H.piece, d, (flag_num H ht).trans (by rw [hd])⟩
  · have hq : IsRow (pc S i r).request := by rw [request_eq]; exact hr
    obtain ⟨φ, R⟩ := piece_ringed hF H hr
    choose b hb using R.flag
    obtain ⟨L, g1, g2, g3⟩ := ring_sides hq hb
    have h1 := (sits_row hq).1 hs
    have hl : L.length = (places (pc S i r)).length := by simpa using congrArg List.length g3
    refine ⟨spots_mem H ?_, fun t ht => ⟨?_, fun e he => (no_cut H hr he).elim⟩⟩
    · rw [g1, List.length_map, hl]
      simpa using (List.getElem?_eq_some_iff.1 h1).1
    · have h2 := flag_num H ht
      rw [g1, List.getElem?_map] at h2
      obtain ⟨j, h3, h4⟩ := Option.map_eq_some_iff.1 h2
      rw [← g3, List.getElem?_map, h3] at h1
      have h5 : (pc S i r).panel.baseIndex j = base (pc S i r) + l := Option.some.inj h1
      rw [drawn_num H, run_row hq]
      refine image_mono ?_
      have h6 := Sum.inl.inj h4
      exact subset_iUnion₂_of_subset t ⟨j, h5.ge, by omega, _, hb j, by rw [h6]⟩ subset_rfl
  all_goals exact False.elim (by simpa only [Sits, request_eq] using hs)

/-- **Cells of a sweep are not empty.** -/
theorem filled : Filled := by
  intro S hF k hk lo hi h1 h2
  cases hp : S.piece k with
  | none => simp [count, hp] at h2
  | some p =>
    obtain ⟨i, r, H, rfl⟩ := num_of_piece hp
    have hκ := kind_of_num H hk
    rcases of_long (r := r) (.inl hκ) with ⟨a, t, u, rfl⟩ | ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | ⟨t, u, rfl⟩ <;> try (simp [requestKind] at hκ; done)
    rw [count_num H] at h2
    have h3 : lo < (pc S i (.sweep a t u)).events.length := h2
    rw [drawn_num H]
    refine Nonempty.image _ ?_
    obtain ⟨z, G⟩ := step_of rfl (List.getElem?_eq_getElem h3)
    obtain ⟨y, hy⟩ := P1374.cell_nonempty ((pc S i (.sweep a t u)).events[lo]).child
    exact ⟨y, lo, _, le_rfl, h1, G.event, .inl hy⟩
end CriticalFK.P2047
#print axioms CriticalFK.P2047.held
#print axioms CriticalFK.P2047.placed
#print axioms CriticalFK.P2047.filled
