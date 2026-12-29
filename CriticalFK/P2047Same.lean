import CriticalFK.P2047Cells
import CriticalFK.P2051Rows
import CriticalFK.P2134

/-! P2047, two good scenes with the same data have the same cells (`twins`). A sweep is given by its raw word. A slice of a ring is given by the numbers of inner bases after each
outer base (`actualChunkRuns`) and by its side (`P2134.Model.sided`): the row of base numbers is monotone, so it is determined by its counts. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2047
open I01 I01.Wiring S03 P1856 P2138 P2051
open P2129 (Ringed Num pc rq adm num_of_piece)
open P865 (request_eq)

/-! ### The row of a ring -/
section row
variable {x : PalmSample}

/-- Numbers of the bases of a slice, counted from its first outer base. -/
def row (p : MosaicPiece x) : List ℕ := (places p).map fun i => p.panel.baseIndex i - base p

theorem mem_places {p : MosaicPiece x} {i} : i ∈ places p ↔ base p ≤ p.panel.baseIndex i ∧ p.panel.baseIndex i < base p + size p := by
  unfold places; rw [List.mem_filter, decide_eq_true_eq]; exact and_iff_right (List.mem_finRange i)

theorem row_sits {p : MosaicPiece x} (hr : IsRow p.request) {n l : ℕ} : Sits p n l ↔ (row p)[n]? = some l := by
  rw [sits_row hr, row, List.getElem?_map, List.getElem?_map]
  cases h : (places p)[n]? with
  | none => simp
  | some i =>
    have := (mem_places.1 (List.mem_of_getElem? h)).1
    simp only [Option.map_some, Option.some.injEq]; omega

/-- The numbers of inner bases after each outer base (`actualChunkRuns`). -/
def runsOf (p : MosaicPiece x) : List ℕ := (List.range p.outerCount).map fun k => ((List.finRange p.panel.length).filter fun j => p.panel.baseIndex j = p.outerStart+k).length - 1

theorem row_count {p : MosaicPiece x} (l : ℕ) : (row p).count l = if l < size p then ((List.finRange p.panel.length).filter fun j => p.panel.baseIndex j = base p + l).length else 0 := by
  unfold row places
  rw [List.count_eq_length_filter, List.filter_map, List.length_map, List.filter_filter]
  split_ifs with h
  · congr 1
    refine List.filter_congr fun i _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Function.comp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i _
    simp only [Function.comp, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega

/-- A row with all bases, and its direction. -/
structure Proper (p : MosaicPiece x) (right : Prop) : Prop where
  start : p.outerStart = base p
  stop : p.outerCount = size p
  all : ∀ l < size p, ∃ i, p.panel.baseIndex i = base p + l
  up : ¬ right → ∀ i j, i ≤ j → p.panel.baseIndex i ≤ p.panel.baseIndex j
  down : right → ∀ i j, i ≤ j → p.panel.baseIndex j ≤ p.panel.baseIndex i

theorem Proper.count {p : MosaicPiece x} {b} (H : Proper p b) (l : ℕ) : (row p).count l = if h : l < (runsOf p).length then (runsOf p)[l] + 1 else 0 := by
  have h0 : (runsOf p).length = size p := by unfold runsOf; rw [List.length_map, List.length_range, H.stop]
  rw [row_count]
  by_cases h : l < size p
  · obtain ⟨i, hi⟩ := H.all l h
    have h1 : 0 < ((List.finRange p.panel.length).filter fun j => p.panel.baseIndex j = base p + l).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_finRange i, by simpa using hi⟩)
    rw [ite_eq_left h, dite_eq_left (h0 ▸ h)]
    simp only [runsOf, List.getElem_map, List.getElem_range, H.start]
    omega
  · rw [ite_eq_right h, dite_eq_right (h0 ▸ h)]

/-- **The runs and the side give the row.** -/
theorem Proper.same {y : PalmSample} {p : MosaicPiece x} {p' : MosaicPiece y} {b b'} (H : Proper p b) (H' : Proper p' b') (hb : b ↔ b') (h : runsOf p = runsOf p') :
    row p = row p' ∧ size p = size p' := by
  constructor
  swap
  · have := congrArg List.length h
    unfold runsOf at this
    rwa [List.length_map, List.length_range, H.stop, List.length_map, List.length_range, H'.stop] at this
  have hp : (row p).Perm (row p') := List.perm_iff_count.2 fun l => by rw [H.count, H'.count]; simp only [h]
  have up {z : PalmSample} {q : MosaicPiece z} (hq : ∀ i j, i ≤ j → q.panel.baseIndex i ≤ q.panel.baseIndex j) : (row q).Pairwise (· ≤ ·) := by
    unfold row places
    rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange _).imp fun {i j} (h : i < j) => Nat.sub_le_sub_right (hq i j h.le) _).filter _
  have down {z : PalmSample} {q : MosaicPiece z} (hq : ∀ i j, i ≤ j → q.panel.baseIndex j ≤ q.panel.baseIndex i) : (row q).Pairwise (· ≥ ·) := by
    unfold row places
    rw [List.pairwise_map]
    exact ((List.pairwise_lt_finRange _).imp fun {i j} (h : i < j) => Nat.sub_le_sub_right (hq i j h.le) _).filter _
  by_cases hh : b
  · exact hp.eq_of_pairwise (le := (· ≥ ·)) (fun a b _ _ h h' => le_antisymm h' h) (down (H.down hh)) (down (H'.down (hb.1 hh)))
  · exact hp.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h h' => le_antisymm h h') (up (H.up hh)) (up (H'.up fun h => hh (hb.2 h)))
end row

/-! ### One scene -/
section scene
variable {S : Scene}

theorem face_dir {k : ℕ} (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) {s runs} (hs : e.step = .face s runs) :
    (s = .left → ∀ i j, i ≤ j → (facePanel x z e).baseIndex i ≤ (facePanel x z e).baseIndex j) ∧
      (s ≠ .left → ∀ i j, i ≤ j → (facePanel x z e).baseIndex j ≤ (facePanel x z e).baseIndex i) := by
  have key : ∀ r : RingPanel (ST1.representative x.1.1), r = facePanel x z e → (s = .left → ∀ i j, i ≤ j → r.baseIndex i ≤ r.baseIndex j) ∧
      (s ≠ .left → ∀ i j, i ≤ j → r.baseIndex j ≤ r.baseIndex i) := by
    intro r hr
    unfold facePanel at hr
    rw [hs] at hr
    dsimp only at hr
    by_cases h : ∃ e₀, FacePanelIdentification x z s runs e.child e.after.disk e₀
    · replace hr := hr.trans (dite_eq_left h)
      subst hr
      constructor
      · intro hl i j hij; simp only [hl, ite_true]; exact P2129.count_mono _ hij
      · intro hl i j hij; simp only [hl, ite_false]; exact Nat.sub_le_sub_left (P2129.count_mono _ hij) _
    · replace hr := hr.trans (dite_eq_right h)
      subst hr; exact ⟨fun _ i => i.elim0, fun _ i => i.elim0⟩
  exact key _ rfl

/-- Every ring piece of a scene has a proper row. -/
theorem piece_proper (hF : S.Fit) {k i r} (H : Num S k i r) (hr : IsRow r) : Proper (pc S i r) (FoundRight (pc S i r)) := by
  have hV := (adm hF).valid i r H.2
  by_cases hc : ∃ t u, r = .central t u
  · obtain ⟨t, u, rfl⟩ := hc
    have hq : (pc S i (.central t u)).request = .central t u := request_eq ..
    have hp : (pc S i (.central t u)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [hq]
    have hb : base (pc S i (.central t u)) = (pc S i (.central t u)).outerStart := by simp only [base, hq]
    have hs : size (pc S i (.central t u)) = (pc S i (.central t u)).outerStop - (pc S i (.central t u)).outerStart := by simp only [size, hq]
    obtain ⟨-, hV0, -, hV⟩ := hV
    rw [hq] at hV
    obtain ⟨-, -, -, -, -, -, h1, h2⟩ := hV
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV0
    obtain ⟨c, hc⟩ := P1118.caller_of_state (show mosaicState S.real.sample [] 0 = some w from hw)
    obtain ⟨pair, hE⟩ := P865.cut_of hc
    replace h1 : (pc S i (.central t u)).outerStart < (pc S i (.central t u)).outerStop := h1
    replace h2 : (pc S i (.central t u)).outerStop ≤ palmBlue S.real.sample := h2
    refine ⟨hb.symm, hs.symm, fun l hl => ?_, fun _ => ?_, fun h => ?_⟩
    · rw [hp]; exact (P865.central_panel hE).2.2.1 _ (by omega)
    · rw [hp]; exact central_mono _
    · simp [FoundRight, hq] at h
  have hi : P865.isRing r = true := by
    rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | h
    · rfl
    · rfl
    · exact (hc h).elim
  obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hi
  obtain ⟨c, e', z', s', runs', -, g1, -, g2, -, g3, g4, g5, -⟩ := P865.ring_read hi hV
  cases L.trace.symm.trans g1
  cases L.face.symm.trans g3
  obtain ⟨o1, o2⟩ := P1514.ring_outer hi hV L.trace L.face
  have hx : P872.Exact z.disk := by
    obtain ⟨c, hc⟩ := P1118.caller_of_trace L.trace
    obtain ⟨z', hz', -, hx, -⟩ := P872.step_data hc L.trace
    cases L.state.symm.trans hz'; exact hx
  have hf : FoundRight (pc S i r) ↔ s ≠ .left := by
    have h1 : FoundRight (pc S i r) ↔ ∃ v ∈ (pc S i r).events, v.step.side = .right := by
      unfold FoundRight; rw [request_eq]
      rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | h
      · rfl
      · rfl
      · exact (hc h).elim
    rw [h1, g2]
    simp only [List.mem_singleton, exists_eq_left, L.face, F14.Step.side]
    cases s <;> simp
  replace g4 : (pc S i r).outerStart < (pc S i r).outerStop := g4
  replace g5 : (pc S i r).outerStop ≤ runs.length := g5
  have hbs : (pc S i r).outerStart = base (pc S i r) ∧ (pc S i r).outerCount = size (pc S i r) := by
    rcases hr with ⟨a, ε, rfl⟩ | ⟨a, ε, t, u, rfl⟩ | h
    · have hq : (pc S i (.face a ε)).request = .face a ε := request_eq ..
      simp only [base, size, hq, MosaicPiece.outerCount]
      rw [o1, o2, L.panel, L.outer]; simp [P1514.cuts]
    · have hq : (pc S i (.chunk a ε t u)).request = .chunk a ε t u := request_eq ..
      simp only [base, size, hq, MosaicPiece.outerCount, and_self]
    · exact (hc h).elim
  have hd := face_dir S.real.sample.2.1 z e L.face
  refine ⟨hbs.1, hbs.2, fun l hl => ?_, fun h => ?_, fun h => ?_⟩
  · have hl' : (pc S i r).outerStart + l < runs.length := by
      rw [← hbs.2, MosaicPiece.outerCount] at hl; omega
    obtain ⟨t, ht⟩ := P865.ring_letter L.valid hx L.face hl'
    obtain ⟨v, ⟨j, a1, a2, -⟩, -⟩ := mem_iUnion₂.1 (ht (mem_range_self (ST1.triangleCorner 0)))
    rw [L.panel, ← hbs.1]; exact ⟨j, by omega⟩
  · rw [L.panel]; exact hd.1 (not_not.1 fun h' => h (hf.2 h'))
  · rw [L.panel]; exact hd.2 (hf.1 h)
end scene
end CriticalFK.P2047
