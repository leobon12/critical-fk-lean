import CriticalFK.P2090Limits

/-! P2090, second part: one chart. The cuts of a ring and of a clock lie at the sums of the numbers of the own key; the same sums with the numbers of a key k'
are `cutOf` and `placeOf`. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2090
open I01 P1402 P1893 P1987
open P1302 (callers stopStep)
open P1751 (requests)
open P1752 (outerOf durOf sweepSet pieceOf isCut ringId spotAt timeAt)
open P1921 (St)

/-! ## Intervals which fill a segment -/

theorem fill_le {T : Finset ℕ} {lo hi : ℕ → ℕ} {a b : ℕ} (h : ∀ i ∈ T, a ≤ lo i ∧ hi i ≤ b) (h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∑ i ∈ T, (hi i - lo i) ≤ b - a := by
  have e : ∑ i ∈ T, (hi i - lo i) = (T.biUnion fun i => Finset.Ico (lo i) (hi i)).card := by
    rw [Finset.card_biUnion fun i hi' j hj hij => Finset.disjoint_left.2 fun t h3 h4 => ?_]
    · simp
    · have := h2 i hi' j hj hij
      rw [Finset.mem_Ico] at h3 h4; omega
  rw [e, ← Nat.card_Ico]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨i, h3, h4⟩ := Finset.mem_biUnion.1 ht
  have := h i h3
  rw [Finset.mem_Ico] at h4 ⊢; omega

theorem fill_cut {S : Finset ℕ} {lo hi : ℕ → ℕ} {n : ℕ} (h1 : ∀ i ∈ S, lo i < hi i ∧ hi i ≤ n) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (h3 : ∑ i ∈ S, (hi i - lo i) = n) {j : ℕ} (hj : j ∈ S) : ∑ i ∈ S.filter (fun i => hi i ≤ lo j), (hi i - lo i) = lo j := by
  have b1 : ∑ i ∈ S.filter (fun i => hi i ≤ lo j), (hi i - lo i) ≤ lo j - 0 :=
    fill_le (fun i hi' => ⟨Nat.zero_le _, (Finset.mem_filter.1 hi').2⟩) fun i hi' k hk => h2 i (Finset.mem_filter.1 hi').1 k (Finset.mem_filter.1 hk).1
  have b2 : ∑ i ∈ S.filter (fun i => ¬ hi i ≤ lo j), (hi i - lo i) ≤ n - lo j := by
    refine fill_le (fun i hi' => ?_) fun i hi' k hk => h2 i (Finset.mem_filter.1 hi').1 k (Finset.mem_filter.1 hk).1
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hi'
    refine ⟨?_, (h1 i g1).2⟩
    by_cases h : i = j
    · rw [h]
    · have := h2 i g1 j hj h
      have := h1 j hj; omega
  have b3 := Finset.sum_filter_add_sum_filter_not S (fun i => hi i ≤ lo j) fun i => hi i - lo i
  have := h1 j hj
  omega

theorem filter_next {S : Finset ℕ} {lo hi : ℕ → ℕ} {n : ℕ} (h1 : ∀ i ∈ S, lo i < hi i ∧ hi i ≤ n) (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    {j : ℕ} (hj : j ∈ S) (w : ℕ → ℕ) : ∑ i ∈ S.filter (fun i => hi i ≤ hi j), w i = ∑ i ∈ S.filter (fun i => hi i ≤ lo j), w i + w j := by
  have hjj := h1 j hj
  have e : S.filter (fun i => hi i ≤ hi j) = insert j (S.filter fun i => hi i ≤ lo j) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · rintro ⟨g1, g2⟩
      by_cases h : i = j
      · exact .inl h
      · have := h2 i g1 j hj h
        have := h1 i g1
        exact .inr ⟨g1, by omega⟩
    · rintro (rfl | ⟨g1, g2⟩)
      · exact ⟨hj, le_rfl⟩
      · exact ⟨g1, by omega⟩
  rw [e, Finset.sum_insert (by simp; omega), add_comm]

/-! ## Rings -/

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- Ends of the slice of request number i. -/
def loAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) : ℕ := (((requests c)[i]?).map fun r => (pieceOf c x P m i r).outerStart).getD 0
def hiAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) : ℕ := (((requests c)[i]?).map fun r => (pieceOf c x P m i r).outerStop).getD 0

theorem loAt_eq {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) : loAt c P m x i = (pieceOf c x P m i r).outerStart := by simp [loAt, h]
theorem hiAt_eq {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) : hiAt c P m x i = (pieceOf c x P m i r).outerStop := by simp [hiAt, h]

/-- The slices of the ring S which end before the place p. -/
def before (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (S : Finset ℕ) (p : ℕ) : Finset ℕ := S.filter fun i => hiAt c P m x i ≤ p

/-- S are the slices of one ring of length n. -/
structure RingOk (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (S : Finset ℕ) (n : ℕ) : Prop where
  slices : Slices c S
  bound : ∀ i ∈ S, loAt c P m x i < hiAt c P m x i ∧ hiAt c P m x i ≤ n
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → hiAt c P m x i ≤ loAt c P m x j ∨ hiAt c P m x j ≤ loAt c P m x i
  total : ∑ i ∈ S, outerOf c (keyOf c P m x) i = n

theorem outer_own {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : r.isChunk = true) :
    outerOf c (keyOf c P m x) i = hiAt c P m x i - loAt c P m x i := by
  rw [loAt_eq h, hiAt_eq h]
  exact P1302.keyOuter_eq (c := c) ⟨_, chunk_lt h hr⟩ (P865.outer_value h hr)

namespace RingOk
variable {S : Finset ℕ} {n : ℕ} (R : RingOk c P m x S n)
include R

theorem own : ∀ i ∈ S, outerOf c (keyOf c P m x) i = hiAt c P m x i - loAt c P m x i := fun i hi => by
  obtain ⟨r, h1, h2⟩ := R.slices i hi; exact outer_own h1 h2

theorem own_sum (T : Finset ℕ) (h : T ⊆ S) : ∑ i ∈ T, outerOf c (keyOf c P m x) i = ∑ i ∈ T, (hiAt c P m x i - loAt c P m x i) :=
  Finset.sum_congr rfl fun i hi => R.own i (h hi)

/-- The cuts of the own key are where they are. -/
theorem lo_own {j : ℕ} (hj : j ∈ S) : ∑ i ∈ before c P m x S (loAt c P m x j), outerOf c (keyOf c P m x) i = loAt c P m x j := by
  rw [R.own_sum (before c P m x S (loAt c P m x j)) (Finset.filter_subset _ _)]
  exact fill_cut R.bound R.apart ((R.own_sum S subset_rfl).symm.trans R.total) hj

theorem hi_sum {j : ℕ} (hj : j ∈ S) (k' : RawChartKey c) : ∑ i ∈ before c P m x S (hiAt c P m x j), outerOf c k' i =
    ∑ i ∈ before c P m x S (loAt c P m x j), outerOf c k' i + outerOf c k' j := filter_next R.bound R.apart hj _

theorem hi_own {j : ℕ} (hj : j ∈ S) : ∑ i ∈ before c P m x S (hiAt c P m x j), outerOf c (keyOf c P m x) i = hiAt c P m x j := by
  have := R.bound j hj
  rw [R.hi_sum hj, R.lo_own hj, R.own j hj]; omega

theorem lo_cut {j : ℕ} (hj : j ∈ S) (k' : RawChartKey c) : cutOf c P m x k' S j = ∑ i ∈ before c P m x S (loAt c P m x j), outerOf c k' i := by
  obtain ⟨r', h1, -⟩ := R.slices j hj
  refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
  obtain ⟨r, h2, -⟩ := R.slices i hi
  rw [hiAt_eq h2, loAt_eq h1]
  constructor
  · rintro ⟨s, s', h3, h4, h5⟩
    rw [h2] at h3; rw [h1] at h4
    cases h3; cases h4; exact h5
  · exact fun h => ⟨r, r', h2, h1, h⟩

theorem before_zero : before c P m x S 0 = ∅ := Finset.filter_eq_empty_iff.2 fun i hi => by have := R.bound i hi; omega
theorem before_all : before c P m x S n = S := Finset.filter_true_of_mem fun i hi => (R.bound i hi).2

theorem before_ne {p : ℕ} (h : ∑ i ∈ before c P m x S p, outerOf c (keyOf c P m x) i = p) (hp : p < n) : before c P m x S p ≠ S := fun e => by
  rw [e, R.total] at h; omega

end RingOk

/-- The ring of a slice, by its name. -/
def ringNamed (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (q : ℕ × S12.Address × ℕ) : Finset ℕ :=
  if q.1 = 1 then ringAt c P m x q.2.1 q.2.2 else midRing c

theorem ring_ok (G : St c P m x) {j : ℕ} {r : MosaicRequest} (h : (requests c)[j]? = some r) (hr : isCut r = true) :
    RingOk c P m x (ringNamed c P m x (ringId c x P m j r)) (P1302.place (pieceOf c x P m j r)).2 ∧ j ∈ ringNamed c P m x (ringId c x P m j r) := by
  have A := G.adm
  cases r with
  | chunk a ε t u =>
    obtain ⟨n₁, e, side, runs, hj, hs, hl2, hf, -⟩ := P1752.chunk_jump G.real h
    have he : (mosaicTrace x a)[P865.firstAt x P m (requests c) j]? = some e := by
      rw [P865.firstAt_eq h, hf]; exact (P1302.jump_read hj).1
    have hjr : j ∈ P865.rings (requests c) a := P865.mem_rings.2 ⟨_, h, rfl, rfl⟩
    have mem : ∀ i, i ∈ ringAt c P m x a (pieceOf c x P m j (.chunk a ε t u)).first ↔ ∃ r', (requests c)[i]? = some r' ∧ P865.isRing r' = true ∧ r'.address = a ∧
        (pieceOf c x P m i r').first = (pieceOf c x P m j (.chunk a ε t u)).first := by
      intro i
      constructor
      · intro hi
        obtain ⟨-, r', h1, h2, rfl, h3⟩ := Finset.mem_filter.1 hi
        rw [P1921.piece_desig G h1 (P865.ring_jump h2).1] at h3
        exact ⟨r', h1, h2, rfl, Option.some.inj h3⟩
      · rintro ⟨r', h1, h2, rfl, h3⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, r', h1, h2, rfl, ?_⟩
        rw [← h3]; exact P1921.piece_desig G h1 (P865.ring_jump h2).1
    change RingOk c P m x (ringAt c P m x a (pieceOf c x P m j (.chunk a ε t u)).first) _ ∧ j ∈ ringAt c P m x a (pieceOf c x P m j (.chunk a ε t u)).first
    rw [hl2]
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_, ?_⟩, (mem j).2 ⟨_, h, rfl, rfl, rfl⟩⟩
    · obtain ⟨r', h1, h2, -⟩ := (mem i).1 hi
      exact ⟨r', h1, P865.chunk_of_ring h2⟩
    · obtain ⟨r', h1, h2, h3, h4⟩ := (mem i).1 hi
      obtain ⟨_, e', _, _, runs', -, h5, -, -, -, h6, h7, h8, -⟩ := P865.ring_read h2 (A.valid i r' h1)
      rw [h3, h4, ← P865.firstAt_eq h, he] at h5
      cases h5
      rw [hs] at h6; cases h6
      rw [loAt_eq h1, hiAt_eq h1]
      exact ⟨h7, h8⟩
    · obtain ⟨r₁, h1, h2, h3, h4⟩ := (mem i).1 hi
      obtain ⟨r₂, g1, g2, g3, g4⟩ := (mem k).1 hk
      rw [loAt_eq h1, hiAt_eq h1, loAt_eq g1, hiAt_eq g1]
      exact (P865.compete A.toFine h1 h2 g1 (g3.trans h3.symm) hik.symm).2.2 g2 (g4.trans h4.symm)
    · have h1 := (P865.ring_lengths A hjr he hs).1
      have h2 : ((∑ i ∈ ringAt c P m x a (pieceOf c x P m j (.chunk a ε t u)).first, outerOf c (keyOf c P m x) i : ℕ) : ℤ) = runs.length := by
        rw [← h1, Nat.cast_sum]
        refine Finset.sum_congr (Finset.ext fun i => ?_) fun i hi => ?_
        · rw [mem, Finset.mem_filter, P865.mem_rings]
          constructor
          · rintro ⟨r', h3, h4, h5, h6⟩
            exact ⟨⟨r', h3, h4, h5⟩, by rw [P865.firstAt_eq h3, P865.firstAt_eq h]; exact h6⟩
          · rintro ⟨⟨r', h3, h4, h5⟩, h6⟩
            rw [P865.firstAt_eq h3, P865.firstAt_eq h] at h6
            exact ⟨r', h3, h4, h5, h6⟩
        · obtain ⟨⟨r', h3, h4, -⟩, -⟩ := (Finset.mem_filter.1 hi).imp P865.mem_rings.1 id
          rw [outer_own h3 (P865.chunk_of_ring h4), loAt_eq h3, hiAt_eq h3]
          simp [P865.outerAt, P865.pieceAt, h3, MosaicPiece.outerCount]
      exact_mod_cast h2
  | central t u =>
    have mem : ∀ i, i ∈ midRing c ↔ ∃ t u, (requests c)[i]? = some (.central t u) := fun i =>
      ⟨fun hi => (Finset.mem_filter.1 hi).2, fun ⟨t, u, hi⟩ => Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1, t, u, hi⟩⟩
    change RingOk c P m x (midRing c) (palmBlue x) ∧ j ∈ midRing c
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi k hk hik => ?_, ?_⟩, (mem j).2 ⟨t, u, h⟩⟩
    · obtain ⟨t, u, h1⟩ := (mem i).1 hi; exact ⟨_, h1, rfl⟩
    · obtain ⟨t, u, h1⟩ := (mem i).1 hi
      have := P1752.slice_facts G.real h1 rfl
      rw [loAt_eq h1, hiAt_eq h1]
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨t, u, h1⟩ := (mem i).1 hi
      obtain ⟨t', u', h2⟩ := (mem k).1 hk
      rw [loAt_eq h1, hiAt_eq h1, loAt_eq h2, hiAt_eq h2]
      exact A.separate i _ k _ h1 h2 hik
    · obtain ⟨pair, hp⟩ := P1343.cut_exists (A.valid j _ h) rfl
      have h1 := (P865.central_lengths A hp).1
      have h2 : ((∑ i ∈ midRing c, outerOf c (keyOf c P m x) i : ℕ) : ℤ) = palmBlue x := by
        rw [← h1, Nat.cast_sum]
        refine Finset.sum_congr (Finset.ext fun i => by rw [mem, P865.mem_centrals]) fun i hi => ?_
        obtain ⟨t, u, h3⟩ := P865.mem_centrals.1 hi
        rw [outer_own h3 rfl, loAt_eq h3, hiAt_eq h3]
        simp [P865.outerAt, P865.pieceAt, h3, MosaicPiece.outerCount]
      exact_mod_cast h2
  | _ => simp [isCut] at hr

/-! ## Clocks -/

theorem address_caller {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) : r.address ∈ callers c :=
  P1596.mem_callers.2 ⟨r, List.mem_of_getElem? h, by
    by_cases h0 : r.address = [] <;> simp [P1302.ancestors, h0]⟩

/-- **The place of a cut in its own key is the cut.** -/
theorem place_own (hx : Draft c P m x) (hc : codeAt c P m x = c) {i : ℕ} {r : MosaicRequest} (h : (requests c)[i]? = some r) (hr : isCut r = false)
    {b : Bool} {t : MosaicTime} (hb : timeAt r b = some t) :
    placeOf c P m x (keyOf c P m x) r.address (spotAt (pieceOf c x P m i r) b).1 = (spotAt (pieceOf c x P m i r) b).1 := by
  have G := P1921.st_of (hx.whole hc)
  obtain ⟨L, R⟩ := row_of hx hc (address_caller h)
  cases r with
  | sweep a t u =>
    have hs : MosaicRequest.isSweep (.sweep a t u) = true := rfl
    have h1 := sweep_piece G h hs
    have h2 := R.sweep i _ h hs rfl h1.2.1
    obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 h2
    have h3 := R.first q i _ hq h
    have h4 := (h3.2 (keyOf c P m x)).trans h3.1.symm
    cases b with
    | false => exact h4
    | true =>
      have h5 := place_sweep G h hs (keyOf c P m x)
      rw [h4, ← h1.2.2] at h5
      exact h5
  | terminal a t =>
    cases b with
    | false =>
      have h1 := G.stop_terminal h
      have h2 := (R.stop.2 (keyOf c P m x)).trans R.stop.1.symm
      change placeOf c P m x (keyOf c P m x) a (stopStep c x P m a) = stopStep c x P m a at h2
      rw [h1] at h2
      exact h2
    | true => simp [timeAt] at hb
  | chunk | central => simp [isCut] at hr
  | _ => simp [timeAt] at hb

/-- The sweeps and the number of the jumps before a cut. -/
theorem place_parts (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (a : S12.Address) (n : ℕ) :
    ∃ J ⊆ sweepSet c, ∃ g ≤ (requests c).length, ∀ k', placeOf c P m x k' a n = ∑ j ∈ J, durOf c k' j + g := by
  refine ⟨_, Finset.filter_subset _ _, _, ?_, fun k' => rfl⟩
  have : (Finset.range n).filter (fun l => ∃ i < (requests c).length, designatedStep x P (requests c) m a i = some l) ⊆
      (Finset.range (requests c).length).image fun i => (designatedStep x P (requests c) m a i).getD 0 := by
    intro l hl
    obtain ⟨-, i, h1, h2⟩ := Finset.mem_filter.1 hl
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 h1, by simp [h2]⟩
  exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

end CriticalFK.P2090
