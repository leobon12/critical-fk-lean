import CriticalFK.P1752Box
import CriticalFK.P1343Chunk
import CriticalFK.P865Affine

/-! P1752: which slices lie in one ring is syntax of a chart whose marks are linked; so the length of a
ring which a mark cuts is a fixed sum of recorded outer counts. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1752
open I01

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def isCut : MosaicRequest → Bool
  | .chunk _ _ _ _ | .central _ _ => true
  | _ => false

/-- The ring of a slice. -/
def ringId (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (a : MosaicRequest) :
    ℕ × S12.Address × ℕ :=
  match a with
  | .chunk n _ _ _ => (1, n, (pieceOf c x P m i a).first)
  | .central _ _ => (2, [], 0)
  | _ => (0, [], 0)

abbrev lo_ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (a : MosaicRequest) :=
  (pieceOf c x P m i a).outerStart
abbrev hi_ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (a : MosaicRequest) :=
  (pieceOf c x P m i a).outerStop
abbrev len_ (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (a : MosaicRequest) :=
  (P1302.place (pieceOf c x P m i a)).2

theorem spot_cut {i : ℕ} {a : MosaicRequest} (hc : isCut a = true) (b : Bool) :
    spotAt (pieceOf c x P m i a) b = (if b then hi_ c x P m i a else lo_ c x P m i a, some (len_ c x P m i a)) := by
  cases a with
  | chunk => exact spotAt_chunk _ _ _ _ _ _
  | central => rfl
  | _ => simp [isCut] at hc

theorem slice_facts (hx : c.Realized x P m) {i : ℕ} {a : MosaicRequest} (ha : (reqs c)[i]? = some a)
    (hc : isCut a = true) : lo_ c x P m i a < hi_ c x P m i a ∧ hi_ c x P m i a ≤ len_ c x P m i a ∧
      ((∀ lo hi k, timeAt a false ≠ some (.mark lo hi k)) → lo_ c x P m i a = 0) := by
  obtain ⟨hv, -⟩ := piece_valid hx ha
  have hv' := hv.2.2.2
  rw [P562.readMosaicPiece_request] at hv'
  cases a with
  | chunk a ε t u =>
    obtain ⟨n, e, side, runs, hj, hs, hl2, -, hst, hsp, hle⟩ := chunk_jump hx ha
    obtain ⟨-, h1, h2, -, -, -, h5, h6, -⟩ := hv'
    refine ⟨h6, hle.trans hl2.ge, fun h => ?_⟩
    change (pieceOf c x P m i (.chunk a ε t u)).outerStart = 0
    cases t with
    | mark lo hi k => exact absurd rfl (h lo hi k)
    | stop =>
      rw [hst] at h6
      simp only [mosaicTime, mul_one, Nat.floor_natCast] at h6
      omega
    | _ => rw [hst]; simp [mosaicTime]
  | central t u =>
    obtain ⟨h1, h2, -, -, -, h5, h6, h7⟩ := hv'
    refine ⟨h6, h7, fun h => ?_⟩
    have hst : (pieceOf c x P m i (.central t u)).outerStart = ⌊(palmBlue x:ℝ) * mosaicTime m t⌋₊ := rfl
    change (pieceOf c x P m i (.central t u)).outerStart = 0
    cases t with
    | mark lo hi k => exact absurd rfl (h lo hi k)
    | stop =>
      rw [hst] at h6
      simp only [mosaicTime, mul_one, Nat.floor_natCast] at h6
      omega
    | _ => rw [hst]; simp [mosaicTime]
  | _ => simp [isCut] at hc

theorem same_ring {i j : ℕ} {a b : MosaicRequest} (hc : isCut a = true)
    (h : ringId c x P m i a = ringId c x P m j b) :
    ((∃ n ε t u ε' t' u', a = .chunk n ε t u ∧ b = .chunk n ε' t' u') ∧
      (pieceOf c x P m i a).first = (pieceOf c x P m j b).first) ∨
    ∃ t u t' u', a = .central t u ∧ b = .central t' u' := by
  cases a <;> cases b <;> simp [ringId, isCut] at h hc ⊢
  exact ⟨h.1.symm, h.2⟩

theorem ring_apart (hx : c.Realized x P m) {i j : ℕ} {a b : MosaicRequest} (ha : (reqs c)[i]? = some a)
    (hb : (reqs c)[j]? = some b) (hc : isCut a = true) (h : ringId c x P m i a = ringId c x P m j b)
    (hij : i ≠ j) : hi_ c x P m i a ≤ lo_ c x P m j b ∨ hi_ c x P m j b ≤ lo_ c x P m i a := by
  have A := P865.adm_of hx.1
  rcases same_ring hc h with ⟨⟨n, ε, t, u, ε', t', u', rfl, rfl⟩, hf⟩ | ⟨t, u, t', u', rfl, rfl⟩
  · exact (P865.compete A.toFine ha rfl hb rfl hij.symm).2.2 rfl hf.symm
  · exact A.separate i _ j _ ha hb hij

/-- One mark cuts one ring, at one place. -/
theorem mark_ring (hx : c.Realized x P m) {i j : ℕ} {a b : MosaicRequest} (ha : (reqs c)[i]? = some a)
    (hb : (reqs c)[j]? = some b) (hc : isCut a = true) {s s' : Bool} {lo hi lo' hi' : ℚ} {k : ℕ}
    (h1 : timeAt a s = some (.mark lo hi k)) (h2 : timeAt b s' = some (.mark lo' hi' k)) :
    isCut b = true ∧ ringId c x P m i a = ringId c x P m j b ∧
      spotAt (pieceOf c x P m i a) s = spotAt (pieceOf c x P m j b) s' := by
  have hs := (spot_same hx ha hb h1 h2).2.2
  obtain ⟨-, -, hax⟩ := hx.1.1.2.2 i j a b ha hb _ _ _ _ k (timeAt_mem h1) (timeAt_mem h2)
  cases a with
  | chunk n ε t u =>
    cases b with
    | chunk n' ε' t' u' =>
      simp only [markAxis, Prod.mk.injEq, true_and] at hax
      obtain ⟨rfl, rfl, hr⟩ := hax
      obtain ⟨n1, e1, -, -, hj1, -, -, hf1, -⟩ := chunk_jump hx ha
      obtain ⟨n2, e2, -, -, hj2, -, -, hf2, -⟩ := chunk_jump hx hb
      rw [hr, hj2] at hj1
      cases hj1
      exact ⟨rfl, by simp only [ringId]; rw [hf1, hf2], hs⟩
    | _ => simp [markAxis] at hax
  | central t u =>
    cases b with
    | central t' u' => exact ⟨rfl, rfl, hs⟩
    | _ => simp [markAxis] at hax
  | _ => simp [isCut] at hc

/-- Slice j ends at the mark at which slice i begins. -/
def Follows (q : MosaicRequests) (i j : ℕ) : Prop :=
  ∃ a b, q[i]? = some a ∧ q[j]? = some b ∧ isCut a = true ∧ ∃ lo hi lo' hi' k,
    timeAt a false = some (.mark lo hi k) ∧ timeAt b true = some (.mark lo' hi' k)

/-- The slices of the ring of slice i, by syntax: the chains backwards meet. -/
def ringOf (q : MosaicRequests) (i : ℕ) : Finset ℕ :=
  (Finset.range q.length).filter fun j => (∃ b, q[j]? = some b ∧ isCut b = true) ∧
    ∃ z, Relation.ReflTransGen (Follows q) i z ∧ Relation.ReflTransGen (Follows q) j z

theorem ends_time {r : MosaicRequest} {t : MosaicTime} (h : P1300.endsAt r = some t) : timeAt r true = some t := by
  cases r <;> simp_all [P1300.endsAt, timeAt]

theorem begins_time {r : MosaicRequest} {t : MosaicTime} (h : timeAt r false = some t) :
    P1300.beginsAt r = some t := by
  cases r <;> simp_all [P1300.beginsAt, timeAt]

/-- Backwards from a slice: it begins at 0, or where the preceding slice of its ring ends. -/
theorem back (hx : c.Realized x P m) (hL : P1300.Linked (reqs c)) {i : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[i]? = some a) (hc : isCut a = true) : lo_ c x P m i a = 0 ∨
    ∃ j b, (reqs c)[j]? = some b ∧ isCut b = true ∧ Follows (reqs c) i j ∧
      ringId c x P m i a = ringId c x P m j b ∧ lo_ c x P m i a = hi_ c x P m j b := by
  by_cases h : ∀ lo hi k, timeAt a false ≠ some (.mark lo hi k)
  · exact .inl ((slice_facts hx ha hc).2.2 h)
  · push Not at h
    obtain ⟨lo, hi, k, h⟩ := h
    obtain ⟨b, hb, hb'⟩ := hL a (List.mem_of_getElem? ha) lo hi k (begins_time h)
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
    obtain ⟨h1, h2, h3⟩ := mark_ring hx ha hj hc h (ends_time hb')
    refine .inr ⟨j, b, hj, h1, ⟨a, b, ha, hj, hc, _, _, _, _, k, h, ends_time hb'⟩, h2, ?_⟩
    rw [spot_cut hc, spot_cut h1] at h3
    exact congrArg Prod.fst h3

theorem follows_ring (hx : c.Realized x P m) {i j : ℕ} (h : Relation.ReflTransGen (Follows (reqs c)) i j)
    {a : MosaicRequest} (ha : (reqs c)[i]? = some a) (hc : isCut a = true) :
    ∃ b, (reqs c)[j]? = some b ∧ isCut b = true ∧ ringId c x P m i a = ringId c x P m j b := by
  induction h with
  | refl => exact ⟨a, ha, hc, rfl⟩
  | tail _ h ih =>
    obtain ⟨b, hb, hb', h1⟩ := ih
    obtain ⟨b', d, e1, e2, -, _, _, _, _, k, h2, h3⟩ := h
    obtain rfl := Option.some.inj (hb.symm.trans e1)
    obtain ⟨h4, h5, -⟩ := mark_ring hx hb e2 hb' h2 h3
    exact ⟨d, e2, h4, h1.trans h5⟩

theorem root_slice (hx : c.Realized x P m) (hL : P1300.Linked (reqs c)) : ∀ (n i : ℕ) (a : MosaicRequest),
    (reqs c)[i]? = some a → isCut a = true → lo_ c x P m i a = n →
    ∃ z b, Relation.ReflTransGen (Follows (reqs c)) i z ∧ (reqs c)[z]? = some b ∧ isCut b = true ∧
      ringId c x P m i a = ringId c x P m z b ∧ lo_ c x P m z b = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i a ha hc hn
    rcases back hx hL ha hc with h | ⟨j, b, hb, hb', h1, h2, h3⟩
    · exact ⟨i, a, .refl, ha, hc, rfl, h⟩
    · have := (slice_facts hx hb hb').1
      obtain ⟨z, d, e1, e2, e3, e4, e5⟩ := ih _ (by omega) j b hb hb' rfl
      exact ⟨z, d, .head h1 e1, e2, e3, h2.trans e4, e5⟩

theorem mem_ringOf (hx : c.Realized x P m) (hL : P1300.Linked (reqs c)) {i j : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[i]? = some a) (hc : isCut a = true) : j ∈ ringOf (reqs c) i ↔
      ∃ b, (reqs c)[j]? = some b ∧ isCut b = true ∧ ringId c x P m i a = ringId c x P m j b := by
  constructor
  · intro h
    obtain ⟨-, ⟨b, hb, hb'⟩, z, h1, h2⟩ := Finset.mem_filter.1 h
    obtain ⟨d, hd, -, e1⟩ := follows_ring hx h1 ha hc
    obtain ⟨d', hd', -, e2⟩ := follows_ring hx h2 hb hb'
    obtain rfl := Option.some.inj (hd.symm.trans hd')
    exact ⟨b, hb, hb', e1.trans e2.symm⟩
  · rintro ⟨b, hb, hb', h⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hb).1, ⟨b, hb, hb'⟩, ?_⟩
    obtain ⟨z, d, e1, e2, e3, e4, e5⟩ := root_slice hx hL _ i a ha hc rfl
    obtain ⟨z', d', f1, f2, f3, f4, f5⟩ := root_slice hx hL _ j b hb hb' rfl
    have : z = z' := by
      by_contra hn
      have g1 := ring_apart hx e2 f2 e3 (e4.symm.trans (h.trans f4)) hn
      have g2 := (slice_facts hx e2 e3).1
      have g3 := (slice_facts hx f2 f3).1
      omega
    exact ⟨z, e1, this ▸ f1⟩

/-- Recorded outer count of slice number j of the requests. -/
def outerOf (c : FiniteChartCode) (k : RawChartKey c) (j : ℕ) : ℕ :=
  (firstValue c k.2.2.1 (.outer (chunkRank (reqs c) j))).toNat

theorem cut_chunk {a : MosaicRequest} (h : isCut a = true) : a.isChunk = true := by
  cases a <;> simp_all [isCut, MosaicRequest.isChunk]

theorem rank_lt {j : ℕ} {a : MosaicRequest} (ha : (reqs c)[j]? = some a) (hc : isCut a = true) :
    chunkRank (reqs c) j < c.key.schema.chunks :=
  (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ ha (cut_chunk hc))).1

theorem outerOf_eq {j : ℕ} {a : MosaicRequest} (ha : (reqs c)[j]? = some a) (hc : isCut a = true) :
    outerOf c (rawChartKey c x P m) j = hi_ c x P m j a - lo_ c x P m j a :=
  P1302.keyOuter_eq (c := c) ⟨_, rank_lt ha hc⟩ (P865.outer_value ha (cut_chunk hc))

/-- THE LENGTH OF A RING is a fixed sum of recorded outer counts. -/
theorem ring_length (hx : c.Realized x P m) (hL : P1300.Linked (reqs c)) {i : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[i]? = some a) (hc : isCut a = true) :
    len_ c x P m i a = ∑ j ∈ ringOf (reqs c) i, outerOf c (rawChartKey c x P m) j := by
  have A := P865.adm_of hx.1
  have hz : ((len_ c x P m i a : ℕ) : ℤ) =
      ∑ j ∈ ringOf (reqs c) i, P865.outerAt x P m (reqs c) j := by
    cases a with
    | chunk n ε t u =>
      obtain ⟨n1, e, side, runs, hj, hs, hl2, hf, -⟩ := chunk_jump hx ha
      have he : (mosaicTrace x n)[P865.firstAt x P m (reqs c) i]? = some e := by
        rw [P865.firstAt_eq ha, hf]; exact (P1302.jump_read hj).1
      have hi : i ∈ P865.rings (reqs c) n := P865.mem_rings.2 ⟨_, ha, rfl, rfl⟩
      rw [show len_ c x P m i (.chunk n ε t u) = runs.length from hl2, ← (P865.ring_lengths A hi he hs).1]
      refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
      rw [mem_ringOf hx hL ha hc, Finset.mem_filter, P865.mem_rings]
      constructor
      · rintro ⟨⟨b, hb, hb', rfl⟩, h⟩
        refine ⟨b, hb, ?_⟩
        rw [P865.firstAt_eq ha, P865.firstAt_eq hb] at h
        cases b with
        | chunk n' ε' t' u' =>
          refine ⟨rfl, ?_⟩
          simp only [ringId, Prod.mk.injEq, true_and]
          exact ⟨rfl, h.symm⟩
        | face n' ε' =>
          exfalso
          have hji : j ≠ i := by rintro rfl; rw [ha] at hb; cases hb
          have h1 := (P865.compete A.toFine ha rfl hb rfl hji).2.2 rfl h
          obtain ⟨_, e2, _, _, runs2, -, he2, -, hev, -, hs2, h2, h3, -⟩ := P865.ring_read (r := .face n' ε') rfl (A.valid j _ hb)
          have h4 := slice_facts hx ha rfl
          have h5 : (readMosaicPiece x P (reqs c) m j (.face n' ε')).outerStart = 0 ∧
              (readMosaicPiece x P (reqs c) m j (.face n' ε')).outerStop = runs2.length := by
            rcases hj' : mosaicJump x n' P ε' true (m.2[j]?.getD 0) with _ | ⟨n2, e3⟩
            · simp [readMosaicPiece, MosaicRequest.address, hj'] at hev
            · simp [readMosaicPiece, MosaicRequest.address, hj'] at hev ⊢
              rw [hev, hs2]
          rw [h, ← P865.firstAt_eq ha] at he2
          obtain rfl := Option.some.inj (he.symm.trans he2)
          rw [hs] at hs2; cases hs2
          have h6 : hi_ c x P m i (.chunk n' ε t u) ≤ runs.length := h4.2.1.trans hl2.le
          have h7 : lo_ c x P m i (.chunk n' ε t u) < hi_ c x P m i (.chunk n' ε t u) := h4.1
          have h8 : hi_ c x P m i (.chunk n' ε t u) ≤ 0 ∨ runs.length ≤ lo_ c x P m i (.chunk n' ε t u) :=
            h1.imp (fun h => h.trans h5.1.le) (fun h => h5.2.ge.trans h)
          generalize hi_ c x P m i (.chunk n' ε t u) = A at h6 h7 h8
          generalize lo_ c x P m i (.chunk n' ε t u) = B at h6 h7 h8
          omega
        | _ => simp [P865.isRing] at hb'
      · rintro ⟨b, hb, hb', h⟩
        rcases same_ring hc h with ⟨⟨_, _, _, _, ε', t', u', h1, rfl⟩, h2⟩ | ⟨_, _, _, _, h1, -⟩
        · cases h1
          exact ⟨⟨_, hb, rfl, rfl⟩, by rw [P865.firstAt_eq ha, P865.firstAt_eq hb]; exact h2.symm⟩
        · cases h1
    | central t u =>
      obtain ⟨pair, hp⟩ := P1343.cut_exists (A.valid i _ ha) rfl
      rw [show len_ c x P m i (.central t u) = palmBlue x from rfl, ← (P865.central_lengths A hp).1]
      refine Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
      rw [mem_ringOf hx hL ha hc, P865.mem_centrals]
      constructor
      · rintro ⟨t', u', hb⟩
        exact ⟨_, hb, rfl, rfl⟩
      · rintro ⟨b, hb, hb', h⟩
        rcases same_ring hc h with ⟨⟨_, _, _, _, _, _, _, h1, -⟩, -⟩ | ⟨_, _, t', u', -, rfl⟩
        · cases h1
        · exact ⟨t', u', hb⟩
    | _ => simp [isCut] at hc
  have hw : ∀ j ∈ ringOf (reqs c) i, P865.outerAt x P m (reqs c) j = (outerOf c (rawChartKey c x P m) j : ℤ) := by
    intro j hj
    obtain ⟨b, hb, hb', -⟩ := (mem_ringOf hx hL ha hc).1 hj
    rw [outerOf_eq hb hb']
    simp [P865.outerAt, P865.pieceAt, hb, MosaicPiece.outerCount]
  rw [Finset.sum_congr rfl hw] at hz
  exact_mod_cast hz

/-- THE PLACE OF A CUT OF A RING is a sum of recorded outer counts, the own one among them. -/
theorem ring_place (hx : c.Realized x P m) (hL : P1300.Linked (reqs c)) : ∀ (n i : ℕ) (a : MosaicRequest),
    (reqs c)[i]? = some a → isCut a = true → hi_ c x P m i a = n →
    ∃ J ⊆ ringOf (reqs c) i, i ∈ J ∧ (∀ j ∈ J, ∃ b, (reqs c)[j]? = some b ∧ isCut b = true ∧ hi_ c x P m j b ≤ n) ∧
      n = ∑ j ∈ J, outerOf c (rawChartKey c x P m) j := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i a ha hc hn
    have h0 := slice_facts hx ha hc
    have hw := outerOf_eq (x := x) (P := P) (m := m) ha hc
    rcases back hx hL ha hc with h | ⟨j, b, hb, hb', h1, h2, h3⟩
    · refine ⟨{i}, ?_, by simp, ?_, by rw [Finset.sum_singleton]; omega⟩
      · rw [Finset.singleton_subset_iff, mem_ringOf hx hL ha hc]; exact ⟨a, ha, hc, rfl⟩
      · intro j hj; rw [Finset.mem_singleton] at hj; subst hj; exact ⟨a, ha, hc, hn.le⟩
    · obtain ⟨J, hJ, hi, hle, hs⟩ := ih (hi_ c x P m j b) (by omega) j b hb hb' rfl
      have hni : i ∉ J := fun hi' => by
        obtain ⟨a', ha', -, h4⟩ := hle i hi'
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        omega
      refine ⟨insert i J, ?_, by simp, ?_, ?_⟩
      · refine Finset.insert_subset ?_ fun d hd => ?_
        · rw [mem_ringOf hx hL ha hc]; exact ⟨a, ha, hc, rfl⟩
        · obtain ⟨e, he, he', h4⟩ := (mem_ringOf hx hL hb hb').1 (hJ hd)
          exact (mem_ringOf hx hL ha hc).2 ⟨e, he, he', h2.trans h4⟩
      · intro d hd
        rcases Finset.mem_insert.1 hd with rfl | hd
        · exact ⟨a, ha, hc, hn.le⟩
        · obtain ⟨e, he, he', h4⟩ := hle d hd
          exact ⟨e, he, he', by omega⟩
      · rw [Finset.sum_insert hni, ← hs]; omega

end CriticalFK.P1752
