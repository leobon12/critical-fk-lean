import CriticalFK.P1986Chart
import CriticalFK.P1681Count
import CriticalFK.P1752Ring
import CriticalFK.P1646Rank
import CriticalFK.P1343Ring

/-! P1986. The recorded integers of a run as combinations (`Cb`): coordinates, outer and inner numbers of a slice, the cuts of a ring. -/
noncomputable section
open Set Filter Topology
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P1752 (isCut Follows ringId timeAt)
open P965 (innerBefore)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {s : ChartScales} {A : Set ℕ} {E : Set BirthMark}

/-- The indices of a set of marks. -/
def Eix (c : FiniteChartCode) (E : Set BirthMark) : Set (Ix c) :=
  {i | ∃ q b, i = .inl q ∧ b ∈ E ∧ c.key.schema.first[q] = .freshMark (Encodable.encode b.1) b.2}

/-- One combination of the integers of the keys, without the marks in E; the slices in A are counted from inside. -/
abbrev Cb (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (A : Set ℕ) (E : Set BirthMark) (y : ℕ → ℤ) : Prop :=
  Comb (RR c Q M X A) (Eix c E) y

theorem Cb.empty {y : ℕ → ℤ} (h : Cb c Q M X A E y) : Cb c Q M X A ∅ y := Comb.mono h fun _ ⟨_, _, _, h, _⟩ => absurd h (notMem_empty _)

/-- A coordinate which is no mark. -/
theorem cb_first {K : S12.CoordinateKey} (hK : K ∈ c.key.schema.first) (hf : ∀ b n, K ≠ .freshMark b n) (hA : ∀ k ∈ A, K ≠ .outer k) :
    Cb c Q M X A E fun j => mosaicFirstValue (X j) (Q j) c.key.requests (M j) K := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one hK
  refine (Comb.base (i := (.inl q : Ix c)) ?_).congr (.of_forall fun j => ?_)
  · rintro ⟨q', b, h1, -, h2⟩
    cases h1
    rw [hq] at h2; exact hf _ _ h2
  · have h1 : corr c (Q j) (M j) (X j) A K = 0 := by
      cases K with
      | outer k => exact ite_eq_right fun h => hA k h rfl
      | _ => rfl
    simp only [RR, rawOf, hq, h1, add_zero, chartCoordinates]

/-- A mark. -/
theorem cb_mark {b : BirthMark} (hb : b ∈ c.key.marks) : ∃ q : Fin c.firsts, c.key.schema.first[q] = .freshMark (Encodable.encode b.1) b.2 ∧
    (∀ A j, RR c Q M X A (.inl q) j = birthMarkValue (X j) b) ∧ (b ∉ E → ∀ A, Cb c Q M X A E fun j => birthMarkValue (X j) b) := by
  have hK : S12.CoordinateKey.freshMark (Encodable.encode b.1) b.2 ∈ c.key.schema.first :=
    List.mem_append_right _ (List.mem_map.2 ⟨b, hb, rfl⟩)
  obtain ⟨q, hq⟩ := P1960.keyForm_one hK
  have h1 : ∀ A j, RR c Q M X A (.inl q) j = birthMarkValue (X j) b := fun A j => by
    simp only [RR, rawOf, hq, corr, add_zero, chartCoordinates, Encodable.encodek, Option.getD_some]
  refine ⟨q, hq, h1, fun hE A => (Comb.base (i := (.inl q : Ix c)) ?_).congr (.of_forall fun j => (h1 A j).symm)⟩
  rintro ⟨q', b', h2, h3, h4⟩
  cases h2
  rw [hq] at h4
  injection h4 with h5 h6
  have h5 := Encodable.encode_injective h5
  exact hE (by rwa [show b = b' from Prod.ext h5 h6])

/-- The least partial sums of a sweep. -/
theorem cb_low {i a t u} (hi : (requests c)[i]? = some (.sweep a t u)) (α : Fin 2) :
    Cb c Q M X A E fun j => wl (keyWord c (keyOf c (Q j) (M j) (X j)) (sweepRank (requests c) i)) α := by
  have hlt : sweepRank (requests c) i < c.key.schema.sweeps :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ hi rfl)).1
  exact Comb.base (R := RR c Q M X A) (i := (.inr (⟨_, hlt⟩, α) : Ix c)) fun ⟨_, _, h, _⟩ => by cases h

/-- Outer number of a slice. -/
theorem cb_outer {i r} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) (hA : chunkRank (requests c) i ∉ A) :
    Cb c Q M X A E fun j => P865.outerAt (X j) (Q j) (M j) (requests c) i := by
  refine (cb_first (P1960.outer_mem' hi hr) (by simp) fun k hk h => ?_).congr (.of_forall fun j => ?_)
  · injection h with h; exact hA (h ▸ hk)
  · simp [mosaicFirstValue, P865.outer_value hi hr, P865.outerAt, P865.pieceAt, hi]

/-- Inner number of a slice. -/
theorem cb_inner {i r} (hi : (requests c)[i]? = some r) (hr : r.isChunk = true) (hA : chunkRank (requests c) i ∈ A) :
    Cb c Q M X A E fun j => P865.innerAt (X j) (Q j) (M j) (requests c) i := by
  obtain ⟨q, hq⟩ := P1960.keyForm_one (P1960.outer_mem' hi hr)
  have hlt : chunkRank (requests c) i < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hi hr)).1
  refine (Comb.base (i := (.inl q : Ix c)) ?_).congr (.of_forall fun j => ?_)
  · rintro ⟨q', b, h1, -, h2⟩
    cases h1
    rw [show c.key.schema.first[q] = _ from hq] at h2; cases h2
  · have e : (chartCoordinates c.key (X j) (Q j) (M j)).e ⟨_, hlt⟩ =
        P865.innerAt (X j) (Q j) (M j) (requests c) i - P865.outerAt (X j) (Q j) (M j) (requests c) i := by
      change mosaicInner (X j) (Q j) c.key.requests (M j) ⟨_, hlt⟩ - mosaicOuter (X j) (Q j) c.key.requests (M j) ⟨_, hlt⟩ = _
      simp only [mosaicInner, mosaicOuter, P865.outer_value hi hr, P865.innerAt, P865.outerAt, P865.pieceAt, hi, Option.map_some, Option.getD_some]
    have e2 : mosaicFirstValue (X j) (Q j) c.key.requests (M j) (.outer (chunkRank (requests c) i)) = P865.outerAt (X j) (Q j) (M j) (requests c) i := by
      simp [mosaicFirstValue, P865.outer_value hi hr, P865.outerAt, P865.pieceAt, hi]
    have e3 : c.key.schema.first[q] = .outer (chunkRank (requests c) i) := hq
    simp only [RR, rawOf, e3, corr, hA, ite_true, disc, dite_eq_left hlt, chartCoordinates] at e ⊢
    rw [e, e2]; ring

/-! The cuts of a ring. -/

/-- Inner bases of the ring of a piece below an outer number. -/
def ibAt {x : PalmSample} (p : MosaicPiece x) (o : ℕ) : ℕ :=
  match p.request with
  | .central _ _ => innerBefore (centralPanel x) o
  | _ => match (p.events.head?).map (·.step) with
    | some (F14.Step.face _ runs) => (runs.take o).sum
    | _ => 0

variable {P : ℝ} {m : MosaicMarks} {x : PalmSample}

abbrev pcs (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) (r : MosaicRequest) : MosaicPiece x := readMosaicPiece x P (requests c) m i r

theorem ib_zero {x : PalmSample} (p : MosaicPiece x) : ibAt p 0 = 0 := by
  unfold ibAt
  split
  · simp [innerBefore]
  · split <;> simp

theorem ib_step (h : Draft c P m x) {i r} (hi : (requests c)[i]? = some r) (hr : isCut r = true) :
    (ibAt (pcs c P m x i r) (pcs c P m x i r).outerStop : ℤ) = ibAt (pcs c P m x i r) (pcs c P m x i r).outerStart + P865.innerAt x P m (requests c) i := by
  obtain ⟨h1, h2, -⟩ := P1752.slice_facts (real' h) hi hr
  have h1 : (pcs c P m x i r).outerStart < (pcs c P m x i r).outerStop := h1
  have e : P865.innerAt x P m (requests c) i = (pcs c P m x i r).innerCount := by simp [P865.innerAt, P865.pieceAt, hi]
  rw [e]
  cases r with
  | chunk n ε t u =>
    obtain ⟨l, e, s, runs, h3, h4, -⟩ := P1752.chunk_jump (real' h) hi
    have hev : (pcs c P m x i (.chunk n ε t u)).events = [e] := by
      have h3 : mosaicJump x n P ε true (m.2[i]?.getD 0) = some (l, e) := h3
      simp [readMosaicPiece, MosaicRequest.address, h3]
    have hrq : (pcs c P m x i (.chunk n ε t u)).request = .chunk n ε t u := P562.readMosaicPiece_request _ _ _ _ _ _
    simp only [ibAt, MosaicPiece.innerCount, hrq, hev, List.head?_cons, Option.map_some, h4, MosaicPiece.outerCount]
    generalize (pcs c P m x i (.chunk n ε t u)).outerStart = u1 at h1 ⊢
    generalize (pcs c P m x i (.chunk n ε t u)).outerStop = u2 at h1 ⊢
    norm_cast
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h1
    rw [show u1 + d + 1 - u1 = d + 1 by omega, show u1 + d + 1 = u1 + (d + 1) by omega, List.take_add, List.sum_append]
  | central t u =>
    have hrq : (pcs c P m x i (.central t u)).request = .central t u := P562.readMosaicPiece_request _ _ _ _ _ _
    obtain ⟨pair, hp⟩ := P1960.root_cut (real' h)
    obtain ⟨-, ⟨f, g, hR⟩, -⟩ := P1343.central_tidy hp
    obtain ⟨R, S, hR1, -, hb, -⟩ := hR.ex
    have h2 : (pcs c P m x i (.central t u)).outerStop ≤ palmBlue x := h2
    simp only [ibAt, MosaicPiece.innerCount, hrq, MosaicPiece.outerCount]
    generalize (pcs c P m x i (.central t u)).outerStart = u1 at h1 ⊢
    generalize (pcs c P m x i (.central t u)).outerStop = u2 at h1 h2 ⊢
    have h3 := congrArg List.length (hR1.interval (P := fun i => u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) (u := u1) h2
      fun i hi => by rw [hb i hi]; rfl)
    rw [List.length_map, List.length_range'] at h3
    have h3 : (List.finRange (centralPanel x).length).countP (fun i => decide ((u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) ∧
        (centralPanel x).outerBase i = true)) = u2 - u1 := by
      rw [List.countP_eq_length_filter]; convert h3
    unfold innerBefore
    simp only [← List.countP_eq_length_filter]
    have h4 : (List.finRange (centralPanel x).length).countP (fun i => decide (u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2)) +
        (List.finRange (centralPanel x).length).countP (fun i => decide ((centralPanel x).outerBase i = false ∧ (centralPanel x).baseIndex i < u1)) =
        (List.finRange (centralPanel x).length).countP (fun i => decide ((u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) ∧ (centralPanel x).outerBase i = true)) +
        (List.finRange (centralPanel x).length).countP (fun i => decide ((centralPanel x).outerBase i = false ∧ (centralPanel x).baseIndex i < u2)) := by
      induction List.finRange (centralPanel x).length with
      | nil => rfl
      | cons i l ih =>
        simp only [List.countP_cons]
        have : (if decide (u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) = true then 1 else 0) +
            (if decide ((centralPanel x).outerBase i = false ∧ (centralPanel x).baseIndex i < u1) = true then 1 else 0) =
            (if decide ((u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) ∧ (centralPanel x).outerBase i = true) = true then 1 else 0) +
            (if decide ((centralPanel x).outerBase i = false ∧ (centralPanel x).baseIndex i < u2) = true then 1 else 0) := by
          cases (centralPanel x).outerBase i <;> simp only [decide_eq_true_eq, true_and, false_and, and_true, and_false, reduceCtorEq, ite_false] <;>
            split_ifs <;> omega
        omega
    have h5 : (List.finRange (centralPanel x).length).countP (fun i => decide ((u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2) ∧ (centralPanel x).outerBase i = true)) ≤
        (List.finRange (centralPanel x).length).countP (fun i => decide (u1 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < u2)) :=
      List.countP_mono_left fun i _ hi => decide_eq_true (of_decide_eq_true hi).1
    omega
  | _ => simp [isCut] at hr

/-- A slice begins where the slice before it in the same ring ends. -/
theorem follow_step (h : Draft c P m x) {i j r r'} (hi : (requests c)[i]? = some r) (hj : (requests c)[j]? = some r') (hf : Follows (requests c) i j) :
    isCut r' = true ∧ ringId c x P m i r = ringId c x P m j r' ∧ (pcs c P m x i r).outerStart = (pcs c P m x j r').outerStop ∧
      ∀ o, ibAt (pcs c P m x i r) o = ibAt (pcs c P m x j r') o := by
  obtain ⟨a, b, h1, h2, hc, lo, hi', lo', hi'', k, h3, h4⟩ := hf
  obtain rfl := Option.some.inj (hi.symm.trans h1)
  obtain rfl := Option.some.inj (hj.symm.trans h2)
  obtain ⟨g1, g2, g3⟩ := P1752.mark_ring (real' h) hi hj hc h3 h4
  have g2 : ringId c x P m i r = ringId c x P m j r' := g2
  rw [P1752.spot_cut hc, P1752.spot_cut g1] at g3
  refine ⟨g1, g2, congrArg Prod.fst g3, fun o => ?_⟩
  rcases P1752.same_ring hc g2 with ⟨⟨n, ε, t, u, ε', t', u', rfl, rfl⟩, hf⟩ | ⟨t, u, t', u', rfl, rfl⟩
  · obtain ⟨l, e, s, runs, k1, k2, -, k3, -⟩ := P1752.chunk_jump (real' h) hi
    obtain ⟨l', e', s', runs', k1', k2', -, k3', -⟩ := P1752.chunk_jump (real' h) hj
    have k1 : mosaicJump x n P ε true (m.2[i]?.getD 0) = some (l, e) := k1
    have k1' : mosaicJump x n P ε' true (m.2[j]?.getD 0) = some (l', e') := k1'
    have hl : l = l' := k3.symm.trans (hf.trans k3')
    subst hl
    obtain rfl := Option.some.inj ((P1302.jump_read k1).1.symm.trans (P1302.jump_read k1').1)
    unfold ibAt
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request]
    simp [readMosaicPiece, MosaicRequest.address, k1, k1']
  · unfold ibAt
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request]

theorem outer_step (h : Draft c P m x) {i r} (hi : (requests c)[i]? = some r) (hr : isCut r = true) :
    ((pcs c P m x i r).outerStop : ℤ) = (pcs c P m x i r).outerStart + P865.outerAt x P m (requests c) i := by
  obtain ⟨h1, -⟩ := P1752.slice_facts (real' h) hi hr
  have h1 : (pcs c P m x i r).outerStart < (pcs c P m x i r).outerStop := h1
  have h2 : P865.outerAt x P m (requests c) i = (((pcs c P m x i r).outerStop - (pcs c P m x i r).outerStart : ℕ) : ℤ) := by
    simp [P865.outerAt, P865.pieceAt, hi, MosaicPiece.outerCount]
  rw [h2]; omega

/-- **The cuts of a ring**, counted from outside or from inside. -/
theorem cut_cb (H : Run c Q M X s) : ∀ (n i : ℕ) (r : MosaicRequest), (requests c)[i]? = some r → isCut r = true →
    (pcs c (Q 0) (M 0) (X 0) i r).outerStart = n →
    ((∀ i', Relation.ReflTransGen (Follows (requests c)) i i' → chunkRank (requests c) i' ∉ A) →
      (Cb c Q M X A E fun j => ((pcs c (Q j) (M j) (X j) i r).outerStart : ℤ)) ∧ Cb c Q M X A E fun j => ((pcs c (Q j) (M j) (X j) i r).outerStop : ℤ)) ∧
    ((∀ i', Relation.ReflTransGen (Follows (requests c)) i i' → chunkRank (requests c) i' ∈ A) →
      (Cb c Q M X A E fun j => (ibAt (pcs c (Q j) (M j) (X j) i r) (pcs c (Q j) (M j) (X j) i r).outerStart : ℤ)) ∧
      Cb c Q M X A E fun j => (ibAt (pcs c (Q j) (M j) (X j) i r) (pcs c (Q j) (M j) (X j) i r).outerStop : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn
    have hch := P1752.cut_chunk hr
    suffices h : ((∀ i', Relation.ReflTransGen (Follows (requests c)) i i' → chunkRank (requests c) i' ∉ A) →
        Cb c Q M X A E fun j => ((pcs c (Q j) (M j) (X j) i r).outerStart : ℤ)) ∧
        ((∀ i', Relation.ReflTransGen (Follows (requests c)) i i' → chunkRank (requests c) i' ∈ A) →
        Cb c Q M X A E fun j => (ibAt (pcs c (Q j) (M j) (X j) i r) (pcs c (Q j) (M j) (X j) i r).outerStart : ℤ)) by
      refine ⟨fun hA => ⟨h.1 hA, ?_⟩, fun hA => ⟨h.2 hA, ?_⟩⟩
      · exact ((h.1 hA).add (cb_outer hi hch (hA i .refl))).congr (.of_forall fun j => outer_step (H.draft j) hi hr)
      · exact ((h.2 hA).add (cb_inner hi hch (hA i .refl))).congr (.of_forall fun j => ib_step (H.draft j) hi hr)
    by_cases hm : ∀ lo hi k, timeAt r false ≠ some (.mark lo hi k)
    · have h0 : ∀ j, (pcs c (Q j) (M j) (X j) i r).outerStart = 0 := fun j => (P1752.slice_facts (real' (H.draft j)) hi hr).2.2 hm
      exact ⟨fun _ => (Comb.const _ _ 0).congr (.of_forall fun j => by simp [h0 j]), fun _ => (Comb.const _ _ 0).congr (.of_forall fun j => by simp [h0 j, ib_zero])⟩
    · push Not at hm
      obtain ⟨lo, hi', k, hm⟩ := hm
      obtain ⟨b, hb, hb'⟩ := (st' (H.draft 0)).link r (List.mem_of_getElem? hi) lo hi' k (P1752.begins_time hm)
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hb
      have hf : Follows (requests c) i j' := ⟨r, b, hi, hj', hr, _, _, _, _, k, hm, P1752.ends_time hb'⟩
      have key := fun j => follow_step (H.draft j) hi hj' hf
      have h1 := (P1752.slice_facts (real' (H.draft 0)) hj' (key 0).1).1
      have h1 : (pcs c (Q 0) (M 0) (X 0) j' b).outerStart < (pcs c (Q 0) (M 0) (X 0) j' b).outerStop := h1
      have := ih _ (by rw [← hn, (key 0).2.2.1]; exact h1) j' b hj' (key 0).1 rfl
      refine ⟨fun hA => ((this.1 fun i' hi' => hA i' (.head hf hi')).2).congr (.of_forall fun j => ?_),
        fun hA => ((this.2 fun i' hi' => hA i' (.head hf hi')).2).congr (.of_forall fun j => ?_)⟩
      · exact congrArg Nat.cast (key j).2.2.1
      · rw [(key j).2.2.2, (key j).2.2.1]

end CriticalFK.P1986
