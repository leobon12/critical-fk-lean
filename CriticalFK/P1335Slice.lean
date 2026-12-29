import CriticalFK.P1335Defs

/-! P1335: what a valid slice reads: its two cuts, its discrepancy as a difference of two values of `disc`, its ring. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- An outer cut: an end of the ring or a neutral mark. -/
def Plain (m : MosaicMarks) (t : MosaicTime) : Prop := t.Interior m ∧ t.isJumpCut = false

theorem Plain.cases {t : MosaicTime} (h : Plain m t) : t = .start ∨ t = .stop ∨ ∃ lo hi k, t = .mark lo hi k := by
  obtain ⟨-, h⟩ := h
  cases t <;> simp_all [MosaicTime.isJumpCut]

theorem take_sum (runs : List ℕ) {lo hi : ℕ} (h : lo ≤ hi) :
    (runs.take hi).sum = (runs.take lo).sum + ((runs.drop lo).take (hi - lo)).sum := by
  rw [← List.sum_append, ← List.take_add, Nat.add_sub_cancel' h]

/-- Everything which is used of one slice. -/
structure Slice (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) : Prop where
  start : (readMosaicPiece x P q m i r).outerStart = cutAt x P m r (m.2[i]?.getD 0) (cuts r).1
  stop : (readMosaicPiece x P q m i r).outerStop = cutAt x P m r (m.2[i]?.getD 0) (cuts r).2
  lt : cutAt x P m r (m.2[i]?.getD 0) (cuts r).1 < cutAt x P m r (m.2[i]?.getD 0) (cuts r).2
  le : cutAt x P m r (m.2[i]?.getD 0) (cuts r).2 ≤ ringSize x P r (m.2[i]?.getD 0)
  value : ((readMosaicPiece x P q m i r).innerCount : ℤ) - (readMosaicPiece x P q m i r).outerCount =
    disc x P r (m.2[i]?.getD 0) (cutAt x P m r (m.2[i]?.getD 0) (cuts r).2) -
      disc x P r (m.2[i]?.getD 0) (cutAt x P m r (m.2[i]?.getD 0) (cuts r).1)
  plain : Plain m (cuts r).1 ∧ Plain m (cuts r).2

/-- The ring of a slice which is not central. -/
structure Exposed (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest)
    (e : PeelEvent (ST1.representative x.2.1.1.1)) (side : F14.Side) : Prop where
  read : (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e
  last : (readMosaicPiece x P q m i r).last = (readMosaicPiece x P q m i r).first + 1
  step : e.step = .face side (ringRuns x P r (m.2[i]?.getD 0))
  large : 0 < P1343.cut r ∧ (P1343.cut r : ℝ) * P < max (ringRuns x P r (m.2[i]?.getD 0)).length (ringRuns x P r (m.2[i]?.getD 0)).sum

theorem ring_slice {i : ℕ} {r : MosaicRequest} (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    r.isChunk = true → (∀ t u, r ≠ .central t u) → Slice x P q m i r ∧ ∃ e side, Exposed x P q m i r e side := by
  intro hc hne
  cases r with
  | fresh | sweep | bridge | terminal => simp [MosaicRequest.isChunk] at hc
  | central t u => exact absurd rfl (hne t u)
  | face n κ =>
    unfold readMosaicPiece at hv
    dsimp only [MosaicRequest.address] at hv
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; exact absurd hv.2.1 (by simp)
    | some je =>
      obtain ⟨l, e⟩ := je
      rw [hj] at hv
      obtain ⟨-, h1, -, h2, -⟩ := hv
      dsimp only at h1 h2
      obtain ⟨a3, side, runs, a4, a6⟩ := P1343.jump_read hj
      obtain ⟨c, hcc⟩ := P1118.caller_of_trace a3
      obtain ⟨z, hz, hpe, -⟩ := P872.step_data hcc a3
      have a5 : 0 < runs.length := (P1343.event_face hpe a4).1
      have hR : ringRuns x P (.face n κ) (m.2[i]?.getD 0) = runs := by simp [ringRuns, hj, a4, P1311.runsOf]
      have hE : Exposed x P q m i (.face n κ) e side := by
        refine ⟨?_, ?_, by rw [hR, a4], ?_⟩
        · simpa [readMosaicPiece, MosaicRequest.address, hj] using a3
        · simp [readMosaicPiece, MosaicRequest.address, hj]
        · rw [hR]; exact ⟨h2, a6⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨trivial, rfl⟩, ⟨trivial, rfl⟩⟩, e, side, hE⟩ <;>
        simp [readMosaicPiece, MosaicRequest.address, hj, a4, cutAt, cuts, ringSize, hR, mosaicTime, a5,
          MosaicPiece.innerCount, MosaicPiece.outerCount, disc]
  | chunk n κ t u =>
    unfold readMosaicPiece at hv
    dsimp only [MosaicRequest.address] at hv
    cases hj : mosaicJump x n P κ true (m.2[i]?.getD 0) with
    | none => rw [hj] at hv; exact absurd hv.2.1 (by simp)
    | some je =>
      obtain ⟨l, e⟩ := je
      rw [hj] at hv
      obtain ⟨-, h1, -, h2, p1, p2, p3, p4, -, -, h5, -, h6⟩ := hv
      dsimp only at h1 h2 h5 h6
      obtain ⟨a3, side, runs, a4, a6⟩ := P1343.jump_read hj
      obtain ⟨e', he', side', runs', hs', hle⟩ := h6
      obtain rfl := List.mem_singleton.mp he'
      rw [a4] at hs'; cases hs'
      rw [a4] at h5 hle
      dsimp only at h5 hle
      have hR : ringRuns x P (.chunk n κ t u) (m.2[i]?.getD 0) = runs := by simp [ringRuns, hj, a4, P1311.runsOf]
      have hE : Exposed x P q m i (.chunk n κ t u) e' side := by
        refine ⟨?_, ?_, by rw [hR, a4], ?_⟩
        · simpa [readMosaicPiece, MosaicRequest.address, hj] using a3
        · simp [readMosaicPiece, MosaicRequest.address, hj]
        · rw [hR]; exact ⟨h2, a6⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ⟨p1, p3⟩, ⟨p2, p4⟩⟩, e', side, hE⟩
      · simp [readMosaicPiece, MosaicRequest.address, hj, a4, cutAt, cuts, ringSize, hR]
      · simp [readMosaicPiece, MosaicRequest.address, hj, a4, cutAt, cuts, ringSize, hR]
      · simpa only [cutAt, cuts, ringSize, hR] using h5
      · simpa only [cutAt, cuts, ringSize, hR] using hle
      · have h7 := take_sum runs h5.le
        simp only [readMosaicPiece, MosaicRequest.address, hj, a4, cutAt, cuts, ringSize, hR,
          MosaicPiece.innerCount, MosaicPiece.outerCount, disc, List.head?_cons, Option.map_some]
        rw [h7]
        push_cast [Nat.cast_sub h5.le]
        ring

theorem central_slice {i : ℕ} {t u : MosaicTime} (hv : (readMosaicPiece x P q m i (.central t u)).Valid P q m) :
    Slice x P q m i (.central t u) := by
  obtain ⟨pair, hp⟩ := P1343.cut_exists hv rfl
  obtain ⟨-, -, -, p1, p2, p3, p4, -, -, h5, h6⟩ := hv
  refine ⟨rfl, rfl, h5, h6, ?_, ⟨p1, p3⟩, ⟨p2, p4⟩⟩
  have h7 := P1681.inner_central hp h6
  have h8 := P1681.inner_central hp (h5.le.trans h6)
  set lo := (readMosaicPiece x P q m i (.central t u)).outerStart with hlo
  set hi := (readMosaicPiece x P q m i (.central t u)).outerStop with hhi
  have h9 : ((List.finRange (centralPanel x).length).filter fun i => 0 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length =
      ((List.finRange (centralPanel x).length).filter fun i => 0 ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < lo).length +
      ((List.finRange (centralPanel x).length).filter fun i => lo ≤ (centralPanel x).baseIndex i ∧ (centralPanel x).baseIndex i < hi).length := by
    generalize List.finRange (centralPanel x).length = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, zero_le, true_and, decide_eq_true_eq] at ih ⊢
      split_ifs <;> (try simp only [List.length_cons]) <;> omega
  have h10 : P965.innerBefore (centralPanel x) lo ≤ P965.innerBefore (centralPanel x) hi := by
    unfold P965.innerBefore
    refine (List.monotone_filter_right _ fun i hi' => ?_).length_le
    simp only [decide_eq_true_eq] at hi' ⊢
    exact ⟨hi'.1, hi'.2.trans h5⟩
  have e1 : (readMosaicPiece x P q m i (.central t u)).innerCount =
      ((List.finRange (centralPanel x).length).filter fun i => lo ≤ (centralPanel x).baseIndex i ∧
        (centralPanel x).baseIndex i < hi).length - (hi - lo) := rfl
  have e2 : (readMosaicPiece x P q m i (.central t u)).outerCount = hi - lo := rfl
  change _ = ((P965.innerBefore (centralPanel x) hi : ℤ) - hi) - ((P965.innerBefore (centralPanel x) lo : ℤ) - lo)
  have h5' : lo < hi := h5
  rw [e1, e2]
  omega

theorem slice_of {i : ℕ} {r : MosaicRequest} (hc : r.isChunk = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    Slice x P q m i r := by
  rcases P1343.isChunk_cases hc with h | ⟨t, u, rfl⟩
  · exact (ring_slice hv hc (by rintro t u rfl; cases h)).1
  · exact central_slice hv

theorem exposed_of {i : ℕ} {r : MosaicRequest} (hc : r.isChunk = true) (hne : ∀ t u, r ≠ .central t u)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) : ∃ e side, Exposed x P q m i r e side := by
  rcases P1343.isChunk_cases hc with h | ⟨t, u, rfl⟩
  · exact (ring_slice hv hc hne).2
  · exact absurd rfl (hne t u)

end CriticalFK.P1335
