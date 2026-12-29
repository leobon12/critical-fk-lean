import CriticalFK.P1682Gaps
import CriticalFK.P1404Core

/-! P1738: the pieces of one caller at one admissible sample, in terms of step numbers: jumps, sweeps, slices of rings, and what `Separate` and
`PiecesDisjoint` say of two of them. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1738
open I01 S08 P965 P1645 P1681 P1682

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address}

/-- Number of the last step before the cut `t`; for the two sides of a jump the number of the jump. -/
def base (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) : MosaicTime → ℕ
  | .beforeJump i | .afterJump i => requestStep x P (mosaicRequests h) m n (.beforeJump i)
  | t => requestStep x P (mosaicRequests h) m n t

/-- The step number of a jump request, and of its piece. -/
theorem jump_step {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hV : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m) :
    (readMosaicPiece x P (mosaicRequests h) m i r).first = requestStep x P (mosaicRequests h) m n (.beforeJump i) ∧
    (readMosaicPiece x P (mosaicRequests h) m i r).last = requestStep x P (mosaicRequests h) m n (.beforeJump i) + 1 ∧
    requestStep x P (mosaicRequests h) m n (.afterJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i) + 1 := by
  have key : ∀ {b ε f}, P1311.asks r = some (b, ε, f) → ∃ k e, mosaicJump x b P ε f (m.2[i]?.getD 0) = some (k, e) ∧
      (mosaicJumpIndices x b P ε f)[m.2[i]?.getD 0]? = some k := fun ha => by
    obtain ⟨⟨k, e⟩, h1⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece ha hV)
    obtain ⟨k', h2, h3⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨e', h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    cases h5
    exact ⟨k, e, h1, h2⟩
  cases r with
  | bridge b ε | face b ε | chunk b ε t u =>
    cases ha
    obtain ⟨k, e, h1, h2⟩ := key rfl
    simp [readMosaicPiece, MosaicRequest.address, h1, requestStep, designatedStep, hr, h2]
  | _ => cases hj

/-- Two pieces of one caller. -/
theorem apart_own (A : P865.Fine x P (mosaicRequests h) m) {i i' : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r)
    (hr' : (mosaicRequests h)[i']? = some r') (hne : i ≠ i') (ha : r.address = r'.address) (hk : r.isJump = true ∨ r.isSweep = true)
    (hk' : r'.isJump = true ∨ r'.isSweep = true) :
    (readMosaicPiece x P (mosaicRequests h) m i r).last ≤ (readMosaicPiece x P (mosaicRequests h) m i' r').first ∨
    (readMosaicPiece x P (mosaicRequests h) m i' r').last ≤ (readMosaicPiece x P (mosaicRequests h) m i r).first ∨
    (r.isJump = true ∧ r'.isJump = true ∧
      (readMosaicPiece x P (mosaicRequests h) m i r).first = (readMosaicPiece x P (mosaicRequests h) m i' r').first ∧
      ((readMosaicPiece x P (mosaicRequests h) m i r).outerStop ≤ (readMosaicPiece x P (mosaicRequests h) m i' r').outerStart ∨
        (readMosaicPiece x P (mosaicRequests h) m i' r').outerStop ≤ (readMosaicPiece x P (mosaicRequests h) m i r).outerStart)) := by
  have hs := A.separate i r i' r' hr hr' hne
  unfold MosaicPiece.Separate at hs
  rw [P865.request_eq, P865.request_eq] at hs
  cases r <;> simp only [MosaicRequest.isJump, MosaicRequest.isSweep, Bool.false_eq_true, or_false, or_true, or_self] at hk <;>
    cases r' <;> simp only [MosaicRequest.isJump, MosaicRequest.isSweep, Bool.false_eq_true, or_false, or_true, or_self] at hk' <;>
    exact hs ha

/-- The two cuts of a sweep. -/
theorem sweep_cuts (A : P865.Fine x P (mosaicRequests h) m) {i : ℕ} {t u : MosaicTime} (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) :
    requestStep x P (mosaicRequests h) m n t < requestStep x P (mosaicRequests h) m n u ∧
    base x P h m n u = requestStep x P (mosaicRequests h) m n u ∧
    (t.isJumpCut = false ∧ base x P h m n t = requestStep x P (mosaicRequests h) m n t ∨
      t.isJumpCut = true ∧ base x P h m n t + 1 = requestStep x P (mosaicRequests h) m n t) := by
  have hv := A.valid i _ hr
  obtain ⟨-, -, -, v1, v2, v3, -⟩ := hv
  have v3 : requestStep x P (mosaicRequests h) m n t < requestStep x P (mosaicRequests h) m n u := v3
  have far : ∀ i', (designatedStep x P (mosaicRequests h) m n i').isSome →
      requestStep x P (mosaicRequests h) m n (.afterJump i') = requestStep x P (mosaicRequests h) m n (.beforeJump i') + 1 ∧
      (requestStep x P (mosaicRequests h) m n (.beforeJump i') + 1 ≤ requestStep x P (mosaicRequests h) m n t ∨
        requestStep x P (mosaicRequests h) m n u ≤ requestStep x P (mosaicRequests h) m n (.beforeJump i')) := fun i' hi' => by
    obtain ⟨r', hr', ha', hj'⟩ := designated_request hi'
    obtain ⟨h1, h2, h3⟩ := jump_step hr' ha' hj' (A.valid _ _ hr')
    refine ⟨h3, ?_⟩
    have hne : i' ≠ i := by rintro rfl; rw [hr] at hr'; cases hr'; cases hj'
    rcases apart_own A hr' hr hne ha' (.inl hj') (.inr rfl) with h4 | h4 | ⟨-, h4, -⟩
    · rw [h2] at h4; exact .inl h4
    · rw [h1] at h4; exact .inr h4
    · cases h4
  refine ⟨v3, ?_, ?_⟩
  · cases u with
    | afterJump i' => obtain ⟨h1, h2⟩ := far i' (v2.2.2 i' (.inr rfl)); omega
    | _ => rfl
  · cases t with
    | beforeJump i' => obtain ⟨h1, h2⟩ := far i' (v1.2.2 i' (.inl rfl)); omega
    | afterJump i' => obtain ⟨h1, h2⟩ := far i' (v1.2.2 i' (.inr rfl)); exact .inr ⟨rfl, h1.symm⟩
    | _ => exact .inl ⟨rfl, rfl⟩

/-- **Two bridge requests do not have the same jump.** -/
theorem two_bridges (A : P865.Adm x P (mosaicRequests h) m) {i i' : ℕ} {ε ε' : ℚ} (hr : (mosaicRequests h)[i]? = some (.bridge n ε))
    (hr' : (mosaicRequests h)[i']? = some (.bridge n ε')) (hne : i ≠ i')
    (he : requestStep x P (mosaicRequests h) m n (.beforeJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i')) : False := by
  have hv := A.valid i _ hr
  have hv' := A.valid i' _ hr'
  have f1 := (jump_step (n := n) hr rfl rfl hv).1
  have f2 := (jump_step (n := n) hr' rfl rfl hv').1
  obtain ⟨e, s, j, hev, -, -, h1⟩ := P865.bridge_kind hv
  obtain ⟨e', s', j', hev', -, -, h1'⟩ := P865.bridge_kind hv'
  rw [f1] at h1
  rw [f2, ← he] at h1'
  cases h1.symm.trans h1'
  obtain ⟨c, hc⟩ := P1118.caller_of_trace h1
  obtain ⟨z, hz, hpe, -, hsp, -⟩ := P872.step_data hc h1
  obtain ⟨d, hd, hd'⟩ := P873.boundary_dart (P874.active_boundary hpe.1)
  have own : ∀ {i ε}, (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).Valid P (mosaicRequests h) m →
      (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).events = [e] →
      mosaicState x n (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).first = some z →
      d ∈ (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).ownedDarts := fun {i ε} hv hev hz => by
    have hb : (readMosaicPiece x P (mosaicRequests h) m i (.bridge n ε)).before = some z := by
      have hv1 := hv.2.1
      revert hz hv1
      simp only [readMosaicPiece]
      split <;> intro hz hv1
      · simp at hv1
      · exact hz
    unfold MosaicPiece.ownedDarts
    rw [P865.request_eq]
    refine ⟨⟨z, hb, hd⟩, fun e' he' => ?_⟩
    rw [hev, List.mem_singleton] at he'
    subst he'
    exact ⟨fun h => hsp.slot d (Or.inl h) hd', fun h => hsp.slot d (Or.inr h) hd'⟩
  exact Set.disjoint_left.1 (A.apart i _ i' _ hr hr' hne).1 (own hv hev (by rw [f1]; exact hz)) (own hv' hev' (by rw [f2, ← he]; exact hz))

/-! ## Slices -/

/-- A slice of a ring of a caller or of the central ring. -/
def SliceOf (r : MosaicRequest) (t u : MosaicTime) : Prop := (∃ n ε, r = .chunk n ε t u) ∨ r = .central t u

/-- Number of outer bases before a cut. -/
def cut (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) (t : MosaicTime) : ℕ := ⌊(ringLen x P h m i : ℝ) * mosaicTime m t⌋₊

theorem slice_cut (A : P865.Fine x P (mosaicRequests h) m) {i : ℕ} {r t u} (hr : (mosaicRequests h)[i]? = some r) (hs : SliceOf r t u) :
    (readMosaicPiece x P (mosaicRequests h) m i r).outerStart = cut x P h m i t ∧
    (readMosaicPiece x P (mosaicRequests h) m i r).outerStop = cut x P h m i u ∧
    cut x P h m i t < cut x P h m i u ∧ t.isJumpCut = false ∧ u.isJumpCut = false := by
  have hv := A.valid i r hr
  rcases hs with ⟨n, ε, rfl⟩ | rfl
  · obtain ⟨f1, -, -⟩ := jump_step hr rfl rfl hv
    obtain ⟨c, e, z, side, runs, -, he, hz, hev, -, hs, hlt, -, -⟩ := P865.ring_read rfl hv
    rw [f1] at he hz
    have hl : ringLen x P h m i = runs.length := ringLen_chunk hr ⟨hz, he⟩ hs
    obtain ⟨⟨k, e'⟩, h1⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (r := .chunk n ε t u) rfl hv)
    have h2 : e' = e := by
      simp only [readMosaicPiece, MosaicRequest.address, h1, List.cons.injEq, and_true] at hev
      exact hev
    subst h2
    have e1 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk n ε t u)).outerStart = cut x P h m i t := by
      simp only [readMosaicPiece, MosaicRequest.address, h1, hs, cut, hl]
    have e2 : (readMosaicPiece x P (mosaicRequests h) m i (.chunk n ε t u)).outerStop = cut x P h m i u := by
      simp only [readMosaicPiece, MosaicRequest.address, h1, hs, cut, hl]
    refine ⟨e1, e2, by rw [← e1, ← e2]; exact hlt, ?_⟩
    have h5 := hv.2.2.2
    rw [P865.request_eq] at h5
    exact ⟨h5.2.2.2.1, h5.2.2.2.2.1⟩
  · obtain ⟨-, -, -, -, -, h3, h4, -, -, h5, -⟩ := hv
    have e1 : (readMosaicPiece x P (mosaicRequests h) m i (.central t u)).outerStart = cut x P h m i t := by
      simp only [readMosaicPiece, cut, ringLen_central hr]
    have e2 : (readMosaicPiece x P (mosaicRequests h) m i (.central t u)).outerStop = cut x P h m i u := by
      simp only [readMosaicPiece, cut, ringLen_central hr]
    exact ⟨e1, e2, by rw [← e1, ← e2]; exact h5, h3, h4⟩

theorem cut_stop (i : ℕ) : cut x P h m i .stop = ringLen x P h m i := by simp [cut, mosaicTime]
theorem cut_start (i : ℕ) : cut x P h m i .start = 0 := by simp [cut, mosaicTime]

theorem cut_top (A : P865.Fine x P (mosaicRequests h) m) {i : ℕ} {r t u} (hr : (mosaicRequests h)[i]? = some r) (hs : SliceOf r t u) :
    cut x P h m i u ≤ ringLen x P h m i := by
  refine Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) ?_)
  have h5 := (A.valid i r hr).2.2.2
  rw [P865.request_eq] at h5
  rcases hs with ⟨n, ε, rfl⟩ | rfl
  exacts [h5.2.2.2.2.2.2.1, h5.2.2.2.2.2.1]

/-- The ends of a slice: it does not begin at the end, and it stops at the end of the ring or at a mark. -/
theorem slice_ends (A : P865.Fine x P (mosaicRequests h) m) {i : ℕ} {r t u} (hr : (mosaicRequests h)[i]? = some r) (hs : SliceOf r t u) :
    t ≠ .stop ∧ (u = .stop ∨ ∃ lo hi k, u = .mark lo hi k) := by
  obtain ⟨-, -, h1, -, h2⟩ := slice_cut A hr hs
  have h3 := cut_top A hr hs
  refine ⟨?_, ?_⟩
  · rintro rfl; rw [cut_stop] at h1; omega
  · cases u with
    | mark lo hi k => exact .inr ⟨lo, hi, k, rfl⟩
    | stop => exact .inl rfl
    | start => rw [cut_start] at h1; omega
    | _ => cases h2

/-- **Slices of one ring are disjoint.** -/
theorem slice_apart (A : P865.Fine x P (mosaicRequests h) m) {i i' : ℕ} {r r' t u t' u'} (hr : (mosaicRequests h)[i]? = some r)
    (hr' : (mosaicRequests h)[i']? = some r') (hs : SliceOf r t u) (hs' : SliceOf r' t' u') (hne : i ≠ i')
    (hax : markAxis (m.2[i]?.getD 0) r = markAxis (m.2[i']?.getD 0) r') :
    cut x P h m i u ≤ cut x P h m i' t' ∨ cut x P h m i' u' ≤ cut x P h m i t := by
  obtain ⟨e1, e2, -⟩ := slice_cut A hr hs
  obtain ⟨e1', e2', -⟩ := slice_cut A hr' hs'
  rw [← e1, ← e2, ← e1', ← e2']
  rcases hs with ⟨n, ε, rfl⟩ | rfl <;> rcases hs' with ⟨n', ε', rfl⟩ | rfl
  · simp only [markAxis, Prod.mk.injEq, true_and] at hax
    obtain ⟨rfl, rfl, hk⟩ := hax
    obtain ⟨f1, f2, -⟩ := jump_step hr rfl rfl (A.valid _ _ hr)
    obtain ⟨g1, g2, -⟩ := jump_step hr' rfl rfl (A.valid _ _ hr')
    have e : requestStep x P (mosaicRequests h) m n (.beforeJump i) = requestStep x P (mosaicRequests h) m n (.beforeJump i') := by
      simp only [requestStep, designatedStep, hr, hr', hk]
    rcases apart_own A hr hr' hne rfl (.inl rfl) (.inl rfl) with h1 | h1 | h1
    · simp only [MosaicRequest.address] at f2 g1; omega
    · simp only [MosaicRequest.address] at f1 g2; omega
    · exact h1.2.2.2
  · simp [markAxis] at hax
  · simp [markAxis] at hax
  · have hs := A.separate i _ i' _ hr hr' hne
    unfold MosaicPiece.Separate at hs
    rwa [P865.request_eq, P865.request_eq] at hs

/-- A slice of a ring and a face or a second slice at the same jump: the face request has the whole ring, so there is none. -/
theorem ring_info (A : P865.Fine x P (mosaicRequests h) m) {i r} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hk : P865.isRing r = true) :
    ∃ e s runs, (mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump i)]? = some e ∧ e.step = .face s runs ∧
      (readMosaicPiece x P (mosaicRequests h) m i r).outerStart < (readMosaicPiece x P (mosaicRequests h) m i r).outerStop ∧
      (readMosaicPiece x P (mosaicRequests h) m i r).outerStop ≤ runs.length ∧
      ((∃ ε, r = .face n ε) → (readMosaicPiece x P (mosaicRequests h) m i r).outerStart = 0 ∧
        (readMosaicPiece x P (mosaicRequests h) m i r).outerStop = runs.length) := by
  have hv := A.valid i r hr
  have hj : r.isJump = true := by cases r <;> first | rfl | cases hk
  obtain ⟨f1, -, -⟩ := jump_step hr ha hj hv
  obtain ⟨c, e, z, side, runs, -, he, hz, hev, -, hs, hlt, hle, -⟩ := P865.ring_read hk hv
  rw [f1, ha] at he
  refine ⟨e, side, runs, he, hs, hlt, hle, ?_⟩
  rintro ⟨ε, rfl⟩
  obtain ⟨⟨k, e'⟩, h1⟩ := Option.isSome_iff_exists.1 (P1311.jump_piece (r := .face n ε) rfl hv)
  simp only [readMosaicPiece, MosaicRequest.address, h1, List.cons.injEq, and_true] at hev
  subst hev
  simp only [readMosaicPiece, MosaicRequest.address, h1, hs, and_self]

theorem bridge_info (A : P865.Fine x P (mosaicRequests h) m) {i ε} (hr : (mosaicRequests h)[i]? = some (.bridge n ε)) :
    ∃ e s j, (mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump i)]? = some e ∧ e.step = .bridge s j := by
  have hv := A.valid i _ hr
  obtain ⟨f1, -, -⟩ := jump_step hr rfl rfl hv
  obtain ⟨e, s, j, -, h1, -, h2⟩ := P865.bridge_kind hv
  rw [f1] at h2
  exact ⟨e, s, j, h2, h1⟩

end CriticalFK.P1738
