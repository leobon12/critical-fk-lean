import CriticalFK.P1345Val
import CriticalFK.P1343Chunk
import CriticalFK.P865Central
import CriticalFK.P1681Count

/-! P1345: the slices of one ring tile its outer numbers. A cut of a ring is a sum over the slices which begin before it. -/
noncomputable section
open Set Filter
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 S08 S03 P872 P873 P865 P965

/-- Slices with number set R tile the numbers below N; `a` orders their beginnings. -/
structure Tiled (R : Finset ℕ) (lo hi : ℕ → ℕ) (N : ℕ) (a : ℕ → ℝ) : Prop where
  pos : ∀ i ∈ R, lo i < hi i
  top : ∀ i ∈ R, hi i ≤ N
  mono : ∀ i ∈ R, ∀ i' ∈ R, a i ≤ a i' → lo i ≤ lo i'
  apart : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' → hi i ≤ lo i' ∨ hi i' ≤ lo i
  full : ∀ o < N, ∃ i ∈ R, lo i ≤ o ∧ o < hi i

theorem sum_blocks {R : Finset ℕ} {lo hi : ℕ → ℕ} (hp : ∀ i ∈ R, lo i ≤ hi i) (ha : ∀ i ∈ R, ∀ i' ∈ R, i ≠ i' → hi i ≤ lo i' ∨ hi i' ≤ lo i) {T : ℕ}
    (hT : ∀ o, o < T ↔ ∃ i ∈ R, lo i ≤ o ∧ o < hi i) (F : ℕ → ℤ) : F T - F 0 = ∑ i ∈ R, (F (hi i) - F (lo i)) := by
  have h1 : Finset.range T = R.biUnion fun i => Finset.Ico (lo i) (hi i) := by
    ext o; simp only [Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico]; exact hT o
  rw [← Finset.sum_range_sub F T, h1, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun i hi => Finset.sum_Ico_sub F (hp i hi)
  · intro i hi i' hi' h
    refine Finset.disjoint_left.2 fun o ho ho' => ?_
    have a := Finset.mem_Ico.1 ho
    have b := Finset.mem_Ico.1 ho'
    rcases ha i hi i' hi' h with k | k <;> omega

theorem Tiled.all {R lo hi N a} (H : Tiled R lo hi N a) (F : ℕ → ℤ) : F N - F 0 = ∑ i ∈ R, (F (hi i) - F (lo i)) :=
  sum_blocks (fun i h => (H.pos i h).le) H.apart (fun o => ⟨H.full o, fun ⟨i, h1, _, h2⟩ => h2.trans_le (H.top i h1)⟩) F

theorem Tiled.below {R lo hi N a} (H : Tiled R lo hi N a) {i0 : ℕ} (h0 : i0 ∈ R) (F : ℕ → ℤ) :
    F (lo i0) - F 0 = ∑ i ∈ R.filter (fun i => a i < a i0), (F (hi i) - F (lo i)) := by
  have key : ∀ i ∈ R, a i < a i0 → hi i ≤ lo i0 := by
    intro i hi' h
    have h1 := H.mono i hi' i0 h0 h.le
    have h2 := H.pos i0 h0
    rcases H.apart i hi' i0 h0 (by rintro rfl; exact lt_irrefl _ h) with k | k
    · exact k
    · omega
  refine sum_blocks (fun i h => (H.pos i (Finset.mem_filter.1 h).1).le) (fun i h i' h' => H.apart i (Finset.mem_filter.1 h).1 i' (Finset.mem_filter.1 h').1)
    (fun o => ⟨fun ho => ?_, fun ⟨i, h1, _, h2⟩ => h2.trans_le (key i (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2)⟩) F
  obtain ⟨i, h1, h2, h3⟩ := H.full o (ho.trans ((H.pos i0 h0).trans_le (H.top i0 h0)))
  refine ⟨i, Finset.mem_filter.2 ⟨h1, ?_⟩, h2, h3⟩
  by_contra h
  have := H.mono i0 h0 i h1 (not_lt.1 h)
  omega

section sample
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

def loAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ := ((pieceAt x P m q i).map (·.outerStart)).getD 0
def hiAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℕ := ((pieceAt x P m q i).map (·.outerStop)).getD 0
def begAt (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℝ := ((q[i]?).map fun r => (P1514.cuts m r).1).getD 0

theorem loAt_eq {i r} (h : q[i]? = some r) : loAt x P m q i = (readMosaicPiece x P q m i r).outerStart := by simp [loAt, pieceAt, h]
theorem hiAt_eq {i r} (h : q[i]? = some r) : hiAt x P m q i = (readMosaicPiece x P q m i r).outerStop := by simp [hiAt, pieceAt, h]
theorem begAt_eq {i r} (h : q[i]? = some r) : begAt m q i = (P1514.cuts m r).1 := by simp [begAt, h]
theorem outerAt_cut (i : ℕ) (h : loAt x P m q i ≤ hiAt x P m q i) : outerAt x P m q i = (hiAt x P m q i : ℤ) - loAt x P m q i := by
  revert h
  unfold outerAt loAt hiAt
  cases pieceAt x P m q i with
  | none => intro _; rfl
  | some a => simp only [Option.map_some, Option.getD_some, MosaicPiece.outerCount]; omega

/-- The slices which open together with the slice number i0. -/
def mates (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) (i0 : ℕ) : Finset ℕ :=
  (rings q n).filter fun i => firstAt x P m q i = firstAt x P m q i0

/-- **The slices of a designated ring** tile it; the inner sizes are differences of `innerBefore`. -/
theorem ring_tiled (A : Adm x P q m) {i0 r0} (h0 : q[i0]? = some r0) (hr0 : isRing r0 = true) :
    ∃ c z e side runs, mosaicCaller x r0.address = some c ∧ mosaicState x r0.address (firstAt x P m q i0) = some z ∧
      (mosaicTrace x r0.address)[firstAt x P m q i0]? = some e ∧ e.step = .face side runs ∧
      Tiled (mates x P m q r0.address i0) (loAt x P m q) (hiAt x P m q) runs.length (begAt m q) ∧
      ((innerBefore (facePanel x.2.1 z e) runs.length : ℕ) : ℤ) = runs.sum ∧
      ∀ i ∈ mates x P m q r0.address i0, innerAt x P m q i =
        (innerBefore (facePanel x.2.1 z e) (hiAt x P m q i) : ℤ) - innerBefore (facePanel x.2.1 z e) (loAt x P m q i) := by
  have hm0 : i0 ∈ rings q r0.address := mem_rings.2 ⟨r0, h0, hr0, rfl⟩
  obtain ⟨c, l, z, e, side, runs, hc, hz, he, hs, h2, -⟩ := P1343.ring_data hr0 (A.valid i0 r0 h0)
  obtain ⟨z', hz', hpe, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, f, q1, q2, q3, -⟩ := P1343.event_face hpe hs
  have hf : ∃ f, FacePanelIdentification x.2.1 z side runs e.child e.after.disk f := ⟨f, q1, q2, q3⟩
  rw [← h2, ← firstAt_eq h0] at hz he
  -- every mate reads the same ring
  have read : ∀ i ∈ mates x P m q r0.address i0, ∃ r, q[i]? = some r ∧ isRing r = true ∧ r.address = r0.address ∧
      loAt x P m q i = ⌊(runs.length : ℝ) * (P1514.cuts m r).1⌋₊ ∧ hiAt x P m q i = ⌊(runs.length : ℝ) * (P1514.cuts m r).2⌋₊ ∧
      loAt x P m q i < hiAt x P m q i ∧ hiAt x P m q i ≤ runs.length ∧
      innerAt x P m q i = (((runs.drop (loAt x P m q i)).take (hiAt x P m q i - loAt x P m q i)).sum : ℕ) := by
    intro i hi
    obtain ⟨hi, hf⟩ := Finset.mem_filter.1 hi
    obtain ⟨r, hr, h1, ha⟩ := mem_rings.1 hi
    obtain ⟨c', l', z', e', side', runs', -, hz', he', hs', k2, -, -, k3, k4, k5, k6, -⟩ := P1343.ring_data h1 (A.valid i r hr)
    rw [← k2, ← firstAt_eq hr, hf, ha] at he'
    cases he.symm.trans he'
    cases hs.symm.trans hs'
    refine ⟨r, hr, h1, ha, ?_, ?_, by rw [loAt_eq hr, hiAt_eq hr]; exact k5, by rw [hiAt_eq hr]; exact k6, ?_⟩
    · rw [loAt_eq hr, k3]; cases r <;> simp only [isRing, Bool.false_eq_true] at h1 <;> rfl
    · rw [hiAt_eq hr, k4]; cases r <;> simp only [isRing, Bool.false_eq_true] at h1 <;> rfl
    · obtain ⟨_, e2, _, _, _, -, he2, -, hev, -⟩ := ring_read h1 (A.valid i r hr)
      rw [← firstAt_eq hr, hf, ha] at he2
      cases he.symm.trans he2
      rw [loAt_eq hr, hiAt_eq hr]
      simp only [innerAt, pieceAt, hr, Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq, hev,
        List.head?_cons, hs, MosaicPiece.outerCount]
      cases r <;> simp only [isRing, Bool.false_eq_true] at h1 <;> rfl
  refine ⟨c, z, e, side, runs, hc, hz, he, hs, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi; obtain ⟨r, -, -, -, -, -, h, -⟩ := read i hi; exact h
  · intro i hi; obtain ⟨r, -, -, -, -, -, -, h, -⟩ := read i hi; exact h
  · intro i hi i' hi' h
    obtain ⟨r, k1, -, -, k2, -⟩ := read i hi
    obtain ⟨r', k1', -, -, k2', -⟩ := read i' hi'
    rw [begAt_eq k1, begAt_eq k1'] at h
    rw [k2, k2']
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  · intro i hi i' hi' h
    obtain ⟨r, k1, k2, k3, -⟩ := read i hi
    obtain ⟨r', k1', k2', k3', -⟩ := read i' hi'
    have g1 := (Finset.mem_filter.1 hi).2
    have g2 := (Finset.mem_filter.1 hi').2
    have := (compete A.toFine k1 k2 k1' (k3'.trans k3.symm) (Ne.symm h)).2.2 k2' (by rw [← firstAt_eq k1, ← firstAt_eq k1', g1, g2])
    rw [loAt_eq k1, loAt_eq k1', hiAt_eq k1, hiAt_eq k1']
    exact this
  · intro o ho
    obtain ⟨i, r, k1, k2, k3, k4, k5, k6⟩ := ring_full A hm0 he hs ho
    exact ⟨i, Finset.mem_filter.2 ⟨mem_rings.2 ⟨r, k1, k2, k3⟩, k4⟩, by rw [loAt_eq k1]; exact k5, by rw [hiAt_eq k1]; exact k6⟩
  · rw [P1681.inner_face hs hf le_rfl, List.take_length]
  · intro i hi
    obtain ⟨r, -, -, -, -, -, h1, h2, h3⟩ := read i hi
    rw [h3, P1681.inner_face hs hf h2, P1681.inner_face hs hf (h1.le.trans h2)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1.le
    rw [hd, Nat.add_sub_cancel_left, List.take_add, List.sum_append]
    push_cast; ring

/-- **The slices of the central ring.** -/
theorem central_tiled (A : Adm x P q m) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Tiled (centrals q) (loAt x P m q) (hiAt x P m q) (palmBlue x) (begAt m q) ∧
      ∀ i ∈ centrals q, innerAt x P m q i =
        (innerBefore (centralPanel x) (hiAt x P m q i) : ℤ) - innerBefore (centralPanel x) (loAt x P m q i) := by
  have read : ∀ i ∈ centrals q, ∃ t u, q[i]? = some (.central t u) ∧
      loAt x P m q i = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ ∧ hiAt x P m q i = ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ∧
      loAt x P m q i < hiAt x P m q i ∧ hiAt x P m q i ≤ palmBlue x := by
    intro i hi
    obtain ⟨t, u, h⟩ := mem_centrals.1 hi
    have := (P1343.central_data (A.valid i _ h)).2
    rw [← loAt_eq h, ← hiAt_eq h] at this
    exact ⟨t, u, h, this⟩
  have span' : ∀ i ∈ centrals q, span x P m q i = Finset.Ico (loAt x P m q i) (hiAt x P m q i) := by
    intro i hi
    obtain ⟨t, u, h, -⟩ := read i hi
    rw [span_eq h, loAt_eq h, hiAt_eq h]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi; obtain ⟨_, _, _, _, _, h, _⟩ := read i hi; exact h
  · intro i hi; obtain ⟨_, _, _, _, _, _, h⟩ := read i hi; exact h
  · intro i hi i' hi' h
    obtain ⟨_, _, k1, k2, _⟩ := read i hi
    obtain ⟨_, _, k1', k2', _⟩ := read i' hi'
    rw [begAt_eq k1, begAt_eq k1'] at h
    rw [k2, k2']
    exact Nat.floor_le_floor (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  · intro i hi i' hi' h
    have h1 := central_disj A hi hi' h
    rw [span' i hi, span' i' hi'] at h1
    obtain ⟨_, _, _, _, _, k1, _⟩ := read i hi
    obtain ⟨_, _, _, _, _, k2, _⟩ := read i' hi'
    by_contra hn
    rw [not_or, not_le, not_le] at hn
    have a1 : max (loAt x P m q i) (loAt x P m q i') ∈ Finset.Ico (loAt x P m q i) (hiAt x P m q i) := Finset.mem_Ico.2 (by omega)
    have a2 : max (loAt x P m q i) (loAt x P m q i') ∈ Finset.Ico (loAt x P m q i') (hiAt x P m q i') := Finset.mem_Ico.2 (by omega)
    exact Finset.disjoint_left.1 h1 a1 a2
  · intro o ho
    obtain ⟨i, rfl⟩ := (central_panel hp).2.2.1 o ho
    obtain ⟨j, hj, h⟩ := central_full A hp i
    rw [span' j hj] at h
    exact ⟨j, hj, Finset.mem_Ico.1 h⟩
  · intro i hi
    obtain ⟨t, u, h, -, -, h1, h2⟩ := read i hi
    have e1 := P1681.inner_central hp h2
    have e2 := P1681.inner_central hp (h1.le.trans h2)
    have e3 : innerAt x P m q i = (((List.finRange (centralPanel x).length).filter fun k =>
        loAt x P m q i ≤ (centralPanel x).baseIndex k ∧ (centralPanel x).baseIndex k < hiAt x P m q i).length - (hiAt x P m q i - loAt x P m q i) : ℕ) := by
      simp only [innerAt, pieceAt, h, Option.map_some, Option.getD_some, MosaicPiece.innerCount, request_eq, loAt_eq h, hiAt_eq h, MosaicPiece.outerCount]
    have split : ∀ l : List (Fin (centralPanel x).length), (l.filter fun k => 0 ≤ (centralPanel x).baseIndex k ∧ (centralPanel x).baseIndex k < hiAt x P m q i).length =
        (l.filter fun k => 0 ≤ (centralPanel x).baseIndex k ∧ (centralPanel x).baseIndex k < loAt x P m q i).length +
        (l.filter fun k => loAt x P m q i ≤ (centralPanel x).baseIndex k ∧ (centralPanel x).baseIndex k < hiAt x P m q i).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons]
        by_cases k1 : (centralPanel x).baseIndex a < loAt x P m q i
        · have k2 : (centralPanel x).baseIndex a < hiAt x P m q i := k1.trans h1
          have k3 : ¬ loAt x P m q i ≤ (centralPanel x).baseIndex a := not_le.2 k1
          simp [k1, k2, k3] at ih ⊢; omega
        · have k3 : loAt x P m q i ≤ (centralPanel x).baseIndex a := not_lt.1 k1
          by_cases k2 : (centralPanel x).baseIndex a < hiAt x P m q i <;> simp [k1, k2, k3] at ih ⊢ <;> omega
    have e4 := split (List.finRange _)
    have e5 : innerBefore (centralPanel x) (loAt x P m q i) ≤ innerBefore (centralPanel x) (hiAt x P m q i) := by
      unfold innerBefore
      refine (List.monotone_filter_right _ fun k hk => ?_).length_le
      simp only [decide_eq_true_eq] at hk ⊢
      exact ⟨hk.1, hk.2.trans h1⟩
    rw [e3]
    omega
end sample

end CriticalFK.P1345
