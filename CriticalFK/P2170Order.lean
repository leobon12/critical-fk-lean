import CriticalFK.P2151Plan
import CriticalFK.P1800Order

/-! P2170, part 1: one finite map. If the pieces of a list in normal form are valid, then the syntax alone (`P865.Chained`, `P1629.Slices`: the end of a piece is literally the begin of the next) gives the clauses
`nogap`, `ring`, `central` of `P2151.Placed`. No limit occurs. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2170
open I01 P873 P865
open P1629 (Slices NormalQ)
open P2151 (blank)
open P1598 (rq pc pc_request pc_mem mem_pc)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h : ℕ}

/-- All pieces are valid. -/
def AllValid (x : PalmSample) (P : ℝ) (m : MosaicMarks) (h : ℕ) : Prop := ∀ i r, (mosaicRequests h)[i]? = some r → (pc (blank h) x P m i r).Valid P (mosaicRequests h) m

/-- A slice of a ring: its two cuts and the ring which it reads. -/
theorem slice_read (V : AllValid x P m h) {i : ℕ} {n : S12.Address} {κ : ℚ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.chunk n κ t u)) :
    ∃ e side runs, (mosaicTrace x n)[(pc (blank h) x P m i (.chunk n κ t u)).first]? = some e ∧ e.step = .face side runs ∧
      (pc (blank h) x P m i (.chunk n κ t u)).outerStart = ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ ∧ (pc (blank h) x P m i (.chunk n κ t u)).outerStop = ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ∧
      ⌊(runs.length : ℝ) * mosaicTime m t⌋₊ < ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ∧ ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ ≤ runs.length := by
  obtain ⟨_, e, _, s, runs, -, h2, -, -, -, h5, h6, h7, -⟩ := ring_read (r := .chunk n κ t u) rfl (V i _ hi)
  obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk n κ t u) rfl (V i _ hi) h2 h5
  exact ⟨e, s, runs, h2, h5, o1, o2, o1 ▸ o2 ▸ h6, o2 ▸ h7⟩

/-- The slices of one chain cut one ring (text of `P1800.slices_rank`; only valid pieces are used). -/
theorem slices_rank (V : AllValid x P m h) (hs : marksHaveShape (mosaicRequests h) m) {n κ t C} (hC : Slices (mosaicRequests h) (.chunk n κ) t C) :
    ∃ ρ, (∀ i ∈ C, m.2[i]?.getD 0 = ρ) ∧ (C ≠ [] → ∃ i ∈ C, ∃ t', (mosaicRequests h)[i]? = some (.chunk n κ t' t)) := by
  induction hC with
  | nil => exact ⟨0, by simp, fun h => absurd rfl h⟩
  | @slice t u C k _ hk ih =>
    obtain ⟨ρ, h1, h2⟩ := ih
    by_cases h0 : C = []
    · subst h0; exact ⟨m.2[k]?.getD 0, by simp, fun _ => ⟨k, List.mem_cons_self, _, hk⟩⟩
    obtain ⟨i, hi, t', hi'⟩ := h2 h0
    refine ⟨ρ, fun j hj => ?_, fun _ => ⟨k, List.mem_cons_self, _, hk⟩⟩
    rcases List.mem_cons.1 hj with rfl | hj
    swap
    · exact h1 j hj
    obtain ⟨_, _, r1, -, -, -, -, l1, b1⟩ := slice_read V hk
    obtain ⟨_, _, r2, -, -, -, -, l2, -⟩ := slice_read V hi'
    have hv := V j _ hk
    unfold MosaicPiece.Valid at hv
    rw [pc_request] at hv
    obtain ⟨-, -, -, -, -, -, j1, -⟩ := hv
    cases t with
    | mark lo hb a =>
      obtain ⟨-, -, h3⟩ := hs.2.2 i j _ _ hi' hk lo hb lo hb a (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times])
      rw [← h1 i hi]
      simpa [markAxis, eq_comm] using h3
    | start => simp [mosaicTime] at l2
    | stop =>
      simp only [mosaicTime, mul_one, Nat.floor_natCast] at l1
      exact absurd (l1.trans_le b1) (lt_irrefl _)
    | beforeJump a => cases j1
    | afterJump a => cases j1

/-- All slices of a chain belong to one step. -/
theorem slices_same (V : AllValid x P m h) (hs : marksHaveShape (mosaicRequests h) m) {n κ t C} (hC : Slices (mosaicRequests h) (.chunk n κ) t C) {i j : ℕ} {r s : MosaicRequest}
    (hi : i ∈ C) (hj : j ∈ C) (hr : (mosaicRequests h)[i]? = some r) (hs' : (mosaicRequests h)[j]? = some s) : (pc (blank h) x P m i r).first = (pc (blank h) x P m j s).first := by
  obtain ⟨ρ, h1, -⟩ := slices_rank V hs hC
  obtain ⟨_, _, h2⟩ := P1800.slices_get hC i hi
  obtain ⟨_, _, h3⟩ := P1800.slices_get hC j hj
  have := (P1800.chunk_same (x := x) (P := P) h2 h3 ((h1 i hi).trans (h1 j hj).symm)).1
  rw [firstAt_eq h2, firstAt_eq h3] at this
  cases h2.symm.trans hr
  cases h3.symm.trans hs'
  exact this

/-- **The slices of a ring cover it.** -/
theorem ring_of (V : AllValid x P m h) (hN : NormalQ (mosaicRequests h)) (hs : marksHaveShape (mosaicRequests h) m) : ∀ i r, (rq (blank h))[i]? = some r → isRing r = true →
    ∀ e, (mosaicTrace x r.address)[(pc (blank h) x P m i r).first]? = some e → ∀ s runs, e.step = .face s runs → ∀ o < runs.length, ∃ j r', (rq (blank h))[j]? = some r' ∧ isRing r' = true ∧
      r'.address = r.address ∧ (pc (blank h) x P m j r').first = (pc (blank h) x P m i r).first ∧ (pc (blank h) x P m j r').outerStart ≤ o ∧ o < (pc (blank h) x P m j r').outerStop := by
  intro i r hi hr e he s runs hst o ho
  have hi : (mosaicRequests h)[i]? = some r := hi
  cases r with
  | face n κ => exact absurd rfl ((hN.plain _ (List.mem_of_getElem? hi) n).2 κ)
  | chunk n κ t u =>
    obtain ⟨_, _, -, -, -, h3⟩ := hN.chains n ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
    obtain ⟨C, hiC, hC, -⟩ := h3 i κ t u hi
    obtain ⟨j, hj, v, w, hj', o1, o2⟩ := P1800.slices_cover (F := fun t => ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) hC (by simp [mosaicTime]) (o := o) (by simpa [mosaicTime] using ho)
    have hf := slices_same V hs hC hj hiC hj' hi
    obtain ⟨e', s', runs', g1, g2, g3, g4, -⟩ := slice_read V hj'
    rw [hf] at g1
    cases he.symm.trans g1
    cases hst.symm.trans g2
    exact ⟨j, _, hj', rfl, rfl, hf, by rw [g3]; exact o1, by rw [g4]; exact o2⟩
  | _ => cases hr

/-- **The slices of the central ring cover it.** -/
theorem central_of (hN : NormalQ (mosaicRequests h)) : ∀ o < palmBlue x, ∃ j t u, (rq (blank h))[j]? = some (.central t u) ∧ (pc (blank h) x P m j (.central t u)).outerStart ≤ o ∧
    o < (pc (blank h) x P m j (.central t u)).outerStop := by
  intro o ho
  obtain ⟨C, hC, -⟩ := hN.central
  obtain ⟨j, -, v, w, hj, o1, o2⟩ := P1800.slices_cover (F := fun t => ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊) hC (by simp [mosaicTime]) (o := o) (by simpa [mosaicTime] using ho)
  exact ⟨j, v, w, hj, o1, o2⟩

/-- A cut of a clock which is not at 0 is the end of a passage or of a jump of the same caller. -/
theorem chain_back (V : AllValid x P m h) {n t S J} (hC : Chained (mosaicRequests h) n t S J) (h0 : 0 < requestStep x P (mosaicRequests h) m n t) :
    ∃ j s, (mosaicRequests h)[j]? = some s ∧ s.address = n ∧ (s.isSweep = true ∨ s.isJump = true) ∧ (pc (blank h) x P m j s).last = requestStep x P (mosaicRequests h) m n t := by
  cases hC with
  | nil => simp [requestStep] at h0
  | sweep _ hi => exact ⟨_, _, hi, rfl, .inl rfl, rfl⟩
  | @jump S J i r _ hi hr ha =>
    subst ha
    obtain ⟨h1, h2⟩ := P1514.jump_first (x := x) (P := P) (m := m) hr hi (V i r hi)
    refine ⟨i, r, hi, rfl, .inr hr, ?_⟩
    simp only [requestStep, h1, Option.map_some, Option.getD_some]
    exact h2

/-- Every cut of a chain is reached by a chain. -/
theorem chain_front (V : AllValid x P m h) {n t S J} (hC : Chained (mosaicRequests h) n t S J) : ∀ i, i ∈ S ∨ i ∈ J → ∀ r, (mosaicRequests h)[i]? = some r →
    ∃ t' S' J', Chained (mosaicRequests h) n t' S' J' ∧ (pc (blank h) x P m i r).first = requestStep x P (mosaicRequests h) m n t' := by
  induction hC with
  | nil => simp
  | @sweep t u S J k hC hk ih =>
    intro i hi r hr
    by_cases e : i = k
    · subst e
      cases hk.symm.trans hr
      exact ⟨_, _, _, hC, rfl⟩
    · exact ih i (hi.imp_left fun h => (List.mem_cons.1 h).resolve_left e) r hr
  | @jump S J k r' hC hk hj ha ih =>
    intro i hi r hr
    by_cases e : i = k
    · subst e
      cases hk.symm.trans hr
      subst ha
      refine ⟨_, _, _, hC, ?_⟩
      have h1 := (P1514.jump_first (x := x) (P := P) (m := m) hj hk (V i _ hk)).1
      simp only [requestStep, h1, Option.getD_some]
      rfl
    · exact ih i (hi.imp_right fun h => (List.mem_cons.1 h).resolve_left e) r hr

/-- **No gap.** `hT`: one terminal for each caller. -/
theorem nogap_of (V : AllValid x P m h) (hN : NormalQ (mosaicRequests h)) (hs : marksHaveShape (mosaicRequests h) m)
    (hT : ∀ (i j : ℕ) (a : S12.Address) (t u : MosaicTime), (mosaicRequests h)[i]? = some (MosaicRequest.terminal a t) → (mosaicRequests h)[j]? = some (MosaicRequest.terminal a u) → i = j) : P1300.NoGap (finiteMosaicPieces x P (blank h).key.requests m) := by
  intro p hp h0
  obtain ⟨i, r, hi, rfl, -⟩ := mem_pc hp
  have hi : (mosaicRequests h)[i]? = some r := hi
  have key : ∃ t S J, Chained (mosaicRequests h) r.address t S J ∧ (pc (blank h) x P m i r).first = requestStep x P (mosaicRequests h) m r.address t := by
    by_cases hc : IsCentral r
    · obtain ⟨t, u, rfl⟩ := hc
      exact absurd h0 (lt_irrefl _)
    obtain ⟨S, J, ⟨i0, t0, hi0, hch⟩, h1, h2, h3⟩ := hN.chains r.address ⟨r, List.mem_of_getElem? hi, hc, .refl⟩
    cases r with
    | fresh a => exact absurd rfl (hN.plain _ (List.mem_of_getElem? hi) a).1
    | face a κ => exact absurd rfl ((hN.plain _ (List.mem_of_getElem? hi) a).2 κ)
    | central t u => exact absurd ⟨t, u, rfl⟩ hc
    | sweep a t u => exact chain_front V hch i (.inl (h1 i t u hi)) _ hi
    | bridge a κ => exact chain_front V hch i (.inr (h2 i κ hi)) _ hi
    | chunk a κ t u =>
      obtain ⟨C, hiC, hC, k, hk, hkJ⟩ := h3 i κ t u hi
      obtain ⟨_, _, hk'⟩ := P1800.slices_get hC k hk
      rw [slices_same V hs hC hiC hk hi hk']
      exact chain_front V hch k (.inr hkJ) _ hk'
    | terminal a t =>
      obtain rfl := hT i i0 a _ _ hi hi0
      cases hi.symm.trans hi0
      exact ⟨_, S, J, hch, rfl⟩
  obtain ⟨t, S, J, hC, e⟩ := key
  rw [e] at h0
  obtain ⟨j, s, hj, ha, hk, hl⟩ := chain_back V hC h0
  exact ⟨_, pc_mem (c := blank h) hj, by rw [pc_request, pc_request]; exact ha, by rw [pc_request]; exact hk, hl.trans e.symm⟩

end CriticalFK.P2170
