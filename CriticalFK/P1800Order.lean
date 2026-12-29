import CriticalFK.P1629Normal
import CriticalFK.P1514Letter
import CriticalFK.P1514Lists

/-! P1800: the order of the pieces of one caller and of the slices of one ring is read from the text of the schedule, so it is the
same in all realizations; no step is left out. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1800
open I01 P873 P865 P1629
open P866 (moves firstStep sliceStart jumpEvent piece lastStep)

/-! ### Slices -/
section slices
variable {q : MosaicRequests} {mk : MosaicTime → MosaicTime → MosaicRequest}

/-- The numbers `o i`, `o' i` of the slices follow the chain. -/
theorem slices_order {F F' : MosaicTime → ℕ} {o o' : ℕ → ℕ} {t C} (h : Slices q mk t C)
    (h1 : ∀ i ∈ C, ∀ t u, q[i]? = some (mk t u) → o i = F t ∧ F t < F u)
    (h2 : ∀ i ∈ C, ∀ t u, q[i]? = some (mk t u) → o' i = F' t ∧ F' t < F' u) :
    (∀ i ∈ C, o i < F t ∧ o' i < F' t) ∧ ∀ i ∈ C, ∀ j ∈ C, (o i ≤ o j ↔ o' i ≤ o' j) := by
  induction h with
  | nil => simp
  | @slice t u C k _ hk ih =>
    obtain ⟨a, b⟩ := ih (fun i hi => h1 i (List.mem_cons_of_mem _ hi)) fun i hi => h2 i (List.mem_cons_of_mem _ hi)
    obtain ⟨e, l⟩ := h1 k List.mem_cons_self _ _ hk
    obtain ⟨e', l'⟩ := h2 k List.mem_cons_self _ _ hk
    refine ⟨fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := a i hi; omega
    · rcases List.mem_cons.1 hi with e1 | h3 <;> rcases List.mem_cons.1 hj with e2 | h4
      · rw [e1, e2]; simp
      · have := a j h4; rw [e1]; omega
      · have := a i h3; rw [e2]; omega
      · exact b i h3 j h4

/-- The slices of a chain cover everything up to its end. -/
theorem slices_cover {F : MosaicTime → ℕ} {t C} (h : Slices q mk t C) (h0 : F .start = 0) {o : ℕ} (ho : o < F t) :
    ∃ i ∈ C, ∃ t u, q[i]? = some (mk t u) ∧ F t ≤ o ∧ o < F u := by
  induction h with
  | nil => omega
  | @slice t u C k _ hk ih =>
    rcases Nat.lt_or_ge o (F t) with h | h
    · obtain ⟨i, hi, h⟩ := ih h; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
    · exact ⟨k, List.mem_cons_self, _, _, hk, h, ho⟩

theorem slices_get {t C} (h : Slices q mk t C) : ∀ i ∈ C, ∃ t u, q[i]? = some (mk t u) := by
  induction h with
  | nil => simp
  | slice _ hk ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨_, _, hk⟩
    · exact ih i hi

/-- The first slice of a chain. -/
theorem slices_first {t C} (h : Slices q mk t C) (ht : C ≠ []) : ∃ i ∈ C, ∃ u, q[i]? = some (mk .start u) := by
  induction h with
  | nil => exact absurd rfl ht
  | @slice t u C k hC hk ih =>
    by_cases h : C = []
    · subst h; cases hC; exact ⟨k, List.mem_cons_self, _, hk⟩
    · obtain ⟨i, hi, h⟩ := ih h; exact ⟨i, List.mem_cons_of_mem _ hi, h⟩
end slices

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {h : ℕ}

/-- The slices of one chain cut ONE ring: a common mark has one axis. -/
theorem slices_rank (H : finiteMosaicAdmissible x P h m) {n κ t C} (hC : Slices (mosaicRequests h) (.chunk n κ) t C) :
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
    have A := adm_of H
    obtain ⟨k1, e1, -, s1, r1, -, l1⟩ := chunk_valid (A.valid i _ hi')
    obtain ⟨c1, e2, z2, s2, r2, -, v2, -, v4, -, v5, -, -⟩ := ring_read (r := .chunk n κ t u) rfl (A.valid j _ hk)
    obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk n κ t u) rfl (A.valid j _ hk) v2 v5
    obtain ⟨c3, e3, z3, s3, r3, -, w2, -, w4, -, w5, w6, -⟩ := ring_read (r := .chunk n κ t' t) rfl (A.valid i _ hi')
    obtain ⟨p1, p2⟩ := P1514.ring_outer (r := .chunk n κ t' t) rfl (A.valid i _ hi') w2 w5
    obtain ⟨m1, e4, -, s4, r4, -, l4⟩ := chunk_valid (A.valid j _ hk)
    have hv := A.valid j _ hk
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    obtain ⟨-, -, -, -, -, -, j1, -, -, tu, -⟩ := hv
    have hv' := (A.valid j _ hk).2.2.2
    rw [request_eq] at hv'
    obtain ⟨-, -, -, -, -, -, -, m2, -, e5, m3, s5, r5, m4, l5⟩ := hv'
    rw [v4, List.mem_singleton] at m3
    subst m3
    rw [v5] at m4; cases m4
    cases t with
    | mark lo hb a =>
      obtain ⟨-, -, h3⟩ := H.1.2.2 i j _ _ hi' hk lo hb lo hb a (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times])
      rw [← h1 i hi]
      simpa [markAxis, eq_comm] using h3
    | start =>
      exfalso
      simp only [P1514.cuts, mosaicTime, mul_zero, Nat.floor_zero] at p2
      omega
    | stop =>
      exfalso
      simp only [P1514.cuts, mosaicTime, mul_one, Nat.floor_natCast] at o1
      omega
    | beforeJump a => cases j1
    | afterJump a => cases j1

theorem chunk_same {q : MosaicRequests} {i j n κ t u t' u'} (hi : q[i]? = some (.chunk n κ t u)) (hj : q[j]? = some (.chunk n κ t' u'))
    (h : m.2[i]?.getD 0 = m.2[j]?.getD 0) : firstAt x P m q i = firstAt x P m q j ∧
      (readMosaicPiece x P q m i (.chunk n κ t u)).events = (readMosaicPiece x P q m j (.chunk n κ t' u')).events := by
  rw [firstAt_eq hi, firstAt_eq hj]
  simp only [readMosaicPiece, MosaicRequest.address, h]
  split <;> exact ⟨rfl, rfl⟩

/-- All slices of a chain belong to one step. -/
theorem slices_same (H : finiteMosaicAdmissible x P h m) {n κ t C} (hC : Slices (mosaicRequests h) (.chunk n κ) t C) {i j}
    (hi : i ∈ C) (hj : j ∈ C) : firstAt x P m (mosaicRequests h) i = firstAt x P m (mosaicRequests h) j := by
  obtain ⟨ρ, h1, -⟩ := slices_rank H hC
  obtain ⟨_, _, h2⟩ := slices_get hC i hi
  obtain ⟨_, _, h3⟩ := slices_get hC j hj
  exact (chunk_same h2 h3 ((h1 i hi).trans (h1 j hj).symm)).1

/-! ### Chains -/

/-- The first steps of the pieces of a chain follow the chain. -/
theorem chain_order {q : MosaicRequests} {x' P' m'} (A : Fine x P q m) (A' : Fine x' P' q m') {n t S J} (hC : Chained q n t S J) :
    (∀ i, i ∈ S ∨ i ∈ J → firstAt x P m q i < requestStep x P q m n t) ∧
    (∀ i, i ∈ S ∨ i ∈ J → firstAt x' P' m' q i < requestStep x' P' q m' n t) ∧
    ∀ i j, i ∈ S ∨ i ∈ J → j ∈ S ∨ j ∈ J → (firstAt x P m q i ≤ firstAt x P m q j ↔ firstAt x' P' m' q i ≤ firstAt x' P' m' q j) := by
  have sweep : ∀ {x P m}, Fine x P q m → ∀ {i t u}, q[i]? = some (.sweep n t u) →
      firstAt x P m q i = requestStep x P q m n t ∧ requestStep x P q m n t < requestStep x P q m n u := fun A _ _ _ hi =>
    ⟨by rw [firstAt_eq hi]; rfl, (A.valid _ _ hi).2.2.2.2.2.1⟩
  have jump : ∀ {x P m}, Fine x P q m → ∀ {i r}, q[i]? = some r → r.isJump = true → r.address = n →
      firstAt x P m q i = requestStep x P q m n (.beforeJump i) ∧ requestStep x P q m n (.beforeJump i) < requestStep x P q m n (.afterJump i) := by
    intro x P m A i r hi hr ha
    subst ha
    have := (jump_step hi hr (A.valid i r hi)).1
    simp [requestStep, this]
  have grow : ∀ {k : ℕ} {S J : List ℕ} {a b a' b' : ℕ}, firstAt x P m q k = a → a < b → firstAt x' P' m' q k = a' → a' < b' →
      ((∀ i, i ∈ S ∨ i ∈ J → firstAt x P m q i < a) ∧ (∀ i, i ∈ S ∨ i ∈ J → firstAt x' P' m' q i < a') ∧
      ∀ i j, i ∈ S ∨ i ∈ J → j ∈ S ∨ j ∈ J → (firstAt x P m q i ≤ firstAt x P m q j ↔ firstAt x' P' m' q i ≤ firstAt x' P' m' q j)) →
      ∀ {S' J' : List ℕ}, (∀ i, i ∈ S' ∨ i ∈ J' → i = k ∨ (i ∈ S ∨ i ∈ J)) →
      ((∀ i, i ∈ S' ∨ i ∈ J' → firstAt x P m q i < b) ∧ (∀ i, i ∈ S' ∨ i ∈ J' → firstAt x' P' m' q i < b') ∧
      ∀ i j, i ∈ S' ∨ i ∈ J' → j ∈ S' ∨ j ∈ J' → (firstAt x P m q i ≤ firstAt x P m q j ↔ firstAt x' P' m' q i ≤ firstAt x' P' m' q j)) := by
    intro k S J a b a' b' e l e' l' ⟨h1, h2, h3⟩ S' J' hS
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
    · rcases hS i hi with rfl | hi
      · omega
      · have := h1 i hi; omega
    · rcases hS i hi with rfl | hi
      · omega
      · have := h2 i hi; omega
    · rcases hS i hi with rfl | hi <;> rcases hS j hj with rfl | hj
      · simp
      · have := h1 j hj; have := h2 j hj; omega
      · have := h1 i hi; have := h2 i hi; omega
      · exact h3 i j hi hj
  induction hC with
  | nil => simp
  | sweep _ hi ih =>
    exact grow (sweep A hi).1 (sweep A hi).2 (sweep A' hi).1 (sweep A' hi).2 ih fun i hi => by simpa [or_assoc] using hi
  | jump _ hi hr ha ih =>
    exact grow (jump A hi hr ha).1 (jump A hi hr ha).2 (jump A' hi hr ha).1 (jump A' hi hr ha).2 ih fun i hi => by
      simp only [List.mem_cons] at hi; tauto

variable {c : FiniteChartCode}

theorem firstStep_eq (i : ℕ) : firstStep c x P m i = firstAt x P m (reqs c) i := by
  simp only [firstStep, piece, pieces_get]; rfl

theorem occurs_moves {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : ¬ IsCentral r) : Occurs (reqs c) r.address := ⟨r, List.mem_of_getElem? hi, hr, .refl⟩

theorem moves_central {r} (h : moves r = true) : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases h

/-- The place of a moving request in the chain of its caller: it starts with a member of the chain, or it is the terminal. -/
theorem in_chain (hN : NormalQ (reqs c)) {n S J} (hS : Served (reqs c) n S J)
    (h1 : ∀ i t u, (reqs c)[i]? = some (.sweep n t u) → i ∈ S) (h2 : ∀ i κ, (reqs c)[i]? = some (.bridge n κ) → i ∈ J)
    (h3 : ∀ i κ t u, (reqs c)[i]? = some (.chunk n κ t u) → ∃ C, i ∈ C ∧ Slices (reqs c) (.chunk n κ) .stop C ∧ ∃ i' ∈ C, i' ∈ J)
    {i r} (hi : (reqs c)[i]? = some r) (hr : moves r = true) (ha : r.address = n) :
    (∃ k, (k ∈ S ∨ k ∈ J) ∧ ∀ x P m, c.Realized x P m → firstAt x P m (reqs c) i = firstAt x P m (reqs c) k) ∨
      ∃ (i0 : ℕ) (t : MosaicTime), (reqs c)[i0]? = some (.terminal n t) ∧ Chained (reqs c) n t S J ∧
        ∀ x P m, c.Realized x P m → firstAt x P m (reqs c) i = requestStep x P (reqs c) m n t := by
  subst ha
  cases r with
  | fresh a => cases hr
  | central => cases hr
  | sweep a t u => exact .inl ⟨i, .inl (h1 i t u hi), fun _ _ _ _ => rfl⟩
  | bridge a κ => exact .inl ⟨i, .inr (h2 i κ hi), fun _ _ _ _ => rfl⟩
  | face a κ => exact absurd rfl ((hN.plain _ (List.mem_of_getElem? hi) a).2 κ)
  | chunk a κ t u =>
    obtain ⟨C, hiC, hC, k, hk, hkJ⟩ := h3 i κ t u hi
    exact .inl ⟨k, .inr hkJ, fun x P m hx => slices_same hx.1 hC hiC hk⟩
  | terminal a t =>
    obtain ⟨i0, t0, hi0, hch⟩ := hS
    refine .inr ⟨i0, t0, hi0, hch, fun x P m hx => ?_⟩
    obtain rfl := terminal_unique (adm_of hx.1) hi hi0
    cases hi.symm.trans hi0
    rw [firstAt_eq hi]; rfl

/-- **Order of the pieces of one caller.** -/
theorem order_of (hN : NormalQ (reqs c)) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i i' r r'}
    (hi : (reqs c)[i]? = some r) (hi' : (reqs c)[i']? = some r') (hr : moves r = true) (hr' : moves r' = true) (ha : r.address = r'.address) :
    firstAt x P m (reqs c) i ≤ firstAt x P m (reqs c) i' ↔ firstAt x' P' m' (reqs c) i ≤ firstAt x' P' m' (reqs c) i' := by
  obtain ⟨S, J, hS, h1, h2, h3⟩ := hN.chains _ (occurs_moves hi (moves_central hr))
  have A : Fine x P (reqs c) m := (adm_of hx.1).toFine
  have A' : Fine x' P' (reqs c) m' := (adm_of hx'.1).toFine
  rcases in_chain hN hS h1 h2 h3 hi hr rfl with ⟨k, hk, e⟩ | ⟨i0, t, h0, hch, e⟩ <;>
    rcases in_chain hN hS h1 h2 h3 hi' hr' ha.symm with ⟨k', hk', e'⟩ | ⟨i0', t', h0', hch', e'⟩ <;>
    rw [e _ _ _ hx, e _ _ _ hx', e' _ _ _ hx, e' _ _ _ hx']
  · obtain ⟨_, _, -, hch⟩ := hS
    exact (chain_order A A' hch).2.2 k k' hk hk'
  · obtain ⟨a, b, -⟩ := chain_order A A' hch'
    exact iff_of_true (a k hk).le (b k hk).le
  · obtain ⟨a, b, -⟩ := chain_order A A' hch
    have := a k' hk'; have := b k' hk'; omega
  · obtain rfl := terminal_unique (adm_of hx.1) h0 h0'
    cases h0.symm.trans h0'
    simp

/-- **No step is left out.** -/
theorem gapless_of (hN : NormalQ (reqs c)) : P866.Gapless c := by
  intro x P m hx i r hi hr l hl
  have A : Fine x P (reqs c) m := (adm_of hx.1).toFine
  rw [firstStep_eq] at hl
  obtain ⟨S, J, hS, h1, h2, h3⟩ := hN.chains _ (occurs_moves hi (moves_central hr))
  obtain ⟨i0, t, h0, hch⟩ := id hS
  have hlt : l < requestStep x P (reqs c) m r.address t := by
    rcases in_chain hN hS h1 h2 h3 hi hr rfl with ⟨k, hk, e⟩ | ⟨i1, t1, h4, -, e⟩
    · have := (chain_order A A hch).1 k hk
      rw [e _ _ _ hx] at hl; omega
    · obtain rfl := terminal_unique (adm_of hx.1) h0 h4
      cases h0.symm.trans h4
      rwa [e _ _ _ hx] at hl
  have last : ∀ {k s}, (reqs c)[k]? = some s → lastStep c x P m k = (readMosaicPiece x P (reqs c) m k s).last := fun {k s} hk => by
    simp only [lastStep, piece, pieces_get, pieceAt]
    rw [show (mosaicRequests c.key.requests)[k]? = some s from hk]; rfl
  obtain ⟨-, g2, -, -, g5, -⟩ := chain_ledger A hch
  rcases g2 l hlt with ⟨k, -, u, v, hk, k1, k2⟩ | ⟨k, hk, k1⟩
  · exact ⟨k, _, hk, rfl, rfl, by rw [firstStep_eq, firstAt_eq hk]; exact k1, by rw [last hk]; exact k2⟩
  · obtain ⟨s, h4, h5, h6⟩ := g5 k hk
    refine ⟨k, s, h4, by cases s <;> simp_all [MosaicRequest.isJump, moves], h6, by rw [firstStep_eq, k1], ?_⟩
    rw [last h4, (P1514.jump_first h5 h4 (A.valid k s h4)).2, ← firstAt_eq h4, k1]; omega

/-! ### Slices of one ring -/

theorem start_eq {i r} (hi : (reqs c)[i]? = some r) : sliceStart c x P m i = (readMosaicPiece x P (reqs c) m i r).outerStart := by
  simp only [sliceStart, piece, pieces_get, pieceAt]
  rw [show (mosaicRequests c.key.requests)[i]? = some r from hi]; rfl

/-- The ends of the slices of a chain are cuts of ONE outer number. -/
theorem slices_ends (hx : c.Realized x P m) {n κ t C} (hC : Slices (reqs c) (.chunk n κ) t C) :
    ∃ N : ℕ, ∀ i ∈ C, ∀ t u, (reqs c)[i]? = some (.chunk n κ t u) →
      (readMosaicPiece x P (reqs c) m i (.chunk n κ t u)).outerStart = ⌊(N : ℝ) * mosaicTime m t⌋₊ ∧
      (readMosaicPiece x P (reqs c) m i (.chunk n κ t u)).outerStop = ⌊(N : ℝ) * mosaicTime m u⌋₊ ∧
      ⌊(N : ℝ) * mosaicTime m t⌋₊ < ⌊(N : ℝ) * mosaicTime m u⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m u⌋₊ ≤ N := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  rcases List.eq_nil_or_concat C with rfl | ⟨C', k, rfl⟩
  · exact ⟨0, by simp⟩
  obtain ⟨t0, u0, h0⟩ := slices_get hC k (by simp)
  obtain ⟨_, e, _, s, runs, -, h2, -, -, -, h5, -, -⟩ := ring_read (r := .chunk n κ t0 u0) rfl (A.valid k _ h0)
  refine ⟨runs.length, fun i hi t u hi' => ?_⟩
  have h6 := slices_same hx.1 hC hi (j := k) (by simp)
  rw [firstAt_eq hi', firstAt_eq h0] at h6
  obtain ⟨_, e', _, s', runs', -, h2', -, -, -, h5', h7, h8, -⟩ := ring_read (r := .chunk n κ t u) rfl (A.valid i _ hi')
  have h2 : (mosaicTrace x n)[(readMosaicPiece x P (reqs c) m k (.chunk n κ t0 u0)).first]? = some e := h2
  rw [← h6] at h2
  cases h2.symm.trans h2'
  cases h5.symm.trans h5'
  obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk n κ t u) rfl (A.valid i _ hi') h2' h5
  refine ⟨o1, o2, ?_, ?_⟩
  · exact o1 ▸ o2 ▸ h7
  · exact o2 ▸ h8

/-- **Order of the slices of one ring.** -/
theorem ring_of (hN : NormalQ (reqs c)) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i i' r r'}
    (hi : (reqs c)[i]? = some r) (hi' : (reqs c)[i']? = some r') (hr : r.isChunk = true) (hr' : r'.isChunk = true) (hm : moves r = moves r')
    (ha : r.address = r'.address) (hf : firstAt x P m (reqs c) i = firstAt x P m (reqs c) i') :
    sliceStart c x P m i ≤ sliceStart c x P m i' ↔ sliceStart c x' P' m' i ≤ sliceStart c x' P' m' i' := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  cases r with
  | central t u =>
    obtain ⟨t', u', rfl⟩ : ∃ t' u', r' = .central t' u' := by cases r' <;> simp_all [moves, MosaicRequest.isChunk]
    obtain ⟨C, hC, hall⟩ := hN.central
    have key : ∀ {x P m}, c.Realized x P m → ∀ i ∈ C, ∀ t u, (reqs c)[i]? = some (.central t u) →
        sliceStart c x P m i = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ ∧ ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ < ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ :=
      fun {x P m} hx i _ t u hi => by
        have hv := ((adm_of hx.1).valid i _ hi).2.2.2
        rw [request_eq] at hv
        exact ⟨start_eq hi, hv.2.2.2.2.2.2.1⟩
    exact (slices_order (F := fun t => ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊) (F' := fun t => ⌊(palmBlue x' : ℝ) * mosaicTime m' t⌋₊) hC (key hx) (key hx')).2
      i (hall i _ _ hi) i' (hall i' _ _ hi')
  | face a κ => exact absurd rfl ((hN.plain _ (List.mem_of_getElem? hi) a).2 κ)
  | chunk a κ t u =>
    obtain ⟨a', κ', t', u', rfl⟩ : ∃ a' κ' t' u', r' = .chunk a' κ' t' u' := by
      cases r' with
      | chunk a' κ' t' u' => exact ⟨a', κ', t', u', rfl⟩
      | face a κ => exact absurd rfl ((hN.plain _ (List.mem_of_getElem? hi') a).2 κ)
      | _ => simp_all [moves, MosaicRequest.isChunk]
    obtain rfl : a = a' := ha
    obtain ⟨S, J, ⟨i0, t0, h0, hch⟩, -, -, h3⟩ := hN.chains a (occurs_moves hi (moves_central rfl))
    obtain ⟨C, hiC, hC, k, hk, hkJ⟩ := h3 i κ t u hi
    obtain ⟨C', hiC', hC', k', hk', hkJ'⟩ := h3 i' κ' t' u' hi'
    -- the two chains contain the same designated member
    obtain rfl : k = k' := (first_inj A.toFine hch).1 hkJ hkJ' (by

      rw [← slices_same hx.1 hC hiC hk, ← slices_same hx.1 hC' hiC' hk', hf])
    obtain ⟨_, _, e1⟩ := slices_get hC k hk
    obtain ⟨_, _, e2⟩ := slices_get hC' k hk'
    cases e1.symm.trans e2
    -- so `i` is a member of the second chain
    have hi2 : i ∈ C' := by
      by_contra hn
      obtain ⟨N, hN'⟩ := slices_ends hx hC'
      obtain ⟨c1, c2, c3, c4⟩ := hN' i' hiC' _ _ hi'
      obtain ⟨_, e, _, s, runs, -, g2, -, -, -, g5, g6, g7, -⟩ := ring_read (r := .chunk a κ t u) rfl (A.valid i _ hi)
      obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk a κ t u) rfl (A.valid i _ hi) g2 g5
      obtain ⟨_, e', _, s', runs', -, g2', -, -, -, g5', g6', g7', -⟩ := ring_read (r := .chunk a κ t' u') rfl (A.valid i' _ hi')
      -- the outer number of the second chain
      have hlen : runs.length ≤ N := by
        obtain ⟨N1, hN1⟩ := slices_ends hx hC
        by_contra hlt
        push Not at hlt
        obtain ⟨j, hj, v, w, hj', j1, j2⟩ := slices_cover (F := fun t => ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) hC' (by simp [mosaicTime])
          (o := N) (by simpa [mosaicTime] using hlt)
        obtain ⟨d1, d2, d3, d4⟩ := hN' j hj _ _ hj'
        have hfj := slices_same hx.1 hC' hj hiC'
        rw [← hf, firstAt_eq hj', firstAt_eq hi] at hfj
        obtain ⟨-, d6⟩ := P1514.ring_outer (r := .chunk a κ v w) rfl (A.valid j _ hj') (e := e) (runs := runs) (side := s) (by rw [hfj]; exact g2) g5
        have d6 : _ = ⌊(runs.length : ℝ) * mosaicTime m w⌋₊ := d6
        omega
      obtain ⟨j, hj, v, w, hj', j1, j2⟩ := slices_cover (F := fun t => ⌊(N : ℝ) * mosaicTime m t⌋₊) hC' (by simp [mosaicTime])
        (o := (readMosaicPiece x P (reqs c) m i (.chunk a κ t u)).outerStart) (by simp only [mosaicTime, mul_one, Nat.floor_natCast]; omega)
      obtain ⟨d1, d2, d3, d4⟩ := hN' j hj _ _ hj'
      have hfj := slices_same hx.1 hC' hj hiC'
      rw [← hf, firstAt_eq hj', firstAt_eq hi] at hfj
      have := (compete A.toFine hi rfl hj' rfl (by rintro rfl; exact hn hj)).2.2 rfl hfj
      omega
    obtain ⟨N, hN⟩ := slices_ends hx hC'
    obtain ⟨N', hN'⟩ := slices_ends hx' hC'
    exact (slices_order (F := fun t => ⌊(N : ℝ) * mosaicTime m t⌋₊) (F' := fun t => ⌊(N' : ℝ) * mosaicTime m' t⌋₊) hC'
      (fun j hj t u h => ⟨(start_eq h).trans (hN j hj t u h).1, (hN j hj t u h).2.2.1⟩)
      (fun j hj t u h => ⟨(start_eq h).trans (hN' j hj t u h).1, (hN' j hj t u h).2.2.1⟩)).2 i hi2 i' hiC'
  | _ => cases hr

end CriticalFK.P1800
