import CriticalFK.P2070Root

/-! P2070: the chains of a normal list of requests go over to a list of the same form: one mark cuts one axis at one place (`MarksSeparate`), so the times fit literally. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866
open P865 (Occurs Under Chained Served)
open P873 (child)
open P1629 (Slices)
open P1995 (SameForm SameRequest SameTime)

variable {q q' : MosaicRequests} {m' : MosaicMarks} {t t1 t2 : MosaicTime}

/-- One of two times of the same form at the same mark. -/
theorem time_glue (S : MarksSeparate q' m') (h1 : SameTime t t1) (h2 : SameTime t t2) {i j : ℕ} {a b : MosaicRequest} (ha : q'[i]? = some a) (hb : q'[j]? = some b) (k1 : t1 ∈ a.times) (k2 : t2 ∈ b.times) :
    t1 = t2 ∧ ((∃ lo hi k, t = .mark lo hi k) → markAxis (m'.2[i]?.getD 0) a = markAxis (m'.2[j]?.getD 0) b) := by
  cases t with
  | mark lo hi k =>
    cases t1 with
    | mark lo1 hi1 j1 =>
      cases t2 with
      | mark lo2 hi2 j2 =>
        obtain rfl : k = j1 := h1
        obtain rfl : k = j2 := h2
        obtain ⟨rfl, rfl, h⟩ := S i j a b ha hb _ _ _ _ _ k1 k2
        exact ⟨rfl, fun _ => h⟩
      | _ => exact h2.elim
    | _ => exact h1.elim
  | start => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact ⟨rfl, by rintro ⟨_, _, _, h⟩; cases h⟩
  | stop => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact ⟨rfl, by rintro ⟨_, _, _, h⟩; cases h⟩
  | beforeJump l => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact ⟨congrArg _ ((h1 : l = _).symm.trans h2), by rintro ⟨_, _, _, h⟩; cases h⟩
  | afterJump l => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact ⟨congrArg _ ((h1 : l = _).symm.trans h2), by rintro ⟨_, _, _, h⟩; cases h⟩

/-- The same, if only a mark needs a place. -/
theorem time_same (S : MarksSeparate q' m') (h1 : SameTime t t1) (h2 : SameTime t t2) (h : (∃ lo hi k, t = .mark lo hi k) → ∃ (i : ℕ) (r : MosaicRequest), q'[i]? = some r ∧ t1 ∈ r.times)
    {j : ℕ} {b : MosaicRequest} (hb : q'[j]? = some b) (k2 : t2 ∈ b.times) : t1 = t2 := by
  by_cases hm : ∃ lo hi k, t = .mark lo hi k
  · obtain ⟨i, r, k0, k1⟩ := h hm
    exact (time_glue S h1 h2 k0 hb k1 k2).1
  · cases t with
    | mark lo hi k => exact (hm ⟨_, _, _, rfl⟩).elim
    | start => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | rfl
    | stop => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | rfl
    | beforeJump l => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact congrArg _ ((h1 : l = _).symm.trans h2)
    | afterJump l => cases t1 <;> cases t2 <;> first | exact h1.elim | exact h2.elim | exact congrArg _ ((h1 : l = _).symm.trans h2)

/-- **Chains of slices.** `b` stands for the cutoff. -/
theorem slices_mate {β : Type} {mk : MosaicTime → MosaicTime → MosaicRequest} {mk' : β → MosaicTime → MosaicTime → MosaicRequest} (S : MarksSeparate q' m')
    (H1 : ∀ (i : ℕ) (t u : MosaicTime), q[i]? = some (mk t u) → ∃ b t' u', q'[i]? = some (mk' b t' u') ∧ SameTime t t' ∧ SameTime u u') (H2 : ∀ b t u, (mk' b t u).times = [t, u])
    (H3 : ∀ (r r' : ℕ) b b' t u t' u', markAxis r (mk' b t u) = markAxis r' (mk' b' t' u') → b = b')
    (H4 : ∀ (i : ℕ) t u, q[i]? = some (mk t u) → t ≠ .stop ∧ u ≠ .start ∧ t.isJumpCut = false ∧ u.isJumpCut = false) {u C} (h : Slices q mk u C) :
    C = [] ∧ u = .start ∨ ∃ (b : β) (u' t' : MosaicTime) (k : ℕ) (C0 : List ℕ), C = k :: C0 ∧ q'[k]? = some (mk' b t' u') ∧ SameTime u u' ∧ Slices q' (mk' b) u' C := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @slice t u C i hC hi ih =>
    right
    obtain ⟨b, t2, u2, g1, g2, g3⟩ := H1 i t u hi
    refine ⟨b, u2, t2, i, C, rfl, g1, g3, .slice ?_ g1⟩
    rcases ih with ⟨rfl, rfl⟩ | ⟨b0, u0, t0, k, C0, rfl, k1, k2, k3⟩
    · cases t2 <;> first | exact g2.elim | exact .nil
    · obtain ⟨n1, -, n3, -⟩ := H4 i t u hi
      obtain ⟨e1, e2⟩ := time_glue S k2 g2 k1 g1 (by rw [H2]; simp) (by rw [H2]; simp)
      have hm : ∃ lo hi k, t = .mark lo hi k := by
        cases hC with
        | slice _ hk =>
          obtain ⟨-, l2, -, -⟩ := H4 _ _ _ hk
          cases t with
          | mark lo hi k => exact ⟨_, _, _, rfl⟩
          | start => exact (l2 rfl).elim
          | stop => exact (n1 rfl).elim
          | _ => cases n3
      rw [← e1, ← H3 _ _ _ _ _ _ _ _ (e2 hm)]
      exact k3

theorem slices_stop {β : Type} {mk : MosaicTime → MosaicTime → MosaicRequest} {mk' : β → MosaicTime → MosaicTime → MosaicRequest} (S : MarksSeparate q' m')
    (H1 : ∀ (i : ℕ) (t u : MosaicTime), q[i]? = some (mk t u) → ∃ b t' u', q'[i]? = some (mk' b t' u') ∧ SameTime t t' ∧ SameTime u u') (H2 : ∀ b t u, (mk' b t u).times = [t, u])
    (H3 : ∀ (r r' : ℕ) b b' t u t' u', markAxis r (mk' b t u) = markAxis r' (mk' b' t' u') → b = b')
    (H4 : ∀ (i : ℕ) t u, q[i]? = some (mk t u) → t ≠ .stop ∧ u ≠ .start ∧ t.isJumpCut = false ∧ u.isJumpCut = false) {C} (h : Slices q mk .stop C) :
    ∃ b, Slices q' (mk' b) .stop C := by
  rcases slices_mate S H1 H2 H3 H4 h with ⟨-, h⟩ | ⟨b, u', -, -, -, -, -, h1, h2⟩
  · cases h
  · cases u' <;> first | exact h1.elim | exact ⟨b, h2⟩

/-! ### Two codes -/

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m : MosaicMarks} {n n' : S12.Address}

theorem marks_separate (hx : c.Realized x P m) : MarksSeparate (reqs c) m := hx.1.1.2.2

/-- **Chains of a caller.** -/
theorem chained_mate (hf : SameForm (reqs c) (reqs c')) (S : MarksSeparate (reqs c') m') (hn : Mate c c' n n') {I J} (h : Chained (reqs c) n t I J) :
    ∃ t', SameTime t t' ∧ Chained (reqs c') n' t' I J ∧ ((∃ lo hi k, t = .mark lo hi k) → ∃ (i : ℕ) (r : MosaicRequest), (reqs c')[i]? = some r ∧ t' ∈ r.times) := by
  induction h with
  | nil => exact ⟨.start, trivial, .nil, by rintro ⟨_, _, _, h⟩; cases h⟩
  | @sweep t u I J i _ hi ih =>
    obtain ⟨t', h1, h2, h3⟩ := ih
    obtain ⟨r', g1, g2, -⟩ := form_get hf hi
    cases r' with
    | sweep b t2 u2 =>
      have e : b = n' := (mate_inj hf (mate_address hf hi g1) hn).1 rfl
      subst e
      have := time_same S h1 g2.1 h3 g1 (by simp [MosaicRequest.times])
      subst this
      exact ⟨u2, g2.2, .sweep h2 g1, fun _ => ⟨i, _, g1, by simp [MosaicRequest.times]⟩⟩
    | _ => exact g2.elim
  | @jump I J i r _ hi hr ha ih =>
    obtain ⟨t', h1, h2, h3⟩ := ih
    obtain ⟨r', g1, g2, -⟩ := form_get hf hi
    obtain rfl : t' = .beforeJump i := by cases t' <;> first | exact h1.elim | exact congrArg _ (h1 : i = _).symm
    exact ⟨.afterJump i, rfl, .jump h2 g1 (by rw [SR.jump g2]; exact hr) ((mate_inj hf (mate_address hf hi g1) hn).1 ha), by rintro ⟨_, _, _, h⟩; cases h⟩

theorem served_mate (hf : SameForm (reqs c) (reqs c')) (S : MarksSeparate (reqs c') m') (hn : Mate c c' n n') {I J} (h : Served (reqs c) n I J) : Served (reqs c') n' I J := by
  obtain ⟨i, t, h1, h2⟩ := h
  obtain ⟨t', g1, g2, g3⟩ := chained_mate hf S hn h2
  obtain ⟨r', k1, k2, -⟩ := form_get hf h1
  cases r' with
  | terminal b t2 =>
    have e : b = n' := (mate_inj hf (mate_address hf h1 k1) hn).1 rfl
    subst e
    have := time_same S g1 k2 g3 k1 (by simp [MosaicRequest.times])
    subst this
    exact ⟨i, _, k1, g2⟩
  | _ => exact k2.elim

/-- A caller with requests has a mate with requests. The blue root is a case of its own: a child of it could be the mate of the red root. -/
theorem occurs_mate (hf : SameForm (reqs c) (reqs c')) (h0 : Occurs (reqs c) []) (h : Occurs (reqs c') n') : ∃ n, Mate c c' n n' ∧ Occurs (reqs c) n := by
  obtain ⟨r', h1, h2, h3⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨r, g1, g2, -⟩ := form_get (form_symm hf) hi
  have hp : n' <+: r'.address := P1804.prefix_of_under h3
  have hM := mate_symm (form_symm hf) (mate_prefix (form_symm hf) (mate_address (form_symm hf) hi g1) hp)
  refine ⟨_, hM, ?_⟩
  by_cases hn : n' = []
  · subst hn; simpa using h0
  · refine ⟨r, List.mem_of_getElem? g1, ?_, P1805.under_prefix ?_ (List.take_prefix _ _)⟩
    · rintro ⟨t, u, rfl⟩
      cases r' <;> first | exact g2.elim | exact h2 ⟨_, _, rfl⟩
    · intro h
      have := mate_length hf hM
      rw [h] at this
      exact hn (List.eq_nil_of_length_eq_zero (by simpa using this))

theorem chains_mate (hf : SameForm (reqs c) (reqs c')) (hx' : c'.Realized x' P' m') (hC : P865.Chains c) (h0 : Occurs (reqs c) []) : P865.Chains c' := by
  intro n' hn'
  obtain ⟨n, h1, h2⟩ := occurs_mate hf h0 hn'
  obtain ⟨I, J, h3⟩ := hC n h2
  exact ⟨I, J, served_mate hf (marks_separate hx') h1 h3⟩

/-- The cuts of a slice of a ring. -/
theorem chunk_cuts (hx : c.Realized x P m) {i : ℕ} {a κ t u} (hi : (reqs c)[i]? = some (.chunk a κ t u)) : t ≠ .stop ∧ u ≠ .start ∧ t.isJumpCut = false ∧ u.isJumpCut = false := by
  have hv := (P865.adm_of hx.1).valid i _ hi
  obtain ⟨_, e, _, s, runs, -, h2, -, -, -, h5, h6, h7, -⟩ := P865.ring_read (r := .chunk a κ t u) rfl hv
  obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk a κ t u) rfl hv h2 h5
  have hv' := hv.2.2.2
  rw [P865.request_eq] at hv'
  rw [o1, o2] at h6
  rw [o2] at h7
  refine ⟨?_, ?_, hv'.2.2.2.1, hv'.2.2.2.2.1⟩
  · rintro rfl; simp only [P1514.cuts, mosaicTime, mul_one, Nat.floor_natCast] at h6 h7; omega
  · rintro rfl; simp [P1514.cuts, mosaicTime] at h6

theorem central_cuts (hx : c.Realized x P m) {i : ℕ} {t u} (hi : (reqs c)[i]? = some (.central t u)) : t ≠ .stop ∧ u ≠ .start ∧ t.isJumpCut = false ∧ u.isJumpCut = false := by
  have hv := ((P865.adm_of hx.1).valid i _ hi).2.2.2
  rw [P865.request_eq] at hv
  obtain ⟨-, -, h3, h4, -, -, h7, h8⟩ := hv
  change ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ < ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ at h7
  change ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ≤ palmBlue x at h8
  refine ⟨?_, ?_, h3, h4⟩
  · rintro rfl
    rw [show mosaicTime m .stop = 1 from rfl, mul_one, Nat.floor_natCast] at h7; omega
  · rintro rfl; simp [mosaicTime] at h7

/-- **The normal form of the list goes over.** -/
theorem form_mate (hf : SameForm (reqs c) (reqs c')) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (H : P1629.NormalQ (reqs c)) (h0 : Occurs (reqs c) []) (hc : CutOnce (reqs c')) : P1629.NormalQ (reqs c') where
  chains := by
    intro n' hn'
    obtain ⟨n, h1, h2⟩ := occurs_mate hf h0 hn'
    obtain ⟨I, J, h3, h4, h5, h6⟩ := H.chains n h2
    have hf' := form_symm hf
    have back : ∀ {i r'}, (reqs c')[i]? = some r' → r'.address = n' → ∃ r, (reqs c)[i]? = some r ∧ SameRequest r r' ∧ r.address = n := fun {i r'} g1 g2 => by
      obtain ⟨r, k1, k2, -⟩ := form_get hf' g1
      exact ⟨r, k1, sameRequest_symm k2, (mate_inj hf (mate_address hf k1 g1) h1).2 g2⟩
    refine ⟨I, J, served_mate hf (marks_separate hx') h1 h3, fun i t u g => ?_, fun i κ g => ?_, fun i κ t u g => ?_⟩
    · obtain ⟨r, k1, k2, k3⟩ := back g rfl
      cases r <;> first | exact k2.elim | (subst k3; exact h4 _ _ _ k1)
    · obtain ⟨r, k1, k2, k3⟩ := back g rfl
      cases r <;> first | exact k2.elim | (subst k3; exact h5 _ _ k1)
    · obtain ⟨r, k1, k2, k3⟩ := back g rfl
      cases r with
      | chunk a κ0 t0 u0 =>
        obtain rfl : a = n := k3
        obtain ⟨C, c1, c2, c3⟩ := h6 _ _ _ _ k1
        obtain ⟨b, hb⟩ := slices_stop (mk' := fun κ => .chunk n' κ) (marks_separate hx') (fun i t u hi => by
          obtain ⟨r', g1, g2, -⟩ := form_get hf hi
          cases r' with
          | chunk a' κ' t' u' =>
            obtain rfl : a' = n' := (mate_inj hf (mate_address hf hi g1) h1).1 rfl
            exact ⟨κ', t', u', g1, g2⟩
          | _ => exact g2.elim) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ h => by simpa [markAxis] using (congrArg (fun z => z.2.2.1) h)) (fun i t u hi => chunk_cuts hx hi) c2
        obtain ⟨_, _, hk⟩ := P1800.slices_get hb i c1
        obtain rfl : b = κ := by have := g.symm.trans hk; simp only [Option.some.injEq, MosaicRequest.chunk.injEq] at this; exact this.2.1.symm
        exact ⟨C, c1, hb, c3⟩
      | _ => exact k2.elim
  central := by
    obtain ⟨C, c1, c2⟩ := H.central
    obtain ⟨-, hb⟩ := slices_stop (β := Unit) (mk' := fun _ => .central) (marks_separate hx') (fun i t u hi => by
      obtain ⟨r', g1, g2, -⟩ := form_get hf hi
      cases r' with
      | central t' u' => exact ⟨(), t', u', g1, g2⟩
      | _ => exact g2.elim) (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => rfl) (fun i t u hi => central_cuts hx hi) c1
    refine ⟨C, hb, fun i t u hi => ?_⟩
    obtain ⟨r, k1, k2, -⟩ := form_get (form_symm hf) hi
    cases r <;> first | exact k2.elim | exact c2 _ _ _ k1
  plain := by
    intro r' hr' a
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hr'
    obtain ⟨r, k1, k2, -⟩ := form_get (form_symm hf) hi
    constructor
    · rintro rfl; cases r <;> first | exact k2.elim | exact (H.plain _ (List.mem_of_getElem? k1) _).1 rfl
    · rintro κ rfl; cases r <;> first | exact k2.elim | exact (H.plain _ (List.mem_of_getElem? k1) _).2 _ rfl
  cut := hc

end CriticalFK.P2070
