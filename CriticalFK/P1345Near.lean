import CriticalFK.P881Normal

/-! P1345: the prescribed values of `P881Base` with ONE discrepancy equal to one.
All rings have two outer bases. The inner side of the ring which contains the
distinguished chunk has three; a disk born from it starts with the lengths (0,1). -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 P881

/-- No discrepancy, or the unit discrepancy of one chunk. -/
def UnitPoint (c : FiniteChartCode) (δ : IntVec c.key.schema.chunks) : Prop :=
  δ = 0 ∨ ∃ a, δ = Pi.single a 1

def extra (c : FiniteChartCode) (R : ℕ → Finset ℕ) (δ : IntVec c.key.schema.chunks) (i : ℕ) : ℤ :=
  ∑ i' ∈ R i, disc c δ (chunkRank (reqs c) i')

theorem disc_zero (c : FiniteChartCode) (r : ℕ) : disc c 0 r = 0 := by
  unfold disc; split <;> rfl

theorem disc_single (c : FiniteChartCode) (a : Fin c.key.schema.chunks) (r : ℕ) :
    disc c (Pi.single a 1) r = if r = a.val then 1 else 0 := by
  unfold disc
  split
  · rename_i h
    by_cases hr : r = a.val
    · have : (⟨r, h⟩ : Fin c.key.schema.chunks) = a := Fin.ext hr
      rw [this, ite_eq_left hr, Pi.single_eq_same]
    · rw [ite_eq_right hr, Pi.single_eq_of_ne (fun h' => hr (congrArg Fin.val h'))]
  · rename_i h
    rw [ite_eq_right]
    rintro rfl
    exact h a.isLt

/-- Size of the source of a disk at a prescribed point, minus two. -/
def sourceExtra (c : FiniteChartCode) (R : ℕ → Finset ℕ) (δ : IntVec c.key.schema.chunks) :
    Source → ℤ
  | .inner i => extra c R δ i
  | _ => 0

/-- The prescribed state after n operations, if the birth has the lengths (0,q). -/
def virtFrom (q : ℤ) (ops : List Op) (n : ℕ) : ℤ × ℤ := if n = 0 then (0,q) else virt ops n

theorem virtFrom_zero (q ops) : virtFrom q ops 0 = (0,q) := rfl
theorem virtFrom_succ (q ops n) : virtFrom q ops (n+1) = virt ops (n+1) :=
  ite_eq_right (Nat.succ_ne_zero n)

theorem virtFrom_bound {q : ℤ} (hq : q = 0 ∨ q = 1) (ops : List Op) (n : ℕ) :
    |(virtFrom q ops n).1| ≤ 4 ∧ |(virtFrom q ops n).2| ≤ 4 := by
  cases n with
  | zero => rcases hq with rfl | rfl <;> simp [virtFrom_zero]
  | succ n => rw [virtFrom_succ]; exact virt_bound ops _

section defs
variable (c : FiniteChartCode) (H : S12.Address → List Op) (Q : S12.Address → ℤ)

def changeFrom (r : ℕ) : ℤ × ℤ :=
  if h : ∃ q, SweepAt c H r q then
    ((virtFrom (Q h.choose.1) (H h.choose.1) (h.choose.2+1)).1 -
        (virtFrom (Q h.choose.1) (H h.choose.1) h.choose.2).1,
      (virtFrom (Q h.choose.1) (H h.choose.1) (h.choose.2+1)).2 -
        (virtFrom (Q h.choose.1) (H h.choose.1) h.choose.2).2) else 0

def baseFrom (R : ℕ → Finset ℕ) : S12.CoordinateKey → ℤ
  | .outer r => if ∃ i q, (reqs c)[i]? = some q ∧ q.isChunk = true ∧
      chunkRank (reqs c) i = r ∧ ∀ i' ∈ R i, i ≤ i' then 2 else 0
  | .bridge _ => 2
  | .freshMark _ _ => 0
  | .sweepLeft r => (changeFrom c H Q r).1
  | .sweepRight r => (changeFrom c H Q r).2
end defs

theorem changeFrom_bound (c H) {Q : S12.Address → ℤ} (hQ : ∀ a, Q a = 0 ∨ Q a = 1) (r) :
    |(changeFrom c H Q r).1| ≤ 10 ∧ |(changeFrom c H Q r).2| ≤ 10 := by
  unfold changeFrom
  split
  · rename_i h
    have h1 := virtFrom_bound (hQ h.choose.1) (H h.choose.1) h.choose.2
    have h2 := virtFrom_bound (hQ h.choose.1) (H h.choose.1) (h.choose.2+1)
    simp only [abs_le] at *
    omega
  · simp

section point
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks} {H : S12.Address → List Op} {Q : S12.Address → ℤ}
  {y : IntVec c.key.schema.first.length} {δ : IntVec c.key.schema.chunks}

/-- At most one slice of a ring carries the unit. -/
theorem extra_bound (hδ : UnitPoint c δ) (i : ℕ) :
    extra c (ringOf p c z) δ i = 0 ∨ extra c (ringOf p c z) δ i = 1 := by
  unfold extra
  rcases hδ with rfl | ⟨a, rfl⟩
  · exact .inl (Finset.sum_eq_zero fun _ _ => disc_zero c _)
  · simp only [disc_single]
    by_cases h : ∃ l ∈ ringOf p c z i, chunkRank (reqs c) l = a.val
    · obtain ⟨l, hl, hla⟩ := h
      right
      rw [Finset.sum_eq_single l, ite_eq_left hla]
      · intro b hb hbl
        refine ite_eq_right fun hba => hbl ?_
        obtain ⟨r, h1, h2⟩ := ring_chunk hb
        obtain ⟨r', h1', h2'⟩ := ring_chunk hl
        exact rank_inj _ _ h1 h2 h1' h2' (hba.trans hla.symm)
      · exact fun h => absurd hl h
    · exact .inl (Finset.sum_eq_zero fun l hl => ite_eq_right fun h' => h ⟨l, hl, h'⟩)

theorem sourceExtra_bound (hδ : UnitPoint c δ) (k : Source) :
    sourceExtra c (ringOf p c z) δ k = 0 ∨ sourceExtra c (ringOf p c z) δ k = 1 := by
  cases k with
  | inner i => exact extra_bound hδ i
  | bridge => exact .inl rfl
  | outer => exact .inl rfl

/-- y has the prescribed values except possibly at the target marks. -/
def BasedFrom (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (H : S12.Address → List Op) (Q : S12.Address → ℤ)
    (y : IntVec c.key.schema.first.length) : Prop :=
  ∀ i : Fin c.key.schema.first.length, (∀ b n, c.key.schema.first[i] ≠ .freshMark b (n+1)) →
    y i = baseFrom c H Q (ringOf p c z) c.key.schema.first[i]

theorem BasedFrom.val (hy : BasedFrom p c z H Q y) {i r} (h : (reqs c)[i]? = some r) {k}
    (hk : k ∈ requestCoordinates (reqs c) i r) (hn : ∀ b n, k ≠ .freshMark b n) :
    P881.val c y k = baseFrom c H Q (ringOf p c z) k := by
  have hm := key_mem h hk hn
  have hi := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k :=
    List.getElem_idxOf hi
  unfold P881.val
  rw [dite_eq_left hm]
  refine (hy ⟨_, hi⟩ fun b n h' => hn b _ (he.symm.trans h')).trans ?_
  rw [he]

theorem BasedFrom.outerTotal (hy : BasedFrom p c z H Q y) {i r} (h : (reqs c)[i]? = some r)
    (hr : r.isChunk = true) : P881.outerTotal c (ringOf p c z) y i = 2 := by
  have hne : (ringOf p c z i).Nonempty := ⟨i, ring_self h hr⟩
  set l := (ringOf p c z i).min' hne
  have hl : l ∈ ringOf p c z i := Finset.min'_mem _ _
  have hv : ∀ i' ∈ ringOf p c z i,
      P881.val c y (.outer (chunkRank (reqs c) i')) = if i' = l then 2 else 0 := by
    intro i' hi'
    obtain ⟨r', h', hr'⟩ := ring_chunk hi'
    rw [hy.val h' (by cases r' <;> simp_all [MosaicRequest.isChunk, requestCoordinates])
      (by simp)]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨k, q, hk, hq, he, hm⟩
      obtain rfl : k = i' := rank_inj _ _ hk hq h' hr' he
      rw [ring_eq hi'] at hm
      exact le_antisymm (hm _ hl) (Finset.min'_le _ _ hi')
    · rintro rfl
      exact ⟨_, r', h', hr', rfl, fun k hk => Finset.min'_le _ _ (ring_eq hi' ▸ hk)⟩
  unfold P881.outerTotal
  rw [Finset.sum_congr rfl hv, Finset.sum_ite_eq' _ _ _, ite_eq_left hl]

theorem BasedFrom.innerTotal (hy : BasedFrom p c z H Q y) {i r} (h : (reqs c)[i]? = some r)
    (hr : r.isChunk = true) :
    P881.innerTotal c (ringOf p c z) y δ i = 2 + extra c (ringOf p c z) δ i := by
  rw [← hy.outerTotal h hr]
  exact Finset.sum_add_distrib

theorem BasedFrom.size (hy : BasedFrom p c z H Q y) {k : Source} (hk : k.Valid c) :
    k.size c (ringOf p c z) y δ = 2 + sourceExtra c (ringOf p c z) δ k := by
  cases k with
  | bridge i =>
    obtain ⟨a, ε, h⟩ := hk
    exact hy.val h (by simp [requestCoordinates]) (by simp)
  | outer i =>
    obtain ⟨r, h, hr⟩ := hk
    exact hy.outerTotal h hr
  | inner i =>
    obtain ⟨r, h, hr⟩ := hk
    exact hy.innerTotal h hr

/-- Along the history of an active caller the prescribed states are reached. -/
theorem BasedFrom.run (hy : BasedFrom p c z H Q y) {a : S12.Address} (hw : Walk p c z a (H a))
    (n : ℕ) : n ≤ (H a).length →
      P881.run c (ringOf p c z) y (H a) (0, Q a) n = virtFrom (Q a) (H a) n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    obtain ⟨o, ho⟩ : ∃ o, (H a)[n]? = some o := ⟨_, List.getElem?_eq_getElem hn⟩
    have hb := hw.belongs o (List.mem_of_getElem? ho)
    simp only [P881.run, ho, ih (Nat.le_of_succ_le hn)]
    have hj : o.isJump → virtFrom (Q a) (H a) n = (1,0) := by
      intro hj
      obtain ⟨m, i, rfl, hm⟩ := hw.spaced n o ho hj
      simp only [virtFrom_succ, virt, hm]
      exact ite_eq_left ⟨o, ho, hj⟩
    cases o with
    | sweep i =>
      obtain ⟨t, u, hi⟩ := hb
      have hs : changeFrom c H Q (sweepRank (reqs c) i) =
          ((virtFrom (Q a) (H a) (n+1)).1 - (virtFrom (Q a) (H a) n).1,
            (virtFrom (Q a) (H a) (n+1)).2 - (virtFrom (Q a) (H a) n).2) := by
        have h : ∃ q, SweepAt c H (sweepRank (reqs c) i) q := ⟨(a,n), i, t, u, hi, rfl, ho⟩
        obtain ⟨i', t', u', h1, h2, h3⟩ := h.choose_spec
        obtain rfl : i' = i := rank_inj _ _ h1 rfl hi rfl h2
        have ha : h.choose.1 = a := by
          have := Option.some.inj (h1.symm.trans hi)
          injection this
        have hm : h.choose.2 = n := by
          rw [ha] at h3
          exact hw.once _ _ _ _ i' h3 ho (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
        unfold changeFrom
        rw [dite_eq_left h, ha, hm]
      have h1 : P881.val c y (.sweepLeft (sweepRank (reqs c) i)) =
          (changeFrom c H Q (sweepRank (reqs c) i)).1 :=
        hy.val hi (by simp [requestCoordinates]) (by simp)
      have h2 : P881.val c y (.sweepRight (sweepRank (reqs c) i)) =
          (changeFrom c H Q (sweepRank (reqs c) i)).2 :=
        hy.val hi (by simp [requestCoordinates]) (by simp)
      simp only [Op.step, h1, h2, hs, add_sub_cancel]
    | bridge i s =>
      obtain ⟨ε, hi⟩ := hb
      have h1 : P881.val c y (.bridge i) = 2 := hy.val hi (by simp [requestCoordinates]) (by simp)
      simp only [Op.step, h1, hj trivial, virtFrom_succ]
      cases s <;> simp only [shift, virt, ho] <;> norm_num
    | ring i s =>
      obtain ⟨r, hi, hr, _, _⟩ := hb
      simp only [Op.step, hy.outerTotal hi hr, hj trivial, virtFrom_succ]
      cases s <;> simp only [shift, virt, ho] <;> norm_num
end point

end CriticalFK.P1345
