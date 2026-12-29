import CriticalFK.P881Solve

/-! The prescribed values of all coordinates which are not target marks:
bridges have two slots, a ring has two outer bases (both in its first slice),
sweeps lead from one prescribed state to the next. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P881
open I01

theorem key_mem {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest} (h : (reqs c)[i]? = some r)
    {k : S12.CoordinateKey} (hk : k ∈ requestCoordinates (reqs c) i r)
    (hn : ∀ b n, k ≠ .freshMark b n) : k ∈ c.key.schema.first := by
  refine List.mem_append_left _ (List.mem_filter.mpr ⟨?_, ?_⟩)
  · exact List.mem_flatMap.mpr ⟨(r,i), List.mem_zipIdx_iff_getElem?.mpr h, hk⟩
  · cases k <;> simp_all

theorem rank_lt {α : Type} (f : α → Bool) (q : List α) {i i' : ℕ} {r : α}
    (h : q[i]? = some r) (hr : f r = true) (hi : i < i') :
    ((q.take i).filter f).length < ((q.take i').filter f).length := by
  have h1 : q.take (i+1) = q.take i ++ [r] := by
    rw [List.take_add_one, h]; rfl
  have h2 : ((q.take (i+1)).filter f).length = ((q.take i).filter f).length + 1 := by
    rw [h1, List.filter_append]; simp [hr]
  have h3 : (q.take (i+1)).Sublist (q.take i') := List.take_sublist_take_left hi
  have := (h3.filter f).length_le
  omega

theorem rank_inj {α : Type} (f : α → Bool) (q : List α) {i i' : ℕ} {r r' : α}
    (h : q[i]? = some r) (hr : f r = true) (h' : q[i']? = some r') (hr' : f r' = true)
    (he : ((q.take i).filter f).length = ((q.take i').filter f).length) : i = i' := by
  rcases lt_trichotomy i i' with hl | hl | hl
  · have := rank_lt f q h hr hl; omega
  · exact hl
  · have := rank_lt f q h' hr' hl; omega

section ring
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks}

theorem SameRing.symm {i i'} (h : SameRing p c z i i') : SameRing p c z i' i := by
  obtain ⟨r, r', h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨r', r, h2, h1, h4, h3, h5.symm, fun hc => ?_⟩
  obtain ⟨ha, hs⟩ := h6 (h5.trans hc)
  exact ⟨ha.symm, hs.mono fun _ h => h.symm⟩

theorem SameRing.trans {i i' i''} (h : SameRing p c z i i') (h' : SameRing p c z i' i'') :
    SameRing p c z i i'' := by
  obtain ⟨r, r', h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨s, s', k1, k2, k3, k4, k5, k6⟩ := h'
  obtain rfl : r' = s := Option.some.inj (h2.symm.trans k1)
  refine ⟨r, s', h1, k2, h3, k4, h5.trans k5, fun hc => ?_⟩
  obtain ⟨ha, hs⟩ := h6 hc
  obtain ⟨ka, ks⟩ := k6 (h5.symm.trans hc)
  exact ⟨ha.trans ka, (hs.and ks).mono fun _ h => h.1.trans h.2⟩

theorem ring_self {i r} (h : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    i ∈ ringOf p c z i :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.getElem?_eq_some_iff.mp h).1,
    r, r, h, h, hr, hr, rfl, fun _ => ⟨rfl, .of_forall fun _ => rfl⟩⟩

theorem ring_eq {i i'} (h : i' ∈ ringOf p c z i) : ringOf p c z i' = ringOf p c z i := by
  have h := (Finset.mem_filter.mp h).2
  exact Finset.filter_congr fun k _ => ⟨fun k => h.trans k, fun k => h.symm.trans k⟩

theorem ring_chunk {i i'} (h : i' ∈ ringOf p c z i) :
    ∃ r, (reqs c)[i']? = some r ∧ r.isChunk = true := by
  obtain ⟨_, r, r', _, h2, _, h4, _⟩ := Finset.mem_filter.mp h
  exact ⟨r', h2, h4⟩
end ring

/-- The prescribed state after n operations. -/
def virt (ops : List Op) : ℕ → ℤ × ℤ
  | 0 => (0,0)
  | n+1 => match ops[n]? with
    | some (.sweep _) => if ∃ o, ops[n+1]? = some o ∧ o.isJump then (1,0) else (0,0)
    | some (.bridge _ .left) => (-3,0)
    | some (.bridge _ .right) => (1,-4)
    | some (.ring _ _) => (1,0)
    | none => (0,0)

theorem virt_bound (ops : List Op) (n : ℕ) : |(virt ops n).1| ≤ 4 ∧ |(virt ops n).2| ≤ 4 := by
  cases n with
  | zero => simp [virt]
  | succ n =>
    simp only [virt]
    split
    · split <;> norm_num
    all_goals norm_num

/-- Sweep number i is operation number n of the history of its caller. -/
def SweepAt (c : FiniteChartCode) (H : S12.Address → List Op) (r : ℕ) (q : S12.Address × ℕ) : Prop :=
  ∃ i t u, (reqs c)[i]? = some (.sweep q.1 t u) ∧ sweepRank (reqs c) i = r ∧
    (H q.1)[q.2]? = some (.sweep i)

def sweepChange (c : FiniteChartCode) (H : S12.Address → List Op) (r : ℕ) : ℤ × ℤ :=
  if h : ∃ q, SweepAt c H r q then
    ((virt (H h.choose.1) (h.choose.2+1)).1 - (virt (H h.choose.1) h.choose.2).1,
      (virt (H h.choose.1) (h.choose.2+1)).2 - (virt (H h.choose.1) h.choose.2).2) else 0

theorem sweepChange_bound (c H r) : |(sweepChange c H r).1| ≤ 10 ∧ |(sweepChange c H r).2| ≤ 10 := by
  unfold sweepChange
  split
  · rename_i h
    have h1 := virt_bound (H h.choose.1) h.choose.2
    have h2 := virt_bound (H h.choose.1) (h.choose.2+1)
    simp only [abs_le] at *
    omega
  · simp

/-- Prescribed value of every coordinate which is not a target mark. -/
def base (c : FiniteChartCode) (R : ℕ → Finset ℕ) (H : S12.Address → List Op) :
    S12.CoordinateKey → ℤ
  | .outer r => if ∃ i q, (reqs c)[i]? = some q ∧ q.isChunk = true ∧
      chunkRank (reqs c) i = r ∧ ∀ i' ∈ R i, i ≤ i' then 2 else 0
  | .bridge _ => 2
  | .freshMark _ _ => 0
  | .sweepLeft r => (sweepChange c H r).1
  | .sweepRight r => (sweepChange c H r).2

section point
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks} {H : S12.Address → List Op} {y : IntVec c.key.schema.first.length}

/-- y has the prescribed values except possibly at the target marks. -/
def Based (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (H : S12.Address → List Op) (y : IntVec c.key.schema.first.length) : Prop :=
  ∀ i : Fin c.key.schema.first.length, (∀ b n, c.key.schema.first[i] ≠ .freshMark b (n+1)) →
    y i = base c (ringOf p c z) H c.key.schema.first[i]

theorem Based.val (hy : Based p c z H y) {i r} (h : (reqs c)[i]? = some r) {k}
    (hk : k ∈ requestCoordinates (reqs c) i r) (hn : ∀ b n, k ≠ .freshMark b n) :
    val c y k = base c (ringOf p c z) H k := by
  have hm := key_mem h hk hn
  have hi := List.idxOf_lt_length_iff.mpr hm
  have he : c.key.schema.first[(⟨_, hi⟩ : Fin c.key.schema.first.length)] = k :=
    List.getElem_idxOf hi
  unfold P881.val
  rw [dite_eq_left hm]
  refine (hy ⟨_, hi⟩ fun b n h' => hn b _ (he.symm.trans h')).trans ?_
  rw [he]

theorem Based.outerTotal (hy : Based p c z H y) {i r} (h : (reqs c)[i]? = some r)
    (hr : r.isChunk = true) : outerTotal c (ringOf p c z) y i = 2 := by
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

theorem Based.size (hy : Based p c z H y) {k : Source} (hk : k.Valid c) :
    k.size c (ringOf p c z) y 0 = 2 := by
  cases k with
  | bridge i =>
    obtain ⟨a, ε, h⟩ := hk
    exact hy.val h (by simp [requestCoordinates]) (by simp)
  | outer i =>
    obtain ⟨r, h, hr⟩ := hk
    exact hy.outerTotal h hr
  | inner i =>
    obtain ⟨r, h, hr⟩ := hk
    refine Eq.trans ?_ (hy.outerTotal h hr)
    simp only [Source.size, innerTotal, P881.outerTotal]
    refine Finset.sum_congr rfl fun i' _ => ?_
    have : disc c 0 (chunkRank (reqs c) i') = 0 := by unfold disc; split <;> rfl
    rw [this, add_zero]

/-- Along the history of an active caller the prescribed states are reached. -/
theorem Based.run (hy : Based p c z H y) {a : S12.Address} (hw : Walk p c z a (H a))
    (n : ℕ) : n ≤ (H a).length → run c (ringOf p c z) y (H a) (0,0) n = virt (H a) n := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro hn
    obtain ⟨o, ho⟩ : ∃ o, (H a)[n]? = some o := ⟨_, List.getElem?_eq_getElem hn⟩
    have hb := hw.belongs o (List.mem_of_getElem? ho)
    simp only [P881.run, ho, ih (Nat.le_of_succ_le hn)]
    have hj : o.isJump → virt (H a) n = (1,0) := by
      intro hj
      obtain ⟨m, i, rfl, hm⟩ := hw.spaced n o ho hj
      simp only [virt, hm]
      exact ite_eq_left ⟨o, ho, hj⟩
    cases o with
    | sweep i =>
      obtain ⟨t, u, hi⟩ := hb
      have hs : sweepChange c H (sweepRank (reqs c) i) =
          ((virt (H a) (n+1)).1 - (virt (H a) n).1, (virt (H a) (n+1)).2 - (virt (H a) n).2) := by
        have h : ∃ q, SweepAt c H (sweepRank (reqs c) i) q := ⟨(a,n), i, t, u, hi, rfl, ho⟩
        obtain ⟨i', t', u', h1, h2, h3⟩ := h.choose_spec
        obtain rfl : i' = i := rank_inj _ _ h1 rfl hi rfl h2
        have ha : h.choose.1 = a := by
          have := Option.some.inj (h1.symm.trans hi)
          injection this
        have hm : h.choose.2 = n := by
          rw [ha] at h3
          exact hw.once _ _ _ _ i' h3 ho (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
        unfold sweepChange
        rw [dite_eq_left h, ha, hm]
      have h1 : P881.val c y (.sweepLeft (sweepRank (reqs c) i)) =
          (sweepChange c H (sweepRank (reqs c) i)).1 :=
        hy.val hi (by simp [requestCoordinates]) (by simp)
      have h2 : P881.val c y (.sweepRight (sweepRank (reqs c) i)) =
          (sweepChange c H (sweepRank (reqs c) i)).2 :=
        hy.val hi (by simp [requestCoordinates]) (by simp)
      simp only [Op.step, h1, h2, hs, add_sub_cancel]
    | bridge i s =>
      obtain ⟨ε, hi⟩ := hb
      have h1 : P881.val c y (.bridge i) = 2 := hy.val hi (by simp [requestCoordinates]) (by simp)
      simp only [Op.step, h1, hj trivial]
      cases s <;> simp only [shift, virt, ho] <;> norm_num
    | ring i s =>
      obtain ⟨r, hi, hr, _, _⟩ := hb
      simp only [Op.step, hy.outerTotal hi hr, hj trivial]
      cases s <;> simp only [shift, virt, ho] <;> norm_num
end point

end CriticalFK.P881
