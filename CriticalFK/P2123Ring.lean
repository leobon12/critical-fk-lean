import CriticalFK.P1800
import CriticalFK.P1681Prob

/-! P2123: the text of a chart says which slices lie on one ring, as soon as one good sample shows the chart. So the outer
length of a designated ring is the sum of the same coordinates in every realization. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P2123
open I01 P865 P873

variable {q : MosaicRequests} {n : S12.Address} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The two cuts of a request, a whole ring from the start to the stop. -/
def beg : MosaicRequest → MosaicTime
  | .chunk _ _ t _ => t
  | _ => .start
def fin : MosaicRequest → MosaicTime
  | .chunk _ _ _ u => u
  | _ => .stop

/-- Marks with different numbers stand at different places, and not at the ends. -/
structure Distinct (m : MosaicMarks) : Prop where
  ne : ∀ (lo hi lo' hi' : ℚ) (k k' : ℕ), lo < hi → lo' < hi' → k ≠ k' → mosaicTime m (.mark lo hi k) ≠ mosaicTime m (.mark lo' hi' k')
  zero : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime m (.mark lo hi k) ≠ 0
  one : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime m (.mark lo hi k) ≠ 1

theorem distinct_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] : ∀ᵐ z ∂μ.prod mosaicMarkLaw, Distinct z.2 := by
  have key : ∀ (lo hi : ℚ) (k : ℕ) (f : MosaicMarks → ℝ), lo < hi → Measurable f →
      (∀ r (u v : Seeds), (∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) → f (u, r) = f (v, r)) →
      ∀ᵐ z ∂μ.prod mosaicMarkLaw, mosaicTime z.2 (.mark lo hi k) ≠ f z.2 := by
    intro lo hi k f h1 h2 h3
    have := P1681.mark_generic μ h1 k (G := fun _ z => - f z.2) (N := fun _ _ => 1) (fun _ => (h2.comp measurable_snd).neg)
      (fun _ => measurable_const) (fun _ _ r u v h => congrArg Neg.neg (h3 r u v h)) (fun _ _ _ _ _ _ => rfl) (E := 1) (η := 1) one_ne_zero one_pos
    filter_upwards [this] with z hz he
    refine hz ⟨?_, .of_forall fun _ => le_rfl⟩
    simp only [he, one_mul, mul_one, neg_add_cancel]
    exact tendsto_const_nhds
  have e1 : ∀ a : ℚ × ℚ × ℚ × ℚ × ℕ × ℕ, ∀ᵐ z ∂μ.prod mosaicMarkLaw, a.1 < a.2.1 → a.2.2.2.2.1 ≠ a.2.2.2.2.2 →
      mosaicTime z.2 (.mark a.1 a.2.1 a.2.2.2.2.1) ≠ mosaicTime z.2 (.mark a.2.2.1 a.2.2.2.1 a.2.2.2.2.2) := by
    rintro ⟨lo, hi, lo', hi', k, k'⟩
    by_cases h : lo < hi
    swap; · exact .of_forall fun _ h' => absurd h' h
    by_cases hk : k = k'
    · exact .of_forall fun _ _ h' => absurd hk h'
    refine (key lo hi k (fun m => mosaicTime m (.mark lo' hi' k')) h (P564.mosaicTime_measurable _) fun r u v huv => ?_).mono fun _ h _ _ => h
    simp only [mosaicTime]
    rw [huv _ (by simpa using fun h => hk h.symm)]
  have e2 : ∀ b : ℝ, ∀ a : ℚ × ℚ × ℕ, ∀ᵐ z ∂μ.prod mosaicMarkLaw, a.1 < a.2.1 → mosaicTime z.2 (.mark a.1 a.2.1 a.2.2) ≠ b := by
    rintro b ⟨lo, hi, k⟩
    by_cases h : lo < hi
    swap; · exact .of_forall fun _ h' => absurd h' h
    exact (key lo hi k (fun _ => b) h measurable_const fun _ _ _ _ => rfl).mono fun _ h _ => h
  filter_upwards [ae_all_iff.2 e1, ae_all_iff.2 (e2 0), ae_all_iff.2 (e2 1)] with z h1 h2 h3
  exact ⟨fun lo hi lo' hi' k k' a _ b => h1 (lo, hi, lo', hi', k, k') a b, fun lo hi k => h2 (lo, hi, k), fun lo hi k => h3 (lo, hi, k)⟩

theorem cuts_eq (r : MosaicRequest) (hr : isRing r = true) : P1514.cuts m r = (mosaicTime m (beg r), mosaicTime m (fin r)) := by
  cases r <;> first | rfl | cases hr

theorem times_ok {i r} (hr : isRing r = true) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    (beg r).Interior m ∧ (fin r).Interior m ∧ (beg r).isJumpCut = false ∧ (fin r).isJumpCut = false := by
  cases r with
  | face => exact ⟨trivial, trivial, rfl, rfl⟩
  | chunk a ε t u =>
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1⟩
  | _ => cases hr

theorem mark_mem {r : MosaicRequest} (hr : isRing r = true) {t : MosaicTime} {lo hi : ℚ} {k : ℕ} (h : t = beg r ∨ t = fin r) (ht : t = .mark lo hi k) :
    ∃ ε t' u', r = .chunk r.address ε t' u' ∧ MosaicTime.mark lo hi k ∈ [t', u'] := by
  subst ht
  cases r with
  | face => rcases h with h | h <;> cases h
  | chunk a ε t u => exact ⟨ε, t, u, rfl, by rcases h with h | h <;> simp [h, beg, fin]⟩
  | _ => cases hr

/-- Two cuts at one place are one cut. -/
theorem same_time (hD : Distinct m) (hm : MarksSeparate q m) {i j : ℕ} {r r' : MosaicRequest} (hi : q[i]? = some r) (hj : q[j]? = some r')
    (hr : isRing r = true) (hr' : isRing r' = true) {t u : MosaicTime} (ht : t = beg r ∨ t = fin r) (hu : u = beg r' ∨ u = fin r')
    (t1 : t.Interior m) (u1 : u.Interior m) (t2 : t.isJumpCut = false) (u2 : u.isJumpCut = false) (h : mosaicTime m t = mosaicTime m u) : t = u := by
  cases t with
  | mark lo hh k =>
    cases u with
    | mark lo' hi' k' =>
      by_cases hk : k = k'
      · subst hk
        obtain ⟨ε, a, b, e1, e2⟩ := mark_mem hr ht rfl
        obtain ⟨ε', a', b', e1', e2'⟩ := mark_mem hr' hu rfl
        obtain ⟨rfl, rfl, -⟩ := hm i j _ _ hi hj lo hh lo' hi' k (by rw [e1]; exact e2) (by rw [e1']; exact e2')
        rfl
      · exact absurd h (hD.ne _ _ _ _ _ _ t1.2.1 u1.2.1 hk)
    | start => exact absurd h (hD.zero _ _ _ t1.2.1)
    | stop => exact absurd h (hD.one _ _ _ t1.2.1)
    | _ => cases u2
  | start =>
    cases u with
    | mark lo' hi' k' => exact absurd h.symm (hD.zero _ _ _ u1.2.1)
    | start => rfl
    | stop => simp [mosaicTime] at h
    | _ => cases u2
  | stop =>
    cases u with
    | mark lo' hi' k' => exact absurd h.symm (hD.one _ _ _ u1.2.1)
    | start => simp [mosaicTime] at h
    | stop => rfl
    | _ => cases u2
  | _ => cases t2

/-- The slices at the step of slice i0. -/
def ringOf (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (n : S12.Address) (i0 : ℕ) : Finset ℕ :=
  (rings q n).filter fun i => firstAt x P m q i = firstAt x P m q i0

/-- Slices of K have their neighbours in K, by the text. -/
structure Closed (q : MosaicRequests) (n : S12.Address) (K : Finset ℕ) : Prop where
  prev : ∀ i ∈ K, ∀ r, q[i]? = some r → beg r = .start ∨ ∃ j ∈ K, ∃ r', q[j]? = some r' ∧ isRing r' = true ∧ r'.address = n ∧ fin r' = beg r
  next : ∀ i ∈ K, ∀ r, q[i]? = some r → fin r = .stop ∨ ∃ j ∈ K, ∃ r', q[j]? = some r' ∧ isRing r' = true ∧ r'.address = n ∧ beg r' = fin r

/-- What is read of a slice of a ring with N outer sides. -/
theorem slice_read (A : Adm x P q m) {i0 : ℕ} {e side runs} (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs)
    {i} (hi : i ∈ ringOf x P m q n i0) : ∃ r, q[i]? = some r ∧ isRing r = true ∧ r.address = n ∧
      (readMosaicPiece x P q m i r).first = firstAt x P m q i0 ∧
      (readMosaicPiece x P q m i r).outerStart = ⌊(runs.length : ℝ) * mosaicTime m (beg r)⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStop = ⌊(runs.length : ℝ) * mosaicTime m (fin r)⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStart < (readMosaicPiece x P q m i r).outerStop ∧ (readMosaicPiece x P q m i r).outerStop ≤ runs.length := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
  obtain ⟨r, hr, hg, rfl⟩ := mem_rings.1 h1
  rw [firstAt_eq hr] at h2
  have hv := A.valid i r hr
  obtain ⟨_, e', _, side', runs', -, he', -, -, -, hs', l1, l2, -⟩ := ring_read hg hv
  rw [h2, he] at he'
  obtain rfl := Option.some.inj he'
  rw [hs] at hs'; cases hs'
  obtain ⟨o1, o2⟩ := P1514.ring_outer hg hv (by rw [h2]; exact he) hs
  rw [cuts_eq r hg] at o1 o2
  exact ⟨r, hr, hg, rfl, h2, o1, o2, l1, l2⟩

theorem slice_apart (A : Adm x P q m) {i0 i j r r'} (hi : q[i]? = some r) (hj : q[j]? = some r') (hg : isRing r = true) (hg' : isRing r' = true)
    (ha : r.address = r'.address) (h1 : (readMosaicPiece x P q m i r).first = firstAt x P m q i0) (h2 : (readMosaicPiece x P q m j r').first = firstAt x P m q i0)
    (hne : i ≠ j) : (readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j r').outerStart ∨
      (readMosaicPiece x P q m j r').outerStop ≤ (readMosaicPiece x P q m i r).outerStart :=
  (compete A.toFine hi hg hj ha.symm (Ne.symm hne)).2.2 hg' (h2.trans h1.symm)

/-- **A closed set of slices of one ring is the whole ring.** -/
theorem closed_all (A : Adm x P q m) {i0 : ℕ} {e side runs} (he : (mosaicTrace x n)[firstAt x P m q i0]? = some e) (hs : e.step = .face side runs)
    {K : Finset ℕ} (hK : K ⊆ ringOf x P m q n i0) (hne : K.Nonempty) (hC : Closed q n K) : ringOf x P m q n i0 ⊆ K := by
  have cover : ∀ o < runs.length, ∃ i ∈ K, ∃ r, q[i]? = some r ∧ isRing r = true ∧ r.address = n ∧ (readMosaicPiece x P q m i r).first = firstAt x P m q i0 ∧
      (readMosaicPiece x P q m i r).outerStart ≤ o ∧ o < (readMosaicPiece x P q m i r).outerStop := by
    intro o
    induction o with
    | zero =>
      intro h0
      -- the slice of K with the least start
      obtain ⟨i, hi, hmin⟩ := K.exists_min_image (fun i => ((q[i]?).map fun r => (readMosaicPiece x P q m i r).outerStart).getD 0) hne
      obtain ⟨r, hr, hg, ha, hf, o1, o2, l1, l2⟩ := slice_read A he hs (hK hi)
      rcases hC.prev i hi r hr with h | ⟨j, hj, r', hr', hg', ha', h⟩
      · refine ⟨i, hi, r, hr, hg, ha, hf, ?_, by omega⟩
        rw [o1, h]; simp [mosaicTime]
      · exfalso
        obtain ⟨r'', hr'', -, -, -, o1', o2', l1', -⟩ := slice_read A he hs (hK hj)
        cases hr'.symm.trans hr''
        have := hmin j hj
        simp only [hr, hr', Option.map_some, Option.getD_some] at this
        rw [h, ← o1] at o2'
        omega
    | succ o ih =>
      intro ho
      obtain ⟨i, hi, r, hr, hg, ha, hf, c1, c2⟩ := ih (by omega)
      by_cases hlt : o + 1 < (readMosaicPiece x P q m i r).outerStop
      · exact ⟨i, hi, r, hr, hg, ha, hf, by omega, hlt⟩
      obtain ⟨r1, hr1, -, -, -, o1, o2, l1, l2⟩ := slice_read A he hs (hK hi)
      cases hr.symm.trans hr1
      rcases hC.next i hi r hr with h | ⟨j, hj, r', hr', hg', ha', h⟩
      · exfalso
        rw [h] at o2
        simp only [mosaicTime, mul_one, Nat.floor_natCast] at o2
        omega
      · obtain ⟨r'', hr'', -, -, hf', o1', o2', l1', -⟩ := slice_read A he hs (hK hj)
        cases hr'.symm.trans hr''
        rw [h, ← o2] at o1'
        exact ⟨j, hj, r', hr', hg', ha', hf', by omega, by omega⟩
  intro j hj
  obtain ⟨r, hr, hg, ha, hf, -, -, l1, l2⟩ := slice_read A he hs hj
  obtain ⟨i, hi, r', hr', hg', ha', hf', c1, c2⟩ := cover (readMosaicPiece x P q m j r).outerStart (by omega)
  by_cases hij : i = j
  · exact hij ▸ hi
  · exfalso
    rcases slice_apart A hr' hr hg' hg (ha'.trans ha.symm) hf' hf hij with h | h <;> omega

/-- A common mark: one step. -/
theorem link_first (A : Adm x P q m) (hm : MarksSeparate q m) {i j : ℕ} {r r' : MosaicRequest} (hi : q[i]? = some r) (hj : q[j]? = some r')
    (hg : isRing r = true) (hg' : isRing r' = true) (ha : r.address = n) (ha' : r'.address = n) {t : MosaicTime} (ht : t = beg r ∨ t = fin r)
    (ht' : t = beg r' ∨ t = fin r') {lo hh : ℚ} {k : ℕ} (hk : t = .mark lo hh k) : firstAt x P m q i = firstAt x P m q j := by
  obtain ⟨ε, a, b, e1, e2⟩ := mark_mem hg ht hk
  obtain ⟨ε', a', b', e1', e2'⟩ := mark_mem hg' ht' hk
  rw [ha] at e1; rw [ha'] at e1'
  subst e1; subst e1'
  have h3 := (hm i j _ _ hi hj lo hh lo hh k e2 e2').2.2
  simp only [markAxis, Prod.mk.injEq, true_and] at h3
  obtain ⟨rfl, h4⟩ := h3
  exact (P1800.chunk_same hi hj h4).1

/-- At a good sample the slices of one ring are closed under neighbours. -/
theorem good_closed (A : Adm x P q m) (S : P1514.Sit x P q m) (hD : Distinct m) (hm : MarksSeparate q m) {i0 : ℕ} (h0 : i0 ∈ rings q n) :
    Closed q n (ringOf x P m q n i0) ∧ ∀ i ∈ ringOf x P m q n i0, ∀ r, q[i]? = some r → (beg r = .start ∨ ∃ lo hi k, beg r = .mark lo hi k) ∧
      (fin r = .stop ∨ ∃ lo hi k, fin r = .mark lo hi k) := by
  obtain ⟨r0, hr0, hg0, ha0⟩ := mem_rings.1 h0
  obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, l0, l0', -⟩ := ring_read hg0 (A.valid i0 r0 hr0)
  rw [ha0, ← firstAt_eq hr0] at he
  have hsp : P1514.Spread m q runs.length := S.ring i0 r0 hr0 hg0 e side runs (by rw [ha0]; exact he) hs
  have c0 : P1514.Cut m q 0 := .inl rfl
  have c1 : P1514.Cut m q 1 := .inr (.inl rfl)
  have cut : ∀ {i r}, q[i]? = some r → isRing r = true → P1514.Cut m q (mosaicTime m (beg r)) ∧ P1514.Cut m q (mosaicTime m (fin r)) := fun hi hg => by
    have := P1514.cuts_cut (m := m) hi
    rwa [cuts_eq _ hg] at this
  have inj : ∀ {θ θ'}, P1514.Cut m q θ → P1514.Cut m q θ' → 0 ≤ θ → 0 ≤ θ' → ⌊(runs.length : ℝ) * θ⌋₊ = ⌊(runs.length : ℝ) * θ'⌋₊ → θ = θ' := by
    intro θ θ' h1 h2 h3 h4 h5
    rcases lt_trichotomy θ θ' with h | h | h
    · have := hsp θ θ' h1 h2 h3 h; omega
    · exact h
    · have := hsp θ' θ h2 h1 h4 h; omega
  have nn : ∀ {t : MosaicTime}, t.Interior m → 0 ≤ mosaicTime m t := fun {t} h => by
    cases t with
    | mark lo hi k => exact h.1.trans h.2.2.1.le
    | stop => exact zero_le_one
    | _ => exact le_rfl
  have shape : ∀ i ∈ ringOf x P m q n i0, ∀ r, q[i]? = some r → (beg r = .start ∨ ∃ lo hi k, beg r = .mark lo hi k) ∧
      (fin r = .stop ∨ ∃ lo hi k, fin r = .mark lo hi k) := by
    intro i hi r hr
    obtain ⟨r1, hr1, hg, ha, hf, o1, o2, l1, l2⟩ := slice_read A he hs hi
    cases hr.symm.trans hr1
    obtain ⟨t1, t2, t3, t4⟩ := times_ok hg (A.valid i r hr)
    constructor
    · cases h : beg r with
      | mark lo hi k => exact .inr ⟨_, _, _, rfl⟩
      | start => exact .inl rfl
      | stop => rw [h] at o1; simp only [mosaicTime, mul_one, Nat.floor_natCast] at o1; omega
      | _ => rw [h] at t3; cases t3
    · cases h : fin r with
      | mark lo hi k => exact .inr ⟨_, _, _, rfl⟩
      | start => rw [h] at o2; simp only [mosaicTime, mul_zero, Nat.floor_zero] at o2; omega
      | stop => exact .inl rfl
      | _ => rw [h] at t4; cases t4
  refine ⟨⟨fun i hi r hr => ?_, fun i hi r hr => ?_⟩, shape⟩
  all_goals
    obtain ⟨r1, hr1, hg, ha, hf, o1, o2, l1, l2⟩ := slice_read A he hs hi
    cases hr.symm.trans hr1
    obtain ⟨t1, t2, t3, t4⟩ := times_ok hg (A.valid i r hr)
  · by_cases hz : (readMosaicPiece x P q m i r).outerStart = 0
    · left
      have h1 : mosaicTime m (beg r) = 0 := inj (cut hr hg).1 c0 (nn t1) le_rfl (by rw [← o1, hz]; simp)
      rcases (shape i hi r hr).1 with h | ⟨lo, hi', k, h⟩
      · exact h
      · rw [h] at h1 t1; exact absurd h1 (hD.zero _ _ _ t1.2.1)
    · right
      obtain ⟨j, r', hr', hg', ha', hf', c1', c2'⟩ := ring_full A h0 he hs (o := (readMosaicPiece x P q m i r).outerStart - 1) (by omega)
      have hj : j ∈ ringOf x P m q n i0 := Finset.mem_filter.2 ⟨mem_rings.2 ⟨r', hr', hg', ha'⟩, hf'⟩
      obtain ⟨r2, hr2, -, -, hf2, o1', o2', -, -⟩ := slice_read A he hs hj
      cases hr'.symm.trans hr2
      have hij : i ≠ j := by rintro rfl; cases hr.symm.trans hr'; omega
      have e1 : (readMosaicPiece x P q m j r').outerStop = (readMosaicPiece x P q m i r).outerStart := by
        rcases slice_apart A hr hr' hg hg' (ha.trans ha'.symm) hf hf2 hij with h | h <;> omega
      obtain ⟨u1, u2, u3, u4⟩ := times_ok hg' (A.valid j r' hr')
      exact ⟨j, hj, r', hr', hg', ha', same_time hD hm hr' hr hg' hg (.inr rfl) (.inl rfl) u2 t1 u4 t3
        (inj (cut hr' hg').2 (cut hr hg).1 (nn u2) (nn t1) (by rw [← o2', ← o1, e1]))⟩
  · by_cases hz : (readMosaicPiece x P q m i r).outerStop = runs.length
    · left
      have h1 : mosaicTime m (fin r) = 1 := inj (cut hr hg).2 c1 (nn t2) zero_le_one (by rw [← o2, hz]; simp)
      rcases (shape i hi r hr).2 with h | ⟨lo, hi', k, h⟩
      · exact h
      · rw [h] at h1 t2; exact absurd h1 (hD.one _ _ _ t2.2.1)
    · right
      obtain ⟨j, r', hr', hg', ha', hf', c1', c2'⟩ := ring_full A h0 he hs (o := (readMosaicPiece x P q m i r).outerStop) (by omega)
      have hj : j ∈ ringOf x P m q n i0 := Finset.mem_filter.2 ⟨mem_rings.2 ⟨r', hr', hg', ha'⟩, hf'⟩
      obtain ⟨r2, hr2, -, -, hf2, o1', o2', -, -⟩ := slice_read A he hs hj
      cases hr'.symm.trans hr2
      have hij : i ≠ j := by rintro rfl; cases hr.symm.trans hr'; omega
      have e1 : (readMosaicPiece x P q m j r').outerStart = (readMosaicPiece x P q m i r).outerStop := by
        rcases slice_apart A hr hr' hg hg' (ha.trans ha'.symm) hf hf2 hij with h | h <;> omega
      obtain ⟨u1, u2, u3, u4⟩ := times_ok hg' (A.valid j r' hr')
      exact ⟨j, hj, r', hr', hg', ha', same_time hD hm hr' hr hg' hg (.inl rfl) (.inr rfl) u1 t2 u3 t4
        (inj (cut hr' hg').1 (cut hr hg).2 (nn u1) (nn t2) (by rw [← o1', ← o2, e1]))⟩

/-- **The text fixes the slices of a ring.** -/
theorem ring_code {x₀ : PalmSample} {P₀ : ℝ} {m₀ : MosaicMarks} (A₀ : Adm x₀ P₀ q m₀) (S : P1514.Sit x₀ P₀ q m₀) (hD : Distinct m₀)
    (hm₀ : MarksSeparate q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {i0 : ℕ} (h0 : i0 ∈ rings q n) :
    ringOf x P m q n i0 = ringOf x₀ P₀ m₀ q n i0 := by
  obtain ⟨hC, hshape⟩ := good_closed A₀ S hD hm₀ h0
  obtain ⟨r0, hr0, hg0, ha0⟩ := mem_rings.1 h0
  have ev : ∀ {x P m}, Adm x P q m → ∃ e side runs, (mosaicTrace x n)[firstAt x P m q i0]? = some e ∧ e.step = .face side runs := fun {x P m} A => by
    obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, -⟩ := ring_read hg0 (A.valid i0 r0 hr0)
    rw [ha0, ← firstAt_eq hr0] at he
    exact ⟨e, side, runs, he, hs⟩
  let K := ringOf x₀ P₀ m₀ q n i0 ∩ ringOf x P m q n i0
  have self : ∀ {x P m}, i0 ∈ ringOf x P m q n i0 := Finset.mem_filter.2 ⟨h0, rfl⟩
  have hK : Closed q n K := by
    refine ⟨fun i hi r hr => ?_, fun i hi r hr => ?_⟩
    all_goals
      obtain ⟨i1, i2⟩ := Finset.mem_inter.1 hi
      obtain ⟨i3, i4⟩ := Finset.mem_filter.1 i2
      obtain ⟨r1, hr1, hg, ha⟩ := mem_rings.1 i3
      cases hr.symm.trans hr1
    · rcases (hshape i i1 r hr).1 with h | ⟨lo, hi', k, h⟩
      · exact .inl h
      rcases hC.prev i i1 r hr with h' | ⟨j, hj, r', hr', hg', ha', h'⟩
      · exact .inl h'
      refine .inr ⟨j, Finset.mem_inter.2 ⟨hj, Finset.mem_filter.2 ⟨mem_rings.2 ⟨r', hr', hg', ha'⟩, ?_⟩⟩, r', hr', hg', ha', h'⟩
      rw [← i4]
      exact link_first A hm hr' hr hg' hg ha' ha (.inr rfl) (.inl h') (h'.trans h)
    · rcases (hshape i i1 r hr).2 with h | ⟨lo, hi', k, h⟩
      · exact .inl h
      rcases hC.next i i1 r hr with h' | ⟨j, hj, r', hr', hg', ha', h'⟩
      · exact .inl h'
      refine .inr ⟨j, Finset.mem_inter.2 ⟨hj, Finset.mem_filter.2 ⟨mem_rings.2 ⟨r', hr', hg', ha'⟩, ?_⟩⟩, r', hr', hg', ha', h'⟩
      rw [← i4]
      exact link_first A hm hr' hr hg' hg ha' ha (.inl rfl) (.inr h') (h'.trans h)
  have hne : K.Nonempty := ⟨i0, Finset.mem_inter.2 ⟨self, self⟩⟩
  obtain ⟨e, side, runs, he, hs⟩ := ev A
  obtain ⟨e', side', runs', he', hs'⟩ := ev A₀
  exact Finset.Subset.antisymm ((closed_all A he hs Finset.inter_subset_right hne hK).trans Finset.inter_subset_left)
    ((closed_all A₀ he' hs' Finset.inter_subset_left hne hK).trans Finset.inter_subset_right)

end CriticalFK.P2123
#print axioms CriticalFK.P2123.ring_code
#print axioms CriticalFK.P2123.distinct_ae
