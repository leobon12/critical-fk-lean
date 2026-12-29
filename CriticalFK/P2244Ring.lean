import CriticalFK.P2244Order

/-! P2244: **which slice of a ring comes next is read from the text**, for designated rings and for the central ring (`Good.joined_iff`). Normality of the code is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2244
open S08 I01 S03 P873 P872 P865 P1514

variable {x x₀ : PalmSample} {P P₀ : ℝ} {q : MosaicRequests} {m m₀ : MosaicMarks}

/-- The two cuts of a slice, also of the central ring. -/
def bg : MosaicRequest → MosaicTime
  | .chunk _ _ t _ | .central t _ => t
  | _ => .start
def fn : MosaicRequest → MosaicTime
  | .chunk _ _ _ u | .central _ u => u
  | _ => .stop

theorem cut_ring {r : MosaicRequest} (h : isRing r = true) : bg r = P2123.beg r ∧ fn r = P2123.fin r := by
  cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

/-- Slices of one ring with N outer sides. -/
structure Cyc (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (K : Finset ℕ) (N : ℕ) : Prop where
  read : ∀ (i : ℕ) (r : MosaicRequest), i ∈ K → q[i]? = some r → (readMosaicPiece x P q m i r).outerStart = ⌊(N : ℝ) * mosaicTime m (bg r)⌋₊ ∧
    (readMosaicPiece x P q m i r).outerStop = ⌊(N : ℝ) * mosaicTime m (fn r)⌋₊ ∧
    (readMosaicPiece x P q m i r).outerStart < (readMosaicPiece x P q m i r).outerStop ∧ (readMosaicPiece x P q m i r).outerStop ≤ N
  apart : ∀ (i : ℕ) (r : MosaicRequest) (j : ℕ) (s : MosaicRequest), i ∈ K → j ∈ K → q[i]? = some r → q[j]? = some s → i ≠ j →
    (readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j s).outerStart ∨ (readMosaicPiece x P q m j s).outerStop ≤ (readMosaicPiece x P q m i r).outerStart

/-- Slices of K have their neighbours in K, by the text. -/
structure Shut (q : MosaicRequests) (K : Finset ℕ) : Prop where
  prev : ∀ i ∈ K, ∀ r, q[i]? = some r → bg r = .start ∨ ∃ j ∈ K, ∃ r', q[j]? = some r' ∧ fn r' = bg r
  next : ∀ i ∈ K, ∀ r, q[i]? = some r → fn r = .stop ∨ ∃ j ∈ K, ∃ r', q[j]? = some r' ∧ bg r' = fn r

/-- The slice s begins where the slice r ends, by the text. -/
def Follow (r s : MosaicRequest) : Prop := fn r = bg s ∨ (fn r = .stop ∧ bg s = .start)

theorem Cyc.follow {K : Finset ℕ} {N : ℕ} (C : Cyc x P q m K N) (T : Shut q K) {i j : ℕ} {r s : MosaicRequest} (hi : i ∈ K) (hj : j ∈ K) (hr : q[i]? = some r) (hs : q[j]? = some s) :
    ((readMosaicPiece x P q m i r).outerStop = (readMosaicPiece x P q m j s).outerStart ∨
      ((readMosaicPiece x P q m i r).outerStop = N ∧ (readMosaicPiece x P q m j s).outerStart = 0)) ↔ Follow r s := by
  obtain ⟨a1, a2, a3, a4⟩ := C.read i r hi hr
  obtain ⟨b1, b2, b3, b4⟩ := C.read j s hj hs
  constructor
  · rintro (h | ⟨h, h'⟩)
    · rcases T.next i hi r hr with k | ⟨l, hl, t, ht, k⟩
      · exfalso
        rw [k] at a2
        simp only [mosaicTime, mul_one, Nat.floor_natCast] at a2
        omega
      · obtain ⟨c1, c2, c3, c4⟩ := C.read l t hl ht
        rw [k, ← a2] at c1
        by_cases hne : l = j
        · subst hne
          rw [Option.some.inj (hs.symm.trans ht)]
          exact .inl k.symm
        · exfalso
          rcases C.apart l t j s hl hj ht hs hne with h1 | h1 <;> omega
    · right
      constructor
      · refine (T.next i hi r hr).resolve_right ?_
        rintro ⟨l, hl, t, ht, k⟩
        obtain ⟨c1, c2, c3, c4⟩ := C.read l t hl ht
        rw [k, ← a2] at c1
        omega
      · refine (T.prev j hj s hs).resolve_right ?_
        rintro ⟨l, hl, t, ht, k⟩
        obtain ⟨c1, c2, c3, c4⟩ := C.read l t hl ht
        rw [k, ← b1] at c2
        omega
  · rintro (h | ⟨h, h'⟩)
    · left; rw [a2, b1, h]
    · right
      rw [a2, b1, h, h']
      simp [mosaicTime]

/-! ### Designated rings -/

/-- The slices of a designated ring at any realization. -/
theorem Good.cyc_ring (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : isRing r = true) :
    ∃ N, Cyc x P q m (P2123.ringOf x₀ P₀ m₀ q r.address i) N ∧ (readMosaicPiece x P q m i r).panel.outer = N := by
  have h0 : i ∈ rings q r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  rw [← P2123.ring_code G.adm G.sit G.distinct G.marks A hm h0]
  have hv := A.valid i r hi
  obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, -⟩ := ring_read hr hv
  have he' := he
  rw [← firstAt_eq hi] at he'
  refine ⟨runs.length, ⟨fun j s hj hs' => ?_, fun j s l t hj hl hs' ht hne => ?_⟩, ?_⟩
  · obtain ⟨s', e1, e2, -, -, o1, o2, o3, o4⟩ := P2123.slice_read A he' hs hj
    obtain rfl := Option.some.inj (hs'.symm.trans e1)
    rw [(cut_ring e2).1, (cut_ring e2).2]
    exact ⟨o1, o2, o3, o4⟩
  · obtain ⟨s', e1, e2, e3, e4, -⟩ := P2123.slice_read A he' hs hj
    obtain rfl := Option.some.inj (hs'.symm.trans e1)
    obtain ⟨t', f1, f2, f3, f4, -⟩ := P2123.slice_read A he' hs hl
    obtain rfl := Option.some.inj (ht.symm.trans f1)
    exact P2123.slice_apart A hs' ht e2 f2 (e3.trans f3.symm) e4 f4 hne
  · obtain ⟨n, κ, hf, ha⟩ : ∃ n κ, P1481.FaceLike r n κ ∧ r.address = n := by
      cases r with
      | face a κ => exact ⟨a, κ, .inl rfl, rfl⟩
      | chunk a κ t u => exact ⟨a, κ, .inr ⟨t, u, rfl⟩, rfl⟩
      | _ => cases hr
    obtain ⟨-, -, -, k, z, e1, s1, runs1, a1, -, a3, a4, a5, a6, -⟩ := P1481.face_read hf hv
    have hl : (readMosaicPiece x P q m i r).first = k := by
      have hj : mosaicJump x n P κ true (m.2[i]?.getD 0) = some (k, e1) := by simp [mosaicJump, a1, a3]
      rcases hf with rfl | ⟨t, u, rfl⟩ <;> simp [readMosaicPiece, MosaicRequest.address, hj]
    rw [hl, ha, a3] at he
    cases he
    rw [a4] at hs; cases hs
    rw [a6, a5]

theorem Good.shut_ring (G : Good x₀ P₀ q m₀) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : isRing r = true) : Shut q (P2123.ringOf x₀ P₀ m₀ q r.address i) := by
  have C := (P2123.good_closed G.adm G.sit G.distinct G.marks (mem_rings.2 ⟨r, hi, hr, rfl⟩ : i ∈ rings q r.address)).1
  have ring : ∀ j ∈ P2123.ringOf x₀ P₀ m₀ q r.address i, ∀ s, q[j]? = some s → isRing s = true := by
    intro j hj s hs
    obtain ⟨s', h1, h2, -⟩ := mem_rings.1 (Finset.mem_filter.1 hj).1
    rwa [Option.some.inj (hs.symm.trans h1)]
  refine ⟨fun j hj s hs => ?_, fun j hj s hs => ?_⟩
  · rw [(cut_ring (ring j hj s hs)).1]
    refine (C.prev j hj s hs).imp_right ?_
    rintro ⟨l, hl, t, h1, h2, -, h3⟩
    exact ⟨l, hl, t, h1, by rw [(cut_ring h2).2]; exact h3⟩
  · rw [(cut_ring (ring j hj s hs)).2]
    refine (C.next j hj s hs).imp_right ?_
    rintro ⟨l, hl, t, h1, h2, -, h3⟩
    exact ⟨l, hl, t, h1, by rw [(cut_ring h2).1]; exact h3⟩

/-! ### The central ring -/

theorem central_facts (A : Fine x P q m) {i : ℕ} {t u : MosaicTime} (hi : q[i]? = some (.central t u)) :
    (t.Interior m ∧ u.Interior m ∧ t.isJumpCut = false ∧ u.isJumpCut = false) ∧ (∃ pair, embeddedCut (markedLoop x) = some pair) ∧
      (readMosaicPiece x P q m i (.central t u)).outerStart < (readMosaicPiece x P q m i (.central t u)).outerStop ∧
      (readMosaicPiece x P q m i (.central t u)).outerStop ≤ palmBlue x := by
  have hv := A.valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨d, hd⟩ := P1117.caller_of_state (show mosaicState x [] 0 = some z from hz)
  have h := hv.2.2.2
  rw [request_eq] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, cut_of hd, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem cyc_central (A : Adm x P q m) : Cyc x P q m (centrals q) (palmBlue x) := by
  refine ⟨fun i r hi hr => ?_, fun i r j s hi hj hr hs hne => ?_⟩
  · obtain ⟨t, u, h⟩ := mem_centrals.1 hi
    obtain rfl := Option.some.inj (h.symm.trans hr)
    obtain ⟨-, -, h1, h2⟩ := central_facts A.toFine hr
    exact ⟨rfl, rfl, h1, h2⟩
  · obtain ⟨t, u, h⟩ := mem_centrals.1 hi
    obtain rfl := Option.some.inj (h.symm.trans hr)
    obtain ⟨t', u', h'⟩ := mem_centrals.1 hj
    obtain rfl := Option.some.inj (h'.symm.trans hs)
    exact A.separate i _ j _ hr hs hne

/-- Two cuts of the text at one place are one cut. -/
theorem Good.same_cut (G : Good x₀ P₀ q m₀) {i j : ℕ} {r s : MosaicRequest} (hi : q[i]? = some r) (hj : q[j]? = some s) {t u : MosaicTime} (ht : t ∈ r.times) (hu : u ∈ s.times)
    (t1 : t.Interior m₀) (u1 : u.Interior m₀) (t2 : t.isJumpCut = false) (u2 : u.isJumpCut = false) (h : mosaicTime m₀ t = mosaicTime m₀ u) : t = u := by
  cases t with
  | mark lo hh k =>
    cases u with
    | mark lo' hi' k' =>
      obtain rfl : k = k' := by
        by_contra hk
        exact G.distinct.ne _ _ _ _ _ _ t1.2.1 u1.2.1 hk h
      obtain ⟨rfl, rfl, -⟩ := G.marks i j _ _ hi hj lo hh lo' hi' k ht hu
      rfl
    | start => exact absurd h (G.distinct.zero _ _ _ t1.2.1)
    | stop => exact absurd h (G.distinct.one _ _ _ t1.2.1)
    | _ => cases u2
  | start =>
    cases u with
    | mark lo' hi' k' => exact absurd h.symm (G.distinct.zero _ _ _ u1.2.1)
    | start => rfl
    | stop => simp [mosaicTime] at h
    | _ => cases u2
  | stop =>
    cases u with
    | mark lo' hi' k' => exact absurd h.symm (G.distinct.one _ _ _ u1.2.1)
    | start => simp [mosaicTime] at h
    | stop => rfl
    | _ => cases u2
  | _ => cases t2

/-- At a good stage the central slices are closed under neighbours. -/
theorem Good.shut_central (G : Good x₀ P₀ q m₀) : Shut q (centrals q) := by
  have A := G.adm
  have C := cyc_central A
  have nn : ∀ {t : MosaicTime}, t.Interior m₀ → 0 ≤ mosaicTime m₀ t := fun {t} h => by
    cases t with
    | mark lo hi k => exact h.1.trans h.2.2.1.le
    | stop => exact zero_le_one
    | _ => exact le_rfl
  have inj : ∀ {θ θ'}, Cut m₀ q θ → Cut m₀ q θ' → 0 ≤ θ → 0 ≤ θ' → ⌊(palmBlue x₀ : ℝ) * θ⌋₊ = ⌊(palmBlue x₀ : ℝ) * θ'⌋₊ → θ = θ' := by
    intro θ θ' h1 h2 h3 h4 h5
    rcases lt_trichotomy θ θ' with h | h | h
    · have := G.sit.blue θ θ' h1 h2 h3 h; omega
    · exact h
    · have := G.sit.blue θ' θ h2 h1 h4 h; omega
  have cut : ∀ {i : ℕ} {t u v : MosaicTime}, q[i]? = some (.central t u) → v ∈ [t, u] → Cut m₀ q (mosaicTime m₀ v) := fun hi hv =>
    .inr (.inr ⟨_, List.mem_of_getElem? hi, _, hv, rfl⟩)
  have cover : ∀ {i : ℕ} {t u : MosaicTime}, q[i]? = some (.central t u) → ∀ o < palmBlue x₀, ∃ (j : ℕ) (t' u' : MosaicTime), q[j]? = some (.central t' u') ∧
      (readMosaicPiece x₀ P₀ q m₀ j (.central t' u')).outerStart ≤ o ∧ o < (readMosaicPiece x₀ P₀ q m₀ j (.central t' u')).outerStop := by
    intro i t u hi o ho
    obtain ⟨-, ⟨pair, hp⟩, -⟩ := central_facts A.toFine hi
    obtain ⟨k, rfl⟩ := (central_panel hp).2.2.1 o ho
    obtain ⟨j, hj, h⟩ := central_full A hp k
    obtain ⟨t', u', hj⟩ := mem_centrals.1 hj
    rw [span_eq hj] at h
    exact ⟨j, t', u', hj, Finset.mem_Ico.1 h⟩
  refine ⟨fun i hi r hr => ?_, fun i hi r hr => ?_⟩
  all_goals
    obtain ⟨t, u, h⟩ := mem_centrals.1 hi
    obtain rfl := Option.some.inj (h.symm.trans hr)
    obtain ⟨⟨t1, u1, t2, u2⟩, -, l1, l2⟩ := central_facts A.toFine hr
    obtain ⟨o1, o2, -⟩ := C.read i _ hi hr
    simp only [bg, fn] at o1 o2 ⊢
  · by_cases hz : (readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStart = 0
    · left
      have h1 : mosaicTime m₀ t = 0 := inj (cut hr (by simp)) (.inl rfl) (nn t1) le_rfl (by rw [← o1, hz]; simp)
      cases t with
      | start => rfl
      | mark lo hh k => exact absurd h1 (G.distinct.zero _ _ _ t1.2.1)
      | stop => simp [mosaicTime] at h1
      | _ => cases t2
    · right
      obtain ⟨j, t', u', hj, c1, c2⟩ := cover hr ((readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStart - 1) (by omega)
      have hjm := mem_centrals.2 ⟨t', u', hj⟩
      have hij : i ≠ j := by rintro rfl; cases hr.symm.trans hj; omega
      obtain ⟨⟨t1', u1', t2', u2'⟩, -⟩ := central_facts A.toFine hj
      obtain ⟨o1', o2', -⟩ := C.read j _ hjm hj
      simp only [bg, fn] at o1' o2'
      have e1 : (readMosaicPiece x₀ P₀ q m₀ j (.central t' u')).outerStop = (readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStart := by
        rcases C.apart i _ j _ hi hjm hr hj hij with h | h <;> omega
      exact ⟨j, hjm, _, hj, G.same_cut hj hr (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times]) u1' t1 u2' t2
        (inj (cut hj (by simp)) (cut hr (by simp)) (nn u1') (nn t1) (by rw [← o2', ← o1, e1]))⟩
  · by_cases hz : (readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStop = palmBlue x₀
    · left
      have h1 : mosaicTime m₀ u = 1 := inj (cut hr (by simp)) (.inr (.inl rfl)) (nn u1) zero_le_one (by rw [← o2, hz]; simp)
      cases u with
      | stop => rfl
      | mark lo hh k => exact absurd h1 (G.distinct.one _ _ _ u1.2.1)
      | start => simp [mosaicTime] at h1
      | _ => cases u2
    · right
      obtain ⟨j, t', u', hj, c1, c2⟩ := cover hr ((readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStop) (by omega)
      have hjm := mem_centrals.2 ⟨t', u', hj⟩
      have hij : i ≠ j := by rintro rfl; cases hr.symm.trans hj; omega
      obtain ⟨⟨t1', u1', t2', u2'⟩, -⟩ := central_facts A.toFine hj
      obtain ⟨o1', o2', -⟩ := C.read j _ hjm hj
      simp only [bg, fn] at o1' o2'
      have e1 : (readMosaicPiece x₀ P₀ q m₀ j (.central t' u')).outerStart = (readMosaicPiece x₀ P₀ q m₀ i (.central t u)).outerStop := by
        rcases C.apart i _ j _ hi hjm hr hj hij with h | h <;> omega
      exact ⟨j, hjm, _, hj, G.same_cut hj hr (by simp [MosaicRequest.times]) (by simp [MosaicRequest.times]) t1' u1 t2' u2
        (inj (cut hj (by simp)) (cut hr (by simp)) (nn t1') (nn u1) (by rw [← o1', ← o2, e1]))⟩

/-! ### Both -/

/-- **`Joined` is read from the text.** -/
theorem Good.joined_iff (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {i j : ℕ} {r s : MosaicRequest} (hi : q[i]? = some r) (hj : q[j]? = some s) :
    Wiring.Joined (readMosaicPiece x P q m i r) (readMosaicPiece x P q m j s) ↔
      ((isRing r = true ∧ isRing s = true ∧ r.address = s.address ∧ j ∈ P2123.ringOf x₀ P₀ m₀ q r.address i) ∨ (IsCentral r ∧ IsCentral s)) ∧ Follow r s := by
  have last : ∀ {k : ℕ} {t : MosaicRequest}, q[k]? = some t → isRing t = true → (readMosaicPiece x P q m k t).last = (readMosaicPiece x P q m k t).first + 1 := fun {k t} hk ht => by
    obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := ring_read ht (A.valid k t hk); exact h
  unfold Wiring.Joined
  rw [request_eq, request_eq]
  by_cases hr : isRing r = true
  · obtain ⟨N, C, hN⟩ := G.cyc_ring A hm hi hr
    have h0 : i ∈ rings q r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
    have T := G.shut_ring hi hr
    have hii : i ∈ P2123.ringOf x₀ P₀ m₀ q r.address i := Finset.mem_filter.2 ⟨h0, rfl⟩
    have code := P2123.ring_code G.adm G.sit G.distinct G.marks A hm h0
    rw [hN]
    constructor
    · rintro ⟨-, h2, h3, h4, h5, h6⟩
      have hs : isRing s = true := by
        rcases P1343.isChunk_cases h2 with h | ⟨t, u, rfl⟩
        · exact h
        · exfalso
          have := last hi hr
          have e1 : (readMosaicPiece x P q m j (.central t u)).last = 0 := rfl
          omega
      have hjm : j ∈ P2123.ringOf x₀ P₀ m₀ q r.address i := by
        rw [← code]
        refine Finset.mem_filter.2 ⟨mem_rings.2 ⟨s, hj, hs, h3.symm⟩, ?_⟩
        rw [firstAt_eq hi, firstAt_eq hj]; exact h4.symm
      exact ⟨.inl ⟨hr, hs, h3, hjm⟩, (C.follow T hii hjm hi hj).1 h6⟩
    · rintro ⟨⟨-, hs, h3, hjm⟩ | ⟨⟨t, u, rfl⟩, -⟩, h⟩
      swap; · cases hr
      have hf : (readMosaicPiece x P q m j s).first = (readMosaicPiece x P q m i r).first := by
        have h1 := hjm
        rw [← code] at h1
        have := (Finset.mem_filter.1 h1).2
        rwa [firstAt_eq hi, firstAt_eq hj] at this
      refine ⟨(by cases r <;> first | rfl | cases hr), (by cases s <;> first | rfl | cases hs), h3, hf.symm, ?_, (C.follow T hii hjm hi hj).2 h⟩
      rw [last hi hr, last hj hs, hf]
  by_cases hc : IsCentral r
  · obtain ⟨t, u, rfl⟩ := hc
    have hii := mem_centrals.2 ⟨t, u, hi⟩
    have hN : (readMosaicPiece x P q m i (.central t u)).panel.outer = palmBlue x := by
      obtain ⟨-, ⟨pair, hp⟩, -⟩ := central_facts A.toFine hi
      exact P1867.outer_blue hp
    rw [hN]
    constructor
    · rintro ⟨-, h2, h3, h4, h5, h6⟩
      obtain ⟨t', u', rfl⟩ : IsCentral s := by
        rcases P1343.isChunk_cases h2 with h | h
        · exfalso
          have := last hj h
          have e1 : (readMosaicPiece x P q m i (.central t u)).last = 0 := rfl
          omega
        · exact h
      exact ⟨.inr ⟨⟨_, _, rfl⟩, _, _, rfl⟩, ((cyc_central A).follow G.shut_central hii (mem_centrals.2 ⟨t', u', hj⟩) hi hj).1 h6⟩
    · rintro ⟨⟨h, -⟩ | ⟨-, t', u', rfl⟩, h⟩
      · cases h
      · exact ⟨rfl, rfl, rfl, rfl, rfl, ((cyc_central A).follow G.shut_central hii (mem_centrals.2 ⟨t', u', hj⟩) hi hj).2 h⟩
  · refine iff_of_false (fun h => ?_) (fun h => ?_)
    · rcases P1343.isChunk_cases h.1 with h | h
      · exact hr h
      · exact hc h
    · rcases h.1 with h | h
      · exact hr h.1
      · exact hc h.1

end CriticalFK.P2244
