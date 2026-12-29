import CriticalFK.P1800
import CriticalFK.P1481
import CriticalFK.P1867Central
import CriticalFK.K16Disk

/-! K16: **a normal code has at most one table of links** (`I01.Wiring.tables`): sides, order, neighbours in one ring and births of the pieces are the same at all realizations.
So two codes have the same wiring as soon as ONE realization of each shows the same links and the ports agree (`wiring_of_sample`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.K16
open I01 I01.Wiring P872 P873 P865 P1629 P1800
open P866 (moves firstStep lastStep sliceStart jumpEvent piece Known)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

theorem last_eq {i r} (hi : (P865.reqs c)[i]? = some r) : lastStep c x P m i = (readMosaicPiece x P (P865.reqs c) m i r).last := by
  simp only [lastStep, piece, P865.pieces_get, pieceAt]
  rw [show (mosaicRequests c.key.requests)[i]? = some r from hi]; rfl

/-! ### The older piece -/

/-- A moving piece starts at step 0 in all realizations or in none. -/
theorem zero_same (H : NormalQ (P865.reqs c)) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (P865.reqs c)[i]? = some r) (hr : moves r = true)
    (h : 0 < firstAt x P m (P865.reqs c) i) : 0 < firstAt x' P' m' (P865.reqs c) i := by
  obtain ⟨i', r', hi', hr', ha, h1, h2⟩ := gapless_of H x P m hx i r hi hr 0 (by rwa [firstStep_eq])
  rw [firstStep_eq] at h1
  have := order_of H hx hx' hi hi' hr hr' ha.symm
  omega

theorem first_still {i r} (hr : moves r = false) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) : (readMosaicPiece x P q m i r).first = 0 := by
  cases r <;> first | rfl | cases hr

theorem older_same (H : NormalQ (P865.reqs c)) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i j r s} (hi : (P865.reqs c)[i]? = some r)
    (hj : (P865.reqs c)[j]? = some s) (h : Older (readMosaicPiece x P (P865.reqs c) m i r) (readMosaicPiece x P (P865.reqs c) m j s)) :
    Older (readMosaicPiece x' P' (P865.reqs c) m' i r) (readMosaicPiece x' P' (P865.reqs c) m' j s) := by
  unfold Older at h ⊢
  rw [P865.request_eq, P865.request_eq] at h ⊢
  refine ⟨h.1,fun ha => ?_⟩
  have h2 := h.2 ha
  have hs : moves s = true := by
    by_contra hs
    rw [first_still (i := j) (by simpa using hs)] at h2
    omega
  rw [← P865.firstAt_eq hj] at h2 ⊢
  by_cases hr : moves r = true
  · rw [← P865.firstAt_eq hi] at h2 ⊢
    have := order_of H hx hx' hj hi hs hr ha.symm
    omega
  · rw [first_still (i := i) (by simpa using hr)]
    exact zero_same H hx hx' hj hs (by omega)

/-! ### Neighbours in one ring -/
section slices
variable {q : MosaicRequests} {mk : MosaicTime → MosaicTime → MosaicRequest}

/-- Which slice ends where another one begins, or at the end of the chain, or begins at 0, depends on the chain only. -/
theorem slices_joined {F F' : MosaicTime → ℕ} {o o' e e' : ℕ → ℕ} {t C} (h : Slices q mk t C) (h0 : F .start = 0) (h0' : F' .start = 0)
    (h1 : ∀ i ∈ C, ∀ t u, q[i]? = some (mk t u) → o i = F t ∧ e i = F u ∧ F t < F u)
    (h2 : ∀ i ∈ C, ∀ t u, q[i]? = some (mk t u) → o' i = F' t ∧ e' i = F' u ∧ F' t < F' u) :
    (∀ i ∈ C, o i < F t ∧ o' i < F' t ∧ e i ≤ F t ∧ e' i ≤ F' t) ∧ (∀ i ∈ C, (e i = F t ↔ e' i = F' t) ∧ (o i = 0 ↔ o' i = 0)) ∧
      ∀ i ∈ C, ∀ j ∈ C, (e i = o j ↔ e' i = o' j) := by
  induction h with
  | nil => simp
  | @slice t u C k hC hk ih =>
    obtain ⟨a, b, d⟩ := ih (fun i hi => h1 i (List.mem_cons_of_mem _ hi)) fun i hi => h2 i (List.mem_cons_of_mem _ hi)
    obtain ⟨p1, p2, p3⟩ := h1 k List.mem_cons_self _ _ hk
    obtain ⟨r1, r2, r3⟩ := h2 k List.mem_cons_self _ _ hk
    have z : F t = 0 ↔ F' t = 0 := by
      cases hC with
      | nil => simp [h0, h0']
      | @slice t1 _ C1 k1 _ hk1 =>
        obtain ⟨-, -, s3⟩ := h1 k1 (by simp) _ _ hk1
        obtain ⟨-, -, s4⟩ := h2 k1 (by simp) _ _ hk1
        omega
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := a i hi; omega
    · rcases List.mem_cons.1 hi with rfl | hi
      · omega
      · have := a i hi; have := b i hi; omega
    · rcases List.mem_cons.1 hi with e1 | h3 <;> rcases List.mem_cons.1 hj with e2 | h4
      · rw [e1, e2]; omega
      · have := a j h4; rw [e1]; omega
      · have := a i h3; have := b i h3; rw [e2]; omega
      · exact d i h3 j h4
end slices

/-- Two slices of one step belong to one chain. (Part of `P1800.ring_of`, for later use on its own.) -/
theorem same_chain (H : NormalQ (P865.reqs c)) (hx : c.Realized x P m) {i i' a κ κ' t u t' u'} (hi : (P865.reqs c)[i]? = some (.chunk a κ t u))
    (hi' : (P865.reqs c)[i']? = some (.chunk a κ' t' u')) (hf : firstAt x P m (P865.reqs c) i = firstAt x P m (P865.reqs c) i') :
    ∃ C, i ∈ C ∧ i' ∈ C ∧ Slices (P865.reqs c) (.chunk a κ') .stop C := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  obtain ⟨S, J, ⟨i0, t0, h0, hch⟩, -, -, h3⟩ := H.chains a (occurs_moves hi (moves_central rfl))
  obtain ⟨C, hiC, hC, k, hk, hkJ⟩ := h3 i κ t u hi
  obtain ⟨C', hiC', hC', k', hk', hkJ'⟩ := h3 i' κ' t' u' hi'
  obtain rfl : k = k' := (first_inj A.toFine hch).1 hkJ hkJ' (by
    rw [← slices_same hx.1 hC hiC hk, ← slices_same hx.1 hC' hiC' hk', hf])
  obtain ⟨_, _, e1⟩ := slices_get hC k hk
  obtain ⟨_, _, e2⟩ := slices_get hC' k hk'
  cases e1.symm.trans e2
  refine ⟨C',?_,hiC',hC'⟩
  by_contra hn
  obtain ⟨N, hN'⟩ := slices_ends hx hC'
  obtain ⟨c1, c2, c3, c4⟩ := hN' i' hiC' _ _ hi'
  obtain ⟨_, e, _, s, runs, -, g2, -, -, -, g5, g6, g7, -⟩ := ring_read (r := .chunk a κ t u) rfl (A.valid i _ hi)
  obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk a κ t u) rfl (A.valid i _ hi) g2 g5
  have hlen : runs.length ≤ N := by
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj, v, w, hj', j1, j2⟩ := slices_cover (F := fun t => ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) hC' (by simp [mosaicTime])
      (o := N) (by simpa [mosaicTime] using hlt)
    obtain ⟨d1, d2, d3, d4⟩ := hN' j hj _ _ hj'
    have hfj := slices_same hx.1 hC' hj hiC'
    rw [← hf, P865.firstAt_eq hj', P865.firstAt_eq hi] at hfj
    obtain ⟨-, d6⟩ := P1514.ring_outer (r := .chunk a κ v w) rfl (A.valid j _ hj') (e := e) (runs := runs) (side := s) (by rw [hfj]; exact g2) g5
    have d6 : _ = ⌊(runs.length : ℝ) * mosaicTime m w⌋₊ := d6
    omega
  obtain ⟨j, hj, v, w, hj', j1, j2⟩ := slices_cover (F := fun t => ⌊(N : ℝ) * mosaicTime m t⌋₊) hC' (by simp [mosaicTime])
    (o := (readMosaicPiece x P (P865.reqs c) m i (.chunk a κ t u)).outerStart) (by simp only [mosaicTime, mul_one, Nat.floor_natCast]; omega)
  obtain ⟨d1, d2, d3, d4⟩ := hN' j hj _ _ hj'
  have hfj := slices_same hx.1 hC' hj hiC'
  rw [← hf, P865.firstAt_eq hj', P865.firstAt_eq hi] at hfj
  have := (compete A.toFine hi rfl hj' rfl (by rintro rfl; exact hn hj)).2.2 rfl hfj
  omega

/-- The ring of a slice of a chain has the outer number to which the chain grows. -/
theorem chunk_panel (hx : c.Realized x P m) {a κ C} (hC : Slices (P865.reqs c) (.chunk a κ) .stop C) :
    ∃ F : MosaicTime → ℕ, F .start = 0 ∧ ∀ i ∈ C, ∀ t u, (P865.reqs c)[i]? = some (.chunk a κ t u) →
      (readMosaicPiece x P (P865.reqs c) m i (.chunk a κ t u)).outerStart = F t ∧ (readMosaicPiece x P (P865.reqs c) m i (.chunk a κ t u)).outerStop = F u ∧
        F t < F u ∧ (readMosaicPiece x P (P865.reqs c) m i (.chunk a κ t u)).panel.outer = F .stop := by
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  by_cases h0 : C = []
  · subst h0; cases hC
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil C h0
  obtain ⟨t0, u0, hk0⟩ := slices_get hC k hk
  obtain ⟨-, -, -, k1, z, e, s, runs, a1, a2, a3, a4, a5, a6, -⟩ := P1481.face_read (.inr ⟨t0,u0,rfl⟩) (A.valid k _ hk0)
  obtain ⟨_, e', _, s', runs', -, g2, -, -, -, g5, -, -, -⟩ := ring_read (r := .chunk a κ t0 u0) rfl (A.valid k _ hk0)
  refine ⟨fun t => ⌊(runs'.length : ℝ) * mosaicTime m t⌋₊, by simp [mosaicTime], fun i hi t u hi' => ?_⟩
  have hf := slices_same hx.1 hC hi hk
  rw [P865.firstAt_eq hi', P865.firstAt_eq hk0] at hf
  obtain ⟨-, -, -, l1, z1, e1, s1, runs1, b1, b2, b3, b4, b5, b6, -⟩ := P1481.face_read (.inr ⟨t,u,rfl⟩) (A.valid i _ hi')
  obtain ⟨_, e2, _, s2, runs2, -, f2, -, -, -, f5, f6, f7, -⟩ := ring_read (r := .chunk a κ t u) rfl (A.valid i _ hi')
  have hl : (readMosaicPiece x P (P865.reqs c) m i (.chunk a κ t u)).first = l1 := by
    have hj : mosaicJump x a P κ true (m.2[i]?.getD 0) = some (l1,e1) := by simp [mosaicJump, b1, b3]
    simp [readMosaicPiece, MosaicRequest.address, hj]
  have f2' : (mosaicTrace x a)[l1]? = some e2 := hl ▸ f2
  cases b3.symm.trans f2'
  cases b4.symm.trans f5
  have g2' : (mosaicTrace x a)[l1]? = some e' := by rw [← hl, hf]; exact g2
  cases b3.symm.trans g2'
  cases b4.symm.trans g5
  obtain ⟨o1, o2⟩ := P1514.ring_outer (r := .chunk a κ t u) rfl (A.valid i _ hi') f2 f5
  refine ⟨o1, o2, ?_, ?_⟩
  · have := f6; rw [o1, o2] at this; exact this
  · rw [b6, b5]; simp [mosaicTime]

theorem central_panel (hx : c.Realized x P m) {i t u} (hi : (P865.reqs c)[i]? = some (.central t u)) :
    (readMosaicPiece x P (P865.reqs c) m i (.central t u)).panel.outer = palmBlue x := by
  have hv := (adm_of hx.1).valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨d, hd⟩ := P1117.caller_of_state (show mosaicState x [] 0 = some z from hz)
  obtain ⟨pair, hp⟩ := cut_of hd
  exact P1867.outer_blue hp

theorem joined_same (H : NormalQ (P865.reqs c)) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i j r s} (hi : (P865.reqs c)[i]? = some r)
    (hj : (P865.reqs c)[j]? = some s) (h : Wiring.Joined (readMosaicPiece x P (P865.reqs c) m i r) (readMosaicPiece x P (P865.reqs c) m j s)) :
    Wiring.Joined (readMosaicPiece x' P' (P865.reqs c) m' i r) (readMosaicPiece x' P' (P865.reqs c) m' j s) := by
  unfold Wiring.Joined at h ⊢
  rw [P865.request_eq, P865.request_eq] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have A : Adm x P (P865.reqs c) m := adm_of hx.1
  have A' : Adm x' P' (P865.reqs c) m' := adm_of hx'.1
  have noface : ∀ {k : ℕ} {r : MosaicRequest}, (P865.reqs c)[k]? = some r → r.isChunk = true → (∃ t u, r = .central t u) ∨ ∃ a κ t u, r = .chunk a κ t u := fun {k r} hk hr => by
    cases r with
    | central t u => exact .inl ⟨t,u,rfl⟩
    | chunk a κ t u => exact .inr ⟨a,κ,t,u,rfl⟩
    | face a κ => exact absurd rfl ((H.plain _ (List.mem_of_getElem? hk) a).2 κ)
    | _ => cases hr
  have last1 : ∀ {x : PalmSample} {P : ℝ} {m : MosaicMarks} (_ : Adm x P (P865.reqs c) m) {k : ℕ} {a κ t u}, (P865.reqs c)[k]? = some (.chunk a κ t u) →
      (readMosaicPiece x P (P865.reqs c) m k (.chunk a κ t u)).last = (readMosaicPiece x P (P865.reqs c) m k (.chunk a κ t u)).first + 1 := fun {x P m} A {k a κ t u} hk => by
    obtain ⟨_, _, _, _, _, -, -, -, -, h, -⟩ := ring_read (r := .chunk a κ t u) rfl (A.valid k _ hk); exact h
  rcases noface hi h1 with ⟨t, u, rfl⟩ | ⟨a, κ, t, u, rfl⟩ <;> rcases noface hj h2 with ⟨t', u', rfl⟩ | ⟨a', κ', t', u', rfl⟩
  · refine ⟨rfl, rfl, ?_⟩
    obtain ⟨C, hC, hall⟩ := H.central
    have key : ∀ {x P m}, c.Realized x P m → ∀ i ∈ C, ∀ t u, (P865.reqs c)[i]? = some (.central t u) →
        ((readMosaicPiece x P (P865.reqs c) m i (.central t u)).outerStart = ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ ∧
        (readMosaicPiece x P (P865.reqs c) m i (.central t u)).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ ∧
          ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊ < ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊) := fun {x P m} hx i _ t u hi => by
      have hv := ((adm_of hx.1).valid i _ hi).2.2.2
      rw [P865.request_eq] at hv
      exact ⟨rfl, rfl, hv.2.2.2.2.2.2.1⟩
    let o : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun x P m k => (((P865.reqs c)[k]?).map fun r => (readMosaicPiece x P (P865.reqs c) m k r).outerStart).getD 0
    let e : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun x P m k => (((P865.reqs c)[k]?).map fun r => (readMosaicPiece x P (P865.reqs c) m k r).outerStop).getD 0
    obtain ⟨-, k1, k2⟩ := slices_joined (F := fun t => ⌊(palmBlue x : ℝ) * mosaicTime m t⌋₊) (F' := fun t => ⌊(palmBlue x' : ℝ) * mosaicTime m' t⌋₊)
      (o := o x P m) (o' := o x' P' m') (e := e x P m) (e' := e x' P' m') hC (by simp [mosaicTime]) (by simp [mosaicTime])
      (fun k hk t u h => by simpa [o, e, h] using key hx k hk t u h) (fun k hk t u h => by simpa [o, e, h] using key hx' k hk t u h)
    have a1 := k2 i (hall i _ _ hi) j (hall j _ _ hj)
    have a2 := (k1 i (hall i _ _ hi)).1
    have a3 := (k1 j (hall j _ _ hj)).2
    simp only [o, e, hi, hj, Option.map_some, Option.getD_some, mosaicTime, mul_one, Nat.floor_natCast] at a1 a2 a3
    rw [central_panel hx hi] at h6
    rw [central_panel hx' hi]
    exact h6.imp a1.1 fun h => ⟨a2.1 h.1, a3.1 h.2⟩
  · exfalso
    have := last1 A hj
    have e1 : (readMosaicPiece x P (P865.reqs c) m i (.central t u)).last = 0 := rfl
    omega
  · exfalso
    have := last1 A hi
    have e1 : (readMosaicPiece x P (P865.reqs c) m j (.central t' u')).last = 0 := rfl
    omega
  · obtain rfl : a = a' := h3
    have o1 := order_of H hx hx' hi hj rfl rfl rfl
    have o2 := order_of H hx hx' hj hi rfl rfl rfl
    rw [P865.firstAt_eq hi, P865.firstAt_eq hj, P865.firstAt_eq hi, P865.firstAt_eq hj] at o1 o2
    have hf' : (readMosaicPiece x' P' (P865.reqs c) m' i (.chunk a κ t u)).first = (readMosaicPiece x' P' (P865.reqs c) m' j (.chunk a κ' t' u')).first := by omega
    refine ⟨hf', by rw [last1 A' hi, last1 A' hj, hf'], ?_⟩
    obtain ⟨C, c1, c2, hC⟩ := same_chain H hx hi hj (by rw [P865.firstAt_eq hi, P865.firstAt_eq hj]; exact h4)
    obtain ⟨_, _, c3⟩ := slices_get hC i c1
    cases hi.symm.trans c3
    obtain ⟨F, f0, f1⟩ := chunk_panel hx hC
    obtain ⟨F', f0', f1'⟩ := chunk_panel hx' hC
    let o : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun x P m k => (((P865.reqs c)[k]?).map fun r => (readMosaicPiece x P (P865.reqs c) m k r).outerStart).getD 0
    let e : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), ℕ → ℕ := fun x P m k => (((P865.reqs c)[k]?).map fun r => (readMosaicPiece x P (P865.reqs c) m k r).outerStop).getD 0
    obtain ⟨-, k1, k2⟩ := slices_joined (F := F) (F' := F') (o := o x P m) (o' := o x' P' m') (e := e x P m) (e' := e x' P' m') hC f0 f0'
      (fun k hk t u h => by have := f1 k hk t u h; simp only [o, e, h, Option.map_some, Option.getD_some]; exact ⟨this.1, this.2.1, this.2.2.1⟩)
      (fun k hk t u h => by have := f1' k hk t u h; simp only [o, e, h, Option.map_some, Option.getD_some]; exact ⟨this.1, this.2.1, this.2.2.1⟩)
    have a1 := k2 i c1 j c2
    have a2 := (k1 i c1).1
    have a3 := (k1 j c2).2
    simp only [o, e, hi, hj, Option.map_some, Option.getD_some] at a1 a2 a3
    rw [(f1 i c1 _ _ hi).2.2.2] at h6
    rw [(f1' i c1 _ _ hi).2.2.2]
    exact h6.imp a1.1 fun h => ⟨a2.1 h.1, a3.1 h.2⟩

end CriticalFK.K16
