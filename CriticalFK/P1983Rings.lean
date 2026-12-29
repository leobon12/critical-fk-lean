import CriticalFK.P1983Move

/-! P1983: no overlap and no gap goes over from x to y; the slices of every ring of y are linked from its end back to 0. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1983
open I01 S03 P873 P865
open P1302 (callers childStep readsTarget entered)
open P1751 (requests)
open P1752 (isCut)
open P965 (IsCut)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1893 (Draft Parallel stp)

/-- Intervals which begin at 0 or where another one ends, and of which one ends at R, cover [0,R). -/
theorem chain_full {K : ℕ → Prop} {lo hi : ℕ → ℕ} {R : ℕ} (h1 : ∀ k, K k → lo k < hi k)
    (h2 : ∀ k, K k → lo k = 0 ∨ ∃ k', K k' ∧ hi k' = lo k) (h3 : ∃ k, K k ∧ hi k = R) : ∀ o < R, ∃ k, K k ∧ lo k ≤ o ∧ o < hi k := by
  have key : ∀ (n : ℕ) (k : ℕ), K k → hi k = n → ∀ o < n, ∃ k, K k ∧ lo k ≤ o ∧ o < hi k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hn o ho
      by_cases h : lo k ≤ o
      · exact ⟨k, hk, h, hn ▸ ho⟩
      · rcases h2 k hk with h0 | ⟨k', hk', h'⟩
        · omega
        · exact ih (lo k) (hn ▸ h1 k hk) k' hk' h' o (by omega)
  obtain ⟨k, hk, hR⟩ := h3
  exact key R k hk hR

theorem time_one {R : ℕ} {t : ℝ} (hR : 0 < R) (h1 : t ≤ 1) (h : R ≤ ⌊(R : ℝ) * t⌋₊) : t = 1 := by
  refine le_antisymm h1 ?_
  have h2 := (Nat.le_floor_iff' hR.ne').1 h
  have : (0 : ℝ) < R := by exact_mod_cast hR
  nlinarith

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

/-! ### Overlaps in x -/

theorem owned_bridge {w : PalmSample} {Q : ℝ} {n : MosaicMarks} {i a ε z e} (hb : (pc c w Q n i (.bridge a ε)).before = some z)
    (he : (pc c w Q n i (.bridge a ε)).events = [e]) : (pc c w Q n i (.bridge a ε)).ownedDarts =
      {d | d ∈ range z.disk.dart ∧ d ∉ range e.child.dart ∧ d ∉ range e.after.disk.dart} := by
  unfold MosaicPiece.ownedDarts
  rw [pc_request]
  dsimp only
  rw [hb, he]
  ext d
  simp

/-- Two jump requests at one step of x are two slices. -/
theorem once_x (D : Draft c P m x) {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j)
    (hr : r.isJump = true) (hs : s.isJump = true) (ha : r.address = s.address) (hf : (pc c x P m i r).first = (pc c x P m j s).first) :
    isCut r = true ∧ isCut s = true := by
  have A := adm D
  obtain ⟨e, h1, -, h2, h3, h4, -, h5⟩ := jump_of hi hr (jump_x D hi hr)
  obtain ⟨e', h1', -, h2', h3', h4', -, h5'⟩ := jump_of hj hs (jump_x D hj hs)
  rw [← ha, ← hf] at h1' h4'
  cases h1.symm.trans h1'
  have hS := A.separate i r j s hi hj hij
  rcases h5 with ⟨⟨sd, k, hst⟩, hR⟩ | ⟨sd, runs, hst, hR, hF, -⟩ <;> rcases h5' with ⟨⟨sd', k', hst'⟩, hR'⟩ | ⟨sd', runs', hst', hR', hF', -⟩
  · -- two bridges own the same edge
    exfalso
    obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> first | exact ⟨_, _, rfl⟩ | (cases hr; done) | simp [isRing] at hR
    obtain ⟨a', ε', rfl⟩ : ∃ a ε, s = .bridge a ε := by cases s <;> first | exact ⟨_, _, rfl⟩ | (cases hs; done) | simp [isRing] at hR'
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.1
    have e1 := owned_bridge hz h3
    have e2 := owned_bridge (h4'.trans (h4.symm.trans hz)) h3'
    obtain ⟨d, hd, -⟩ := P1597.bridge_foot A hi
    exact disjoint_left.1 (A.apart i _ j _ hi hj hij).1 hd (e2.symm ▸ e1 ▸ hd)
  · rw [hst] at hst'; cases hst'
  · rw [hst] at hst'; cases hst'
  · cases hst.symm.trans hst'
    obtain ⟨-, e1, -, sd1, runs1, -, -, -, he1, -, hs1, o1, o2, -⟩ := ring_read hR (A.valid i r hi)
    obtain ⟨-, e2, -, sd2, runs2, -, -, -, he2, -, hs2, o3, o4, -⟩ := ring_read hR' (A.valid j s hj)
    obtain rfl := List.singleton_inj.1 (h3.symm.trans he1)
    obtain rfl := List.singleton_inj.1 (h3'.symm.trans he2)
    cases hst.symm.trans hs1
    cases hst.symm.trans hs2
    have hf' : (readMosaicPiece x P (rq c) m i r).first = (readMosaicPiece x P (rq c) m j s).first := hf
    have hor := (compete A.toFine hi hR hj ha.symm hij.symm).2.2 hR' hf'.symm
    constructor
    · cases r <;> first | rfl | (cases hr; done) | (cases hR; done) | skip
      obtain ⟨a1, a2⟩ := hF _ _ rfl
      omega
    · cases s <;> first | rfl | (cases hs; done) | (cases hR'; done) | skip
      obtain ⟨a1, a2⟩ := hF' _ _ rfl
      omega

section
variable (H : Parallel c P m x P' m' y) (D : Draft c P m x)
include H D

theorem once_y {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j)
    (hr : r.isJump = true) (hs : s.isJump = true) (ha : r.address = s.address) (hf : (pc c y P' m' i r).first = (pc c y P' m' j s).first) :
    isCut r = true ∧ isCut s = true :=
  once_x D hi hj hij hr hs ha ((order2 H D hi hj ha).2.2.1 hf)

omit D in
/-- Slices of one ring do not meet in y. -/
theorem slices_y {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hr : isCut r = true) (hs : isCut s = true)
    (hid : P1752.ringId c x P m i r = P1752.ringId c x P m j s)
    (h : (pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStart ∨ (pc c x P m j s).outerStop ≤ (pc c x P m i r).outerStart) :
    (pc c y P' m' i r).outerStop ≤ (pc c y P' m' j s).outerStart ∨ (pc c y P' m' j s).outerStop ≤ (pc c y P' m' i r).outerStart :=
  h.imp (H.slices i j r s hi hj hr hs hid).2 (H.slices j i s r hj hi hs hr hid.symm).2

theorem sep_y {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) :
    (pc c y P' m' i r).Separate (pc c y P' m' j s) := by
  have hS := (adm D).separate i r j s hi hj hij
  have hjj : r.isJump = true → s.isJump = true → r.address = s.address → (pc c x P m i r).first = (pc c x P m j s).first →
      ((pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStart ∨ (pc c x P m j s).outerStop ≤ (pc c x P m i r).outerStart) →
      ((pc c y P' m' i r).outerStop ≤ (pc c y P' m' j s).outerStart ∨ (pc c y P' m' j s).outerStop ≤ (pc c y P' m' i r).outerStart) := by
    intro hr hs ha hf h
    obtain ⟨c1, c2⟩ := once_x D hi hj hij hr hs ha hf
    refine slices_y H hi hj c1 c2 ?_ h
    cases r <;> first | (cases c1; done) | (cases hr; done) | skip
    cases s <;> first | (cases c2; done) | (cases hs; done) | skip
    simp only [P1752.ringId, Prod.mk.injEq, true_and]
    exact ⟨ha, hf⟩
  have hcc : (∃ t u, r = .central t u) → (∃ t u, s = .central t u) →
      ((pc c x P m i r).outerStop ≤ (pc c x P m j s).outerStart ∨ (pc c x P m j s).outerStop ≤ (pc c x P m i r).outerStart) →
      ((pc c y P' m' i r).outerStop ≤ (pc c y P' m' j s).outerStart ∨ (pc c y P' m' j s).outerStop ≤ (pc c y P' m' i r).outerStart) := by
    rintro ⟨t, u, rfl⟩ ⟨t', u', rfl⟩ h
    exact slices_y H hi hj rfl rfl rfl h
  have o1 := fun ha => order2 H D hi hj ha
  have o2 := fun ha => order2 H D hj hi ha
  have hS : (pc c x P m i r).Separate (pc c x P m j s) := hS
  generalize hp : pc c x P m i r = p at hS hjj hcc o1 o2
  generalize hq : pc c x P m j s = q at hS hjj hcc o1 o2
  generalize hp' : pc c y P' m' i r = p' at hjj hcc o1 o2 ⊢
  generalize hq' : pc c y P' m' j s = q' at hjj hcc o1 o2 ⊢
  have r1 : p.request = r := hp ▸ pc_request i r
  have r2 : q.request = s := hq ▸ pc_request j s
  have r3 : p'.request = r := hp' ▸ pc_request i r
  have r4 : q'.request = s := hq' ▸ pc_request j s
  unfold MosaicPiece.Separate at hS ⊢
  rw [r1, r2] at hS
  rw [r3, r4]
  clear hp hq hp' hq' r1 r2 r3 r4 hi hj
  cases r <;> cases s <;>
    first
    | trivial
    | exact hS
    | exact hcc ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ hS
    | exact fun ha => (o1 ha.symm).1.2 (hS ha)
    | exact fun ha => (o1 ha).1.2 (hS ha)
    | exact fun ha => (o2 ha.symm).1.2 (hS ha)
    | exact fun ha => (o2 ha).1.2 (hS ha)
    | (intro ha
       rcases hS ha with h | h | ⟨h1, h2, h3, h4⟩
       · exact .inl ((o1 ha).1.2 h)
       · exact .inr (.inl ((o2 ha.symm).1.2 h))
       · exact .inr (.inr ⟨h1, h2, (o1 ha).2.2.2 h3, hjj h1 h2 ha h3 h4⟩))

theorem nogap_y : P1300.NoGap (finiteMosaicPieces y P' c.key.requests m') := by
  intro p hp h0
  obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
  obtain ⟨q, hq, h1, h2, h3⟩ := D.2.2.1.1.2.2.1 _ (pc_mem hi) ((first_pos H D hi).1 h0)
  obtain ⟨j, s, hj, rfl, hs⟩ := mem_pc hq
  rw [pc_request, pc_request] at h1
  rw [pc_request] at h2
  exact ⟨_, pc_mem hj, by rw [pc_request, pc_request]; exact h1, by rw [pc_request]; exact h2, (order2 H D hj hi h1).2.1.2 h3⟩

theorem tight_y : H22.Tight (P1751.piecesOf c P' m' y) := by
  intro p hp h0
  obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
  rw [pc_request] at h0
  obtain ⟨q, hq, ⟨t, i', h1⟩, h2⟩ := D.2.2.1.2.2.1 _ (pc_mem hi) (by rw [pc_request]; exact h0)
  obtain ⟨j, s, hj, rfl, hs⟩ := mem_pc hq
  rw [pc_request, pc_request] at h1
  refine ⟨_, pc_mem hj, ⟨t, i', by rw [pc_request, pc_request]; exact h1⟩, (order2 H D hj hi (by rw [h1]; rfl)).2.1.2 h2⟩

theorem closed_y : P1751.Closed c P' m' y := by
  refine ⟨D.2.2.1.2.1.1, fun p hp h0 => ?_⟩
  obtain ⟨i, r, hi, rfl, hr⟩ := mem_pc hp
  rw [pc_request] at h0 ⊢
  obtain ⟨s, h1, -, h2⟩ := closed_xy H D hi h0
  exact P1596.mem_entered.2 ⟨_, h1, ⟨(P1596.child_ne _ s).1, (P1596.child_ne _ s).2, P1596.child_drop _ s⟩, h2⟩

/-! ### The rings of y are full -/

/-- A mark at which a slice begins ends a slice of the same axis. -/
theorem link {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) {lo hi' k} (h : P1300.beginsAt r = some (.mark lo hi' k)) :
    ∃ (j : ℕ) (s : MosaicRequest), (rq c)[j]? = some s ∧ P1300.endsAt s = some (.mark lo hi' k) ∧ markAxis (m'.2[j]?.getD 0) s = markAxis (m'.2[i]?.getD 0) r := by
  obtain ⟨s, hs, h1⟩ := D.2.2.1.1.2.1 r (List.mem_of_getElem? hi) lo hi' k h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
  refine ⟨j, s, hj, h1, (H.shape.2.2 j i s r hj hi lo hi' lo hi' k ?_ ?_).2.2⟩
  · cases s <;> simp only [P1300.endsAt, Option.some.injEq, reduceCtorEq] at h1 <;> simp [MosaicRequest.times, h1]
  · cases r <;> simp only [P1300.beginsAt, Option.some.injEq, reduceCtorEq] at h <;> simp [MosaicRequest.times, h]

variable (U : Unit c m m')
include U

theorem central_y : ∀ o < palmBlue y, ∃ j t u, (rq c)[j]? = some (.central t u) ∧
    (pc c y P' m' j (.central t u)).outerStart ≤ o ∧ o < (pc c y P' m' j (.central t u)).outerStop := by
  have A := adm D
  have key := chain_full (K := fun j => ∃ t u, (rq c)[j]? = some (.central t u)) (R := palmBlue y)
    (lo := fun j => (((rq c)[j]?).map fun r => (pc c y P' m' j r).outerStart).getD 0)
    (hi := fun j => (((rq c)[j]?).map fun r => (pc c y P' m' j r).outerStop).getD 0) ?_ ?_ ?_
  · intro o ho
    obtain ⟨j, ⟨t, u, hj⟩, h1, h2⟩ := key o ho
    simp only [hj, Option.map_some, Option.getD_some] at h1 h2
    exact ⟨j, t, u, hj, h1, h2⟩
  · rintro j ⟨t, u, hj⟩
    simp only [hj, Option.map_some, Option.getD_some]
    exact (H.ring j _ hj rfl).1
  · rintro j ⟨t, u, hj⟩
    simp only [hj, Option.map_some, Option.getD_some]
    have hr := H.ring j _ hj rfl
    have hr1 : ⌊(palmBlue y : ℝ) * mosaicTime m' t⌋₊ < ⌊(palmBlue y : ℝ) * mosaicTime m' u⌋₊ := hr.1
    have hr2 : ⌊(palmBlue y : ℝ) * mosaicTime m' u⌋₊ ≤ palmBlue y := hr.2
    have hcut := (A.valid j _ hj).2.2.2.2.2.1
    change ⌊(palmBlue y : ℝ) * mosaicTime m' t⌋₊ = 0 ∨ _
    cases t with
    | start => left; simp [mosaicTime]
    | stop => rw [show mosaicTime m' .stop = 1 from rfl, mul_one, Nat.floor_natCast] at hr1; omega
    | beforeJump => cases hcut
    | afterJump => cases hcut
    | mark lo hi' k =>
      right
      obtain ⟨j', s, hj', h1, h2⟩ := link H D hj (show P1300.beginsAt _ = some (.mark lo hi' k) from rfl)
      cases s with
      | central t' u' =>
        cases h1
        refine ⟨j', ⟨_, _, hj'⟩, ?_⟩
        simp only [hj', Option.map_some, Option.getD_some]
        rfl
      | _ => simp [markAxis] at h2
  · obtain ⟨d, hd⟩ := caller_x D (nil_mem D)
    obtain ⟨pair, hp⟩ := cut_of hd
    have hbx : 0 < palmBlue x := D.2.2.2.2.1
    obtain ⟨k, hk⟩ := (central_panel hp).2.2.1 (palmBlue x - 1) (by omega)
    obtain ⟨j, hj, ho⟩ := central_full A hp k
    obtain ⟨t, u, hj⟩ := mem_centrals.1 hj
    rw [span_eq hj, hk, Finset.mem_Ico] at ho
    have h1 : ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ > palmBlue x - 1 := ho.2
    have h2 := time_one hbx (A.valid j _ hj).2.2.2.2.2.2.2.2.1 (by omega)
    refine ⟨j, ⟨t, u, hj⟩, ?_⟩
    simp only [hj, Option.map_some, Option.getD_some]
    change ⌊(palmBlue y : ℝ) * mosaicTime m' u⌋₊ = _
    rw [(U _ (List.mem_of_getElem? hj) rfl u (by simp [MosaicRequest.times])).2 h2, mul_one, Nat.floor_natCast]

theorem ring_y {i r} (hi : (rq c)[i]? = some r) (hR : isRing r = true) {e} (he : (mosaicTrace y r.address)[(pc c y P' m' i r).first]? = some e)
    {s runs} (hs : e.step = .face s runs) : ∀ o < runs.length, ∃ j r', (rq c)[j]? = some r' ∧ isRing r' = true ∧ r'.address = r.address ∧
      (pc c y P' m' j r').first = (pc c y P' m' i r).first ∧ (pc c y P' m' j r').outerStart ≤ o ∧ o < (pc c y P' m' j r').outerStop := by
  have A := adm D
  have hJ := (ring_jump hR).1
  -- what a ring piece of this step reads in y
  have rd : ∀ j r', (rq c)[j]? = some r' → isRing r' = true → r'.address = r.address → (pc c y P' m' j r').first = (pc c y P' m' i r).first →
      (∀ a ε, r' = .face a ε → (pc c y P' m' j r').outerStart = 0 ∧ (pc c y P' m' j r').outerStop = runs.length) ∧
      ∀ a ε t u, r' = .chunk a ε t u → (pc c y P' m' j r').outerStart = ⌊(runs.length : ℝ) * mosaicTime m' t⌋₊ ∧
          (pc c y P' m' j r').outerStop = ⌊(runs.length : ℝ) * mosaicTime m' u⌋₊ ∧ (P1302.place (pc c y P' m' j r')).2 = runs.length := by
    intro j r' hj hR' ha hf
    obtain ⟨e', h1, -, -, -, -, -, h5⟩ := jump_of hj (ring_jump hR').1 (jump_y H hj (ring_jump hR').1)
    rw [ha, hf] at h1
    cases he.symm.trans h1
    rcases h5 with ⟨-, h⟩ | ⟨s', runs', hs', -, h6, h7⟩
    · rw [hR'] at h; cases h
    · cases hs.symm.trans hs'
      exact ⟨h6, h7⟩
  by_cases hF : ∃ a ε, r = .face a ε
  · obtain ⟨a, ε, hF⟩ := hF
    obtain ⟨h1, h2⟩ := (rd i r hi hR rfl rfl).1 a ε hF
    exact fun o ho => ⟨i, r, hi, hR, rfl, rfl, by omega, by omega⟩
  have hrc : isCut r = true := by cases r <;> first | rfl | (cases hR; done) | exact (hF ⟨_, _, rfl⟩).elim
  -- the slices of this ring
  let K : ℕ → Prop := fun j => ∃ r', (rq c)[j]? = some r' ∧ isCut r' = true ∧ isRing r' = true ∧ r'.address = r.address ∧
    (pc c y P' m' j r').first = (pc c y P' m' i r).first
  have key := chain_full (K := K) (R := runs.length)
    (lo := fun j => (((rq c)[j]?).map fun r => (pc c y P' m' j r).outerStart).getD 0)
    (hi := fun j => (((rq c)[j]?).map fun r => (pc c y P' m' j r).outerStop).getD 0) ?_ ?_ ?_
  · intro o ho
    obtain ⟨j, ⟨r', hj, -, h3, h4, h5⟩, h1, h2⟩ := key o ho
    simp only [hj, Option.map_some, Option.getD_some] at h1 h2
    exact ⟨j, r', hj, h3, h4, h5, h1, h2⟩
  · rintro j ⟨r', hj, h2, -⟩
    simp only [hj, Option.map_some, Option.getD_some]
    exact (H.ring j _ hj h2).1
  · rintro j ⟨r', hj, h2, h3, h4, h5⟩
    simp only [hj, Option.map_some, Option.getD_some]
    have hr := H.ring j _ hj h2
    obtain ⟨a, ε, t, u, rfl⟩ : ∃ a ε t u, r' = .chunk a ε t u := by
      cases r' <;> first | exact ⟨_, _, _, _, rfl⟩ | (cases h2; done) | (cases h3; done)
    obtain ⟨o1, o2, o3⟩ := (rd j _ hj h3 h4 h5).2 a ε t u rfl
    have hv := A.valid j _ hj
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    have hcut := hv.2.2.2.2.2.2.1
    have hr1 : (pc c y P' m' j (.chunk a ε t u)).outerStart < (pc c y P' m' j (.chunk a ε t u)).outerStop := hr.1
    have hr2 : (pc c y P' m' j (.chunk a ε t u)).outerStop ≤ (P1302.place (pc c y P' m' j (.chunk a ε t u))).2 := hr.2
    rw [o3] at hr2
    cases t with
    | start => left; rw [o1]; simp [mosaicTime]
    | stop => rw [o1, show mosaicTime m' .stop = 1 from rfl, mul_one, Nat.floor_natCast] at hr1; omega
    | beforeJump => cases hcut
    | afterJump => cases hcut
    | mark lo hi' k =>
      right
      obtain ⟨j', s', hj', h1, h2'⟩ := link H D hj (show P1300.beginsAt _ = some (.mark lo hi' k) from rfl)
      cases s' with
      | chunk a' ε' t' u' =>
        simp only [markAxis, Prod.mk.injEq, true_and] at h2'
        obtain ⟨rfl, rfl, hρ⟩ := h2'
        cases h1
        have hf : (pc c y P' m' j' (.chunk a' ε' t' (.mark lo hi' k))).first = (pc c y P' m' i r).first := by
          rw [← h5]
          have g1 := jump_y H hj' rfl
          have g2 := jump_y H hj rfl
          simp only [designatedStep, hj', hj, MosaicRequest.address, ite_true, hρ] at g1 g2
          exact Option.some.inj (g1.symm.trans g2)
        refine ⟨j', ⟨_, hj', rfl, rfl, h4, hf⟩, ?_⟩
        simp only [hj', Option.map_some, Option.getD_some]
        rw [((rd j' _ hj' rfl h4 hf).2 _ _ _ _ rfl).2.1, o1]
      | _ => simp [markAxis] at h2'
  · -- the last slice in x
    obtain ⟨-, e1, z1, s1, runs1, -, he1, -, -, -, hs1, o1, o2, -⟩ := ring_read hR (A.valid i r hi)
    have hx0 : 0 < runs1.length := by omega
    obtain ⟨j, r', hj, h1, h2, h3, h4, h5⟩ := ring_full A (mem_rings.2 ⟨r, hi, hR, rfl⟩) (by rw [firstAt_eq hi]; exact he1) hs1
      (show runs1.length - 1 < runs1.length by omega)
    rw [firstAt_eq hi, firstAt_eq hj] at h3
    have h3 : (pc c x P m j r').first = (pc c x P m i r).first := h3
    have hc : isCut r' = true := by
      by_cases hij : j = i
      · subst hij; cases hi.symm.trans hj; exact hrc
      · exact (once_x D hj hi hij (ring_jump h1).1 hJ h2 h3).1
    obtain ⟨a, ε, t, u, rfl⟩ : ∃ a ε t u, r' = .chunk a ε t u := by
      cases r' <;> first | exact ⟨_, _, _, _, rfl⟩ | (cases hc; done) | (cases h1; done)
    have hfy := (order2 H D hj hi h2).2.2.2 h3
    obtain ⟨e2, g1, -, -, -, -, -, g5⟩ := jump_of hj rfl (jump_x D hj rfl)
    rw [h2, h3] at g1
    cases he1.symm.trans g1
    rcases g5 with ⟨-, h⟩ | ⟨s', runs', hs', -, -, h7⟩
    · cases h
    cases hs1.symm.trans hs'
    obtain ⟨-, q2, -⟩ := h7 a ε t u rfl
    have hv := A.valid j _ hj
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    have hu1 := hv.2.2.2.2.2.2.2.2.2.1
    have h2' := time_one hx0 hu1 (by rw [← q2]; omega)
    refine ⟨j, ⟨_, hj, rfl, rfl, h2, hfy⟩, ?_⟩
    simp only [hj, Option.map_some, Option.getD_some]
    rw [((rd j _ hj rfl h2 hfy).2 _ _ _ _ rfl).2.1, (U _ (List.mem_of_getElem? hj) rfl u (by simp [MosaicRequest.times])).2 h2', mul_one, Nat.floor_natCast]

end
end CriticalFK.P1983
