import CriticalFK.P1629Normal
import CriticalFK.P866Affine
import CriticalFK.P1683Walk

/-! P1803: the length ledger, first part. One side of the disk of one caller along its operations. `len1` is the length of the side
`s` in the state number `l`. The operations of a caller before an operation `i` fill the steps from 0 to the first step of `i`
(`Gapless`); one representative for each ring gives a set of indices, which is the same in all realizations (`SameWalk.order`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1803
open I01 P872 P873
open P865 (Adm adm_of Aff firstAt pieceAt rings isRing isBridge outerAt cutAt firstAt_eq mem_rings pieces_get reqs)
open P1514 (lastAt lastAt_eq)
open P1683 (Moves jump_data)
open P866 (moves sideLen piece firstStep lastStep jumpEvent SameWalk Steady)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

def len1 (x : PalmSample) (a : S12.Address) (s : F14.Side) (l : ℕ) : ℤ := sideLen (mosaicState x a l) s

theorem piece_eq {i r} (h : (reqs c)[i]? = some r) : piece c x P m i = some (readMosaicPiece x P (reqs c) m i r) := by
  rw [piece, pieces_get, pieceAt, h]; rfl

theorem firstStep_eq {i r} (h : (reqs c)[i]? = some r) : firstStep c x P m i = firstAt x P m (reqs c) i := by
  rw [firstStep, piece_eq h, firstAt_eq h]; rfl
theorem lastStep_eq {i r} (h : (reqs c)[i]? = some r) : lastStep c x P m i = lastAt x P m (reqs c) i := by
  rw [lastStep, piece_eq h, lastAt_eq h]; rfl

/-- Operations with a place on the step axis: sweeps, jumps and the terminal. -/
theorem moves_cases {r : MosaicRequest} (h : moves r = true) : r.isSweep = true ∨ r.isJump = true ∨ ∃ a t, r = .terminal a t := by
  cases r <;> simp_all [moves, MosaicRequest.isSweep, MosaicRequest.isJump]
theorem moves_of {r : MosaicRequest} (h : r.isSweep = true ∨ r.isJump = true) : moves r = true := by
  cases r <;> simp_all [moves, MosaicRequest.isSweep, MosaicRequest.isJump]

theorem moves_lt (A : Adm x P (reqs c) m) {n i r} (h : Moves (reqs c) n i r) :
    firstAt x P m (reqs c) i < lastAt x P m (reqs c) i := P1683.moves_lt A h

/-- Two operations of one caller are apart, or they are slices of one ring. -/
theorem moves_apart (A : Adm x P (reqs c) m) {n i r j s} (h : Moves (reqs c) n i r) (h' : Moves (reqs c) n j s) (hij : i ≠ j) :
    lastAt x P m (reqs c) i ≤ firstAt x P m (reqs c) j ∨ lastAt x P m (reqs c) j ≤ firstAt x P m (reqs c) i ∨
      firstAt x P m (reqs c) i = firstAt x P m (reqs c) j ∧ r.isJump = true ∧ s.isJump = true := by
  obtain ⟨hi, ha, hk⟩ := h
  obtain ⟨hj, ha', hk'⟩ := h'
  have hs := A.separate i r j s hi hj hij
  rw [firstAt_eq hi, firstAt_eq hj, lastAt_eq hi, lastAt_eq hj]
  unfold MosaicPiece.Separate at hs
  rw [P865.request_eq, P865.request_eq] at hs
  cases r <;> cases s <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address] <;> tauto

theorem bridge_of {r : MosaicRequest} (h : r.isJump = true) (h' : ¬ isRing r = true) : ∃ b ε, r = .bridge b ε := by
  cases r <;> simp_all [isRing, MosaicRequest.isJump]

/-- The state after a jump is the one of its event. -/
theorem jump_after {i r} (h : r.isJump = true) {e} (he : (readMosaicPiece x P (reqs c) m i r).events = [e]) :
    (readMosaicPiece x P (reqs c) m i r).after = some e.after := by
  cases r with
  | bridge b ε => cases hj : mosaicJump x b P ε false (m.2[i]?.getD 0) <;> simp_all [readMosaicPiece, MosaicRequest.address]
  | face b ε => cases hj : mosaicJump x b P ε true (m.2[i]?.getD 0) <;> simp_all [readMosaicPiece, MosaicRequest.address]
  | chunk b ε t u => cases hj : mosaicJump x b P ε true (m.2[i]?.getD 0) <;> simp_all [readMosaicPiece, MosaicRequest.address]
  | _ => cases h

/-- A piece reads the states number `first` and `last`. -/
theorem ends (A : Adm x P (reqs c) m) {i r} (hi : (reqs c)[i]? = some r) (hr : moves r = true) :
    (piece c x P m i).bind (·.before) = mosaicState x r.address (firstAt x P m (reqs c) i) ∧
    (piece c x P m i).bind (·.after) = mosaicState x r.address (lastAt x P m (reqs c) i) := by
  rw [piece_eq hi, firstAt_eq hi, lastAt_eq hi]
  rcases moves_cases hr with h | h | ⟨a, t, rfl⟩
  · cases r <;> simp [MosaicRequest.isSweep] at h
    exact ⟨rfl, rfl⟩
  · obtain ⟨d, z, e, hd, hz, he, hb, hev, hl⟩ := jump_data A hi rfl h
    rw [firstAt_eq hi, lastAt_eq hi] at hl
    rw [firstAt_eq hi] at hz he
    refine ⟨hb.trans hz.symm, ?_⟩
    rw [hl, P874.requestState_succ hd he]
    exact jump_after h hev
  · exact ⟨rfl, rfl⟩

/-- One designated step changes the side of the step by its increment, and the other side not at all. -/
theorem jump_side {a : S12.Address} {d} (hd : mosaicCaller x a = some d) {l : ℕ} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (he : (mosaicTrace x a)[l]? = some e) (s : F14.Side) :
    len1 x a s (l + 1) - len1 x a s l = if e.step.side = s then e.step.increment else 0 := by
  obtain ⟨y, hy, hv⟩ := P874.request_event hd he
  have hl := hv.2.2.2.1
  simp only [len1, sideLen, P874.requestState_succ hd he, hy, Option.map_some, Option.getD_some]
  cases hs : e.step with
  | bridge s' j =>
    rw [hs] at hl
    cases s' <;> cases s <;> simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
      obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl <;>
      have h1 := congrArg S08.SideLengths.left (Option.some.inj hl) <;>
      have h2 := congrArg S08.SideLengths.right (Option.some.inj hl) <;>
      simp only [S08.SlotFrame.lengths] at h1 h2 hh <;>
      simp only [S08.SlotFrame.sideList, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] <;> omega
  | face s' runs =>
    rw [hs] at hl
    cases s' <;> cases s <;> simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
      obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl <;>
      have h1 := congrArg S08.SideLengths.left (Option.some.inj hl) <;>
      have h2 := congrArg S08.SideLengths.right (Option.some.inj hl) <;>
      simp only [S08.SlotFrame.lengths] at h1 h2 hh <;>
      simp only [S08.SlotFrame.sideList, F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false] <;> omega

/-! ### The operations before a step -/

/-- The first operation in the list with this first step: one representative for each ring. -/
def Rep (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (j : ℕ) : Prop :=
  (∃ r, Moves (reqs c) a j r) ∧ ∀ k < j, (∃ r, Moves (reqs c) a k r) → firstAt x P m (reqs c) k ≠ firstAt x P m (reqs c) j

/-- The operations of `a` before the operation number `i`. -/
def prior (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) (i : ℕ) : Finset ℕ :=
  (Finset.range (reqs c).length).filter fun j => Rep c x P m a j ∧ firstAt x P m (reqs c) j < firstAt x P m (reqs c) i

theorem order_eq {x' P' m'} (h : SameWalk c x P m x' P' m') {a : S12.Address} {i i' r r'} (hi : (reqs c)[i]? = some r)
    (hi' : (reqs c)[i']? = some r') (hr : moves r = true) (hr' : moves r' = true) (ha : r.address = a) (ha' : r'.address = a) :
    firstAt x P m (reqs c) i ≤ firstAt x P m (reqs c) i' ↔ firstAt x' P' m' (reqs c) i ≤ firstAt x' P' m' (reqs c) i' := by
  have := h.order i i' r r' hi hi' hr hr' (ha.trans ha'.symm)
  rwa [firstStep_eq hi, firstStep_eq hi', firstStep_eq hi, firstStep_eq hi'] at this

theorem prior_eq {x' P' m'} (h : SameWalk c x P m x' P' m') {i r} (hi : (reqs c)[i]? = some r) (hr : moves r = true) :
    prior c x P m r.address i = prior c x' P' m' r.address i := by
  refine Finset.filter_congr fun j _ => ?_
  have key : ∀ {k k' rk rk'}, (reqs c)[k]? = some rk → (reqs c)[k']? = some rk' → moves rk = true → moves rk' = true →
      rk.address = r.address → rk'.address = r.address →
      ((firstAt x P m (reqs c) k = firstAt x P m (reqs c) k' ↔ firstAt x' P' m' (reqs c) k = firstAt x' P' m' (reqs c) k') ∧
        (firstAt x P m (reqs c) k < firstAt x P m (reqs c) k' ↔ firstAt x' P' m' (reqs c) k < firstAt x' P' m' (reqs c) k')) := by
    intro k k' rk rk' h1 h2 h3 h4 h5 h6
    have a1 := order_eq h h1 h2 h3 h4 h5 h6
    have a2 := order_eq h h2 h1 h4 h3 h6 h5
    omega
  refine and_congr_left' ?_ |>.trans (and_congr_right ?_)
  · refine and_congr_right fun ⟨rj, hj⟩ => forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun ⟨rk, hk⟩ => ?_
    exact not_congr (key hk.1 hj.1 (moves_of hk.2.2) (moves_of hj.2.2) hk.2.1 hj.2.1).1
  · rintro ⟨⟨rj, hj⟩, -⟩
    exact (key hj.1 hi (moves_of hj.2.2) hr hj.2.1 rfl).2

/-- **The telescope**: the side before an operation, from the operations before it. -/
theorem telescope (hg : P866.Gapless c) (hx : c.Realized x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : moves r = true) (s : F14.Side) :
    len1 x r.address s (firstAt x P m (reqs c) i) - len1 x r.address s 0 = ∑ j ∈ prior c x P m r.address i,
      (len1 x r.address s (lastAt x P m (reqs c) j) - len1 x r.address s (firstAt x P m (reqs c) j)) := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  set a := r.address
  have hend : ∀ {j rj}, Moves (reqs c) a j rj → firstAt x P m (reqs c) j < firstAt x P m (reqs c) i →
      lastAt x P m (reqs c) j ≤ firstAt x P m (reqs c) i := by
    intro j rj hj hlt
    have hne : j ≠ i := by rintro rfl; omega
    rcases moves_cases hr with h | h | ⟨b, t, rfl⟩
    · have := moves_apart A hj ⟨hi, rfl, .inl h⟩ hne
      have := moves_lt A ⟨hi, rfl, .inl h⟩; omega
    · have := moves_apart A hj ⟨hi, rfl, .inr h⟩ hne
      have := moves_lt A ⟨hi, rfl, .inr h⟩; omega
    · obtain ⟨h1, h2, h3⟩ := hj
      have hs := A.separate j rj i _ h1 hi hne
      rw [firstAt_eq hi, lastAt_eq h1]
      unfold MosaicPiece.Separate at hs
      rw [P865.request_eq, P865.request_eq] at hs
      cases rj <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, a, MosaicRequest.address]
  have tele : ∀ u v, u ≤ v → len1 x a s v - len1 x a s u = ∑ l ∈ Finset.Ico u v, (len1 x a s (l+1) - len1 x a s l) :=
    fun u v h => (Finset.sum_Ico_sub _ h).symm
  rw [tele 0 _ (Nat.zero_le _)]
  have hR : ∀ j ∈ prior c x P m a i, Rep c x P m a j ∧ firstAt x P m (reqs c) j < firstAt x P m (reqs c) i :=
    fun j hj => (Finset.mem_filter.1 hj).2
  rw [Finset.sum_congr rfl fun j hj => tele _ _ (moves_lt A (hR j hj).1.1.choose_spec).le, ← Finset.sum_biUnion]
  · refine Finset.sum_congr (Finset.ext fun l => ⟨fun h => ?_, fun h => ?_⟩) fun _ _ => rfl
    · have hl := (Finset.mem_Ico.1 h).2
      obtain ⟨j, rj, hj, hmj, haj, h1, h2⟩ := hg x P m hx i r hi hr l (by rw [firstStep_eq hi]; exact hl)
      rw [firstStep_eq hj] at h1
      rw [lastStep_eq hj] at h2
      have hj' : Moves (reqs c) a j rj := by
        refine ⟨hj, haj, ?_⟩
        rcases moves_cases hmj with h | h | ⟨b, t, rfl⟩
        · exact .inl h
        · exact .inr h
        · rw [firstAt_eq hj] at h1; rw [lastAt_eq hj] at h2
          exact absurd (h1.trans_lt h2) (lt_irrefl _)
      -- the first operation with this first step
      have hex : ∃ k, (∃ rk, Moves (reqs c) a k rk) ∧ firstAt x P m (reqs c) k = firstAt x P m (reqs c) j := ⟨j, ⟨rj, hj'⟩, rfl⟩
      obtain ⟨⟨rk, hk⟩, hkf⟩ := Nat.find_spec hex
      set k := Nat.find hex
      have hkl : lastAt x P m (reqs c) k = lastAt x P m (reqs c) j := by
        by_cases hkj : k = j
        · rw [hkj]
        · -- two operations with the same first step are slices of one ring
          have l1 := moves_lt A hk
          have l2 := moves_lt A hj'
          have hju : rk.isJump = true ∧ rj.isJump = true := by
            rcases moves_apart A hk hj' hkj with h | h | h
            · omega
            · omega
            · exact h.2
          obtain ⟨-, -, -, -, -, -, -, -, e1⟩ := jump_data A hk.1 hk.2.1 hju.1
          obtain ⟨-, -, -, -, -, -, -, -, e2⟩ := jump_data A hj haj hju.2
          exact e1.trans ((congrArg (· + 1) hkf).trans e2.symm)
      refine Finset.mem_biUnion.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp hk.1).1,
        ⟨⟨rk, hk⟩, fun k' hk' hm he => Nat.find_min hex hk' ⟨hm, he.trans hkf⟩⟩, by omega⟩, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    · obtain ⟨j, hj, hl⟩ := Finset.mem_biUnion.1 h
      obtain ⟨⟨⟨rj, hj'⟩, -⟩, hlt⟩ := hR j hj
      have := hend hj' hlt
      have := (Finset.mem_Ico.1 hl).2
      exact Finset.mem_Ico.2 ⟨Nat.zero_le _, by omega⟩
  · intro j hj k hk hjk
    obtain ⟨⟨⟨rj, hj'⟩, h1⟩, -⟩ := hR j hj
    obtain ⟨⟨⟨rk, hk'⟩, h2⟩, -⟩ := hR k hk
    have hne : firstAt x P m (reqs c) j ≠ firstAt x P m (reqs c) k := by
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · exact h2 j h ⟨rj, hj'⟩
      · exact (h1 k h ⟨rk, hk'⟩).symm
    refine Finset.disjoint_left.2 fun l a1 a2 => ?_
    have b1 := Finset.mem_Ico.1 a1
    have b2 := Finset.mem_Ico.1 a2
    rcases moves_apart A hj' hk' hjk with h | h | h
    · omega
    · omega
    · exact hne h.1

/-! ### One operation -/

/-- The change of one side by one operation is one expression on all realizations. -/
theorem change (hs : Steady c) {a : S12.Address} {j r} (hj : Moves (reqs c) a j r) (s : F14.Side) :
    Aff c fun x P m => len1 x a s (lastAt x P m (reqs c) j) - len1 x a s (firstAt x P m (reqs c) j) := by
  obtain ⟨hi, ha, hk | hk⟩ := hj
  · obtain ⟨h1, h2⟩ := P865.aff_sides hi hk
    cases r <;> simp [MosaicRequest.isSweep] at hk
    rename_i b t u
    obtain rfl : b = a := ha
    have key : ∀ x P m, s = .left ∧ len1 x b s (lastAt x P m (reqs c) j) - len1 x b s (firstAt x P m (reqs c) j) =
          (readMosaicPiece x P (reqs c) m j (.sweep b t u)).sideChange.1 ∨
        s = .right ∧ len1 x b s (lastAt x P m (reqs c) j) - len1 x b s (firstAt x P m (reqs c) j) =
          (readMosaicPiece x P (reqs c) m j (.sweep b t u)).sideChange.2 := by
      intro x P m
      rw [firstAt_eq hi, lastAt_eq hi]
      simp only [len1, sideLen, MosaicPiece.sideChange, readMosaicPiece, MosaicRequest.address]
      cases mosaicState x b (requestStep x P (reqs c) m b u) <;> cases mosaicState x b (requestStep x P (reqs c) m b t) <;>
        cases s <;> simp [S08.SlotFrame.sideList, S08.SlotFrame.lengths]
    cases s
    · exact h1.congr fun x P m _ => by simpa using key x P m
    · exact h2.congr fun x P m _ => by simpa using key x P m
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.unit 0, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  -- the change at one realization
  have one : ∀ x P m, c.Realized x P m → ∃ e : PeelEvent (ST1.representative x.2.1.1.1), jumpEvent c x P m j = some e ∧
      (mosaicTrace x a)[firstAt x P m (reqs c) j]? = some e ∧ (readMosaicPiece x P (reqs c) m j r).events = [e] ∧
      len1 x a s (lastAt x P m (reqs c) j) - len1 x a s (firstAt x P m (reqs c) j) =
        if e.step.side = s then e.step.increment else 0 := by
    intro x P m hR
    obtain ⟨d, z, e, hd, -, he, -, hev, hl⟩ := jump_data (adm_of hR.1) hi ha hk
    exact ⟨e, by rw [jumpEvent, piece_eq hi, Option.bind_some, hev]; rfl, he, hev, by rw [hl, jump_side hd he]⟩
  obtain ⟨e0, h1, -⟩ := one x0 P0 m0 h0
  have side : ∀ {x P m}, c.Realized x P m → ∀ {e : PeelEvent (ST1.representative x.2.1.1.1)}, jumpEvent c x P m j = some e →
      e.step.side = e0.step.side := by
    intro x P m hR e he
    have := (hs.1 x P m x0 P0 m0 hR h0).side j r hi hk
    rw [he, h1] at this
    exact Option.some.inj this
  by_cases hs0 : e0.step.side = s
  swap
  · refine (Aff.const 0).congr fun x P m hR => ?_
    obtain ⟨e, h2, -, -, h3⟩ := one x P m hR
    rw [h3, ite_eq_right (by rw [side hR h2]; exact hs0)]
  by_cases hb : isRing r = true
  · have h2 : j ∈ rings (reqs c) a := mem_rings.2 ⟨r, hi, hb, ha⟩
    refine ((Aff.sum (f := fun k x P m => outerAt x P m (reqs c) k)
      ((rings (reqs c) a).filter fun k => firstAt x0 P0 m0 (reqs c) k = firstAt x0 P0 m0 (reqs c) j)
      fun k hk => ?_).add (Aff.const (-2))).congr fun x P m hR => ?_
    · obtain ⟨rk, h3, h4⟩ := P1683.slice_chunk (Finset.mem_filter.1 hk).1
      exact P865.aff_outer h3 h4
    · have A : Adm x P (reqs c) m := adm_of hR.1
      obtain ⟨e, h3, h4, -, h5⟩ := one x P m hR
      obtain ⟨side', runs, hsr⟩ : ∃ side' runs, e.step = .face side' runs := by
        rcases P865.jump_kind A hi hk ha h4 with ⟨-, -, h⟩ | ⟨h, -⟩
        · rw [h] at hb; cases hb
        · exact h
      rw [h5, ite_eq_left ((side hR h3).trans hs0), hsr]
      have hf : (rings (reqs c) a).filter (fun k => firstAt x0 P0 m0 (reqs c) k = firstAt x0 P0 m0 (reqs c) j) =
          (rings (reqs c) a).filter (fun k => firstAt x P m (reqs c) k = firstAt x P m (reqs c) j) := by
        refine Finset.filter_congr fun k hk' => ?_
        obtain ⟨rk, k1, k2, k3⟩ := mem_rings.1 hk'
        have w := hs.1 x P m x0 P0 m0 hR h0
        have m1 := moves_of (.inr (P865.ring_jump k2).1)
        have m2 := moves_of (.inr hk)
        have a1 := order_eq w k1 hi m1 m2 k3 ha
        have a2 := order_eq w hi k1 m2 m1 ha k3
        omega
      rw [hf, (P865.ring_lengths A h2 h4 hsr).1]
      simp only [F14.Step.increment]; ring
  · obtain ⟨b, ε, rfl⟩ : ∃ b ε, r = .bridge b ε := bridge_of hk hb
    refine ((P865.aff_bridge hi).neg.add (Aff.const (-2))).congr fun x P m hR => ?_
    have A : Adm x P (reqs c) m := adm_of hR.1
    obtain ⟨e, h3, h4, hev, h5⟩ := one x P m hR
    obtain ⟨s', k, hsr⟩ : ∃ s' k, e.step = .bridge s' k := by
      rcases P865.jump_kind A hi hk ha h4 with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact h
      · cases h
    rw [h5, ite_eq_left ((side hR h3).trans hs0), P865.cutAt_eq hi hev hsr, hsr]
    simp only [F14.Step.increment]; ring

/-! ### The two clauses -/

theorem before_of (hs : Steady c) (i : ℕ) (r : MosaicRequest) (s : F14.Side) (hi : (reqs c)[i]? = some r) (hr : moves r = true) :
    Aff c fun x P m => sideLen ((piece c x P m i).bind (·.before)) s - sideLen (mosaicState x r.address 0) s := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact ⟨.unit 0, fun x P m h => (hex ⟨x, P, m, h⟩).elim⟩
  obtain ⟨x0, P0, m0, h0⟩ := hex
  refine (Aff.sum (f := fun j x P m => len1 x r.address s (lastAt x P m (reqs c) j) - len1 x r.address s (firstAt x P m (reqs c) j))
    (prior c x0 P0 m0 r.address i) fun j hj => ?_).congr fun x P m hR => ?_
  · exact change hs (Finset.mem_filter.1 hj).2.1.1.choose_spec s
  · rw [(ends (adm_of hR.1) hi hr).1, prior_eq (hs.1 x0 P0 m0 x P m h0 hR) hi hr]
    exact telescope hs.2 hR hi hr s

theorem after_of (hs : Steady c) (i : ℕ) (r : MosaicRequest) (s : F14.Side) (hi : (reqs c)[i]? = some r) (hr : moves r = true) :
    Aff c fun x P m => sideLen ((piece c x P m i).bind (·.after)) s - sideLen (mosaicState x r.address 0) s := by
  have hb := before_of hs i r s hi hr
  have key : Aff c fun x P m => len1 x r.address s (lastAt x P m (reqs c) i) - len1 x r.address s (firstAt x P m (reqs c) i) := by
    rcases moves_cases hr with h | h | ⟨a, t, rfl⟩
    · exact change hs ⟨hi, rfl, .inl h⟩ s
    · exact change hs ⟨hi, rfl, .inr h⟩ s
    · refine (Aff.const 0).congr fun x P m _ => ?_
      rw [firstAt_eq hi, lastAt_eq hi]
      exact sub_self _
  refine (key.add hb).congr fun x P m hR => ?_
  obtain ⟨h1, h2⟩ := ends (adm_of hR.1) hi hr
  rw [h1, h2, len1, len1]; ring

end CriticalFK.P1803
#print axioms CriticalFK.P1803.after_of
