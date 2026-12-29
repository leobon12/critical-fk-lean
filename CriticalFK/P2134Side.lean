import CriticalFK.P2134Next
import CriticalFK.K16Wiring

/-! P2134: **one good sample fixes the side of every ring and bridge of a code**, normal or not. The slices of a ring are the same in all realizations (`P2123.ring_code`), one of them
begins at the start of the ring, and the piece after the ring is the same too (`next_of`). So the rows of these two pieces show the side (`ring_side`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2134
open I01 I01.Wiring S03 S08 P873 P872 P865 P1800
open P2123 (ringOf beg fin cuts_eq)

variable {c : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks}

/-- `P1800.outer_of` for a chunk or a whole ring which begins at the start. -/
theorem outer_ring {P : ℝ} {h : ℕ} {m : MosaicMarks} (A : Adm x P (mosaicRequests h) m) {j : ℕ} {r : MosaicRequest} (hj : (mosaicRequests h)[j]? = some r)
    (hr : isRing r = true) (hb : beg r = .start) :
    ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (ρ : ℕ), (mosaicTrace x r.address)[firstAt x P m (mosaicRequests h) j]? = some e ∧
      e.step = .face s runs ∧
      Outer x (labels x P h m (j, true, 0)) s runs.length ⌊(runs.length : ℝ) * mosaicTime m (fin r)⌋₊ e.after.disk.boundary ρ e.after.frame.active := by
  have hv := A.valid j _ hj
  obtain ⟨z, e, s, runs, hjmp, hd, hs, h1, h2, ⟨ρ, h3, h4⟩, -⟩ := P1648.face_read hj hr hv
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace hjmp.2
  have hf : requestStep x P (mosaicRequests h) m r.address (.beforeJump j) = firstAt x P m (mosaicRequests h) j := by
    simp [requestStep, show designatedStep x P (mosaicRequests h) m r.address j = _ from (jump_step hj (ring_jump hr).1 hv).1]
  obtain ⟨hz, he⟩ : mosaicState x r.address (requestStep x P (mosaicRequests h) m r.address (.beforeJump j)) = some z ∧
    (mosaicTrace x r.address)[requestStep x P (mosaicRequests h) m r.address (.beforeJump j)]? = some e := hjmp
  obtain ⟨z', hz', hpe, -⟩ := step_data hcn he
  cases hz.symm.trans hz'
  have hF := P1172.event_face hpe hs
  have hp := P656.valid_perimeter hpe.1
  simp only [S08.SideLengths.perimeter] at hp
  rw [cuts_eq r hr, hb] at h1 h4
  rw [cuts_eq r hr] at h2
  have h0 : ⌊(runs.length : ℝ) * mosaicTime m .start⌋₊ = 0 := by simp [mosaicTime]
  simp only [h0, Nat.sub_zero] at h1 h4
  refine ⟨e, s, runs, ρ, hf ▸ he, hs, h1, h2, ?_, P656.boundary_nodup _ hpe.2.1.1, h3, fun h => ((P1646.Gap5_of.2 x r.address _ z e s runs hz he hs).2.2 h), ?_⟩
  · rw [P656.boundary_length]
    have := hF.2.2.1; omega
  · rw [labels, h4]
    refine (filter_fst _ fun v => decide (v ∈ e.after.disk.boundary)).trans ?_
    rw [List.zipIdx_map_fst]
    congr 1
    split_ifs <;> rfl

/-- `P1800.ring_side` for a chunk or a whole ring which begins at the start. -/
theorem side_ring (hx : c.Realized x P m) {j i : ℕ} {r : MosaicRequest} (hj : (P865.reqs c)[j]? = some r) (hr : isRing r = true) (hb : beg r = .start)
    (hw : Wide (rowAt x P c.key.requests m (j, true, 0))) (hi : i < (mosaicRequests c.key.requests).length) {e}
    (he : (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) j]? = some e) (hh : (labels x P c.key.requests m (i, false, 0)).head? = some e.after.frame.active) :
    SameHead (rowAt x P c.key.requests m (j, true, 0)) (rowAt x P c.key.requests m (i, false, 0)) ↔ e.step.side = .left := by
  obtain ⟨e', s, runs, ρ, h1, h2, O⟩ := outer_ring (adm_of hx.1) hj hr hb
  cases he.symm.trans h1
  have m1 : labels x P c.key.requests m (j, true, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem (jump_index hj) true (.inl rfl))
  have m2 : labels x P c.key.requests m (i, false, 0) ∈ allLabels x P c.key.requests m := labels_mem (port_mem hi false (.inl rfl))
  obtain ⟨y, z, h3, h4, h5⟩ := wide_out m1 hw
  rw [rowAt, rowAt, same_head m1 m2 h3 hh, O.head h3 h4 h5, h2]; rfl

/-- A good realization of a code. -/
structure Model (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  real : c.Realized x P m
  sit : P1514.Sit x P (P865.reqs c) m
  loose : Loose x P (P865.reqs c) m
  distinct : P2123.Distinct m
  /-- The first slices are long. -/
  long : ∀ (j : ℕ) (r : MosaicRequest), (P865.reqs c)[j]? = some r → isRing r = true → ∀ (e : PeelEvent (ST1.representative x.2.1.1.1)) side runs,
    (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) j]? = some e → e.step = .face side runs → 4 ≤ ⌊(runs.length : ℝ) * mosaicTime m (fin r)⌋₊

/-- The slices on the ring of i at the good realization are on the ring of i at every realization. -/
theorem Model.same {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) {i l : ℕ} {n : S12.Address} (h0 : i ∈ rings (P865.reqs c) n)
    (hl : l ∈ ringOf x₀ P₀ m₀ (P865.reqs c) n i) (hx : c.Realized x P m) : firstAt x P m (P865.reqs c) l = firstAt x P m (P865.reqs c) i := by
  have e := P2123.ring_code (adm_of M.real.1) M.sit M.distinct M.real.1.1.2.2 (adm_of hx.1) hx.1.1.2.2 h0
  rw [← e] at hl
  exact (Finset.mem_filter.1 hl).2

/-- One slice of the ring begins at the start, by its text. -/
theorem Model.start {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) {i : ℕ} {r : MosaicRequest} (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) :
    ∃ (j : ℕ) (rj : MosaicRequest), (P865.reqs c)[j]? = some rj ∧ isRing rj = true ∧ rj.address = r.address ∧ beg rj = .start ∧
      j ∈ ringOf x₀ P₀ m₀ (P865.reqs c) r.address i := by
  have A : Adm x₀ P₀ (P865.reqs c) m₀ := adm_of M.real.1
  have h0 : i ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨_, e, _, side, runs, -, he, -, -, -, hs, l0, l1, -⟩ := ring_read hr (A.valid i r hi)
  rw [← firstAt_eq hi] at he
  obtain ⟨j, rj, j1, j2, j3, j4, j5, -⟩ := ring_full A h0 he hs (o := 0) (by omega)
  have hj : j ∈ ringOf x₀ P₀ m₀ (P865.reqs c) r.address i := Finset.mem_filter.2 ⟨mem_rings.2 ⟨rj, j1, j2, j3⟩, j4⟩
  refine ⟨j, rj, j1, j2, j3, ?_, hj⟩
  rcases (P2123.good_closed A M.sit M.distinct M.real.1.1.2.2 h0).1.prev j hj rj j1 with h | ⟨l, hl, rl, e1, -, -, h⟩
  · exact h
  · exfalso
    obtain ⟨r2, e2, -, -, -, o1, -⟩ := P2123.slice_read A he hs hj
    obtain rfl := Option.some.inj (j1.symm.trans e2)
    obtain ⟨r3, e3, -, -, -, -, o2, o3, -⟩ := P2123.slice_read A he hs hl
    obtain rfl := Option.some.inj (e1.symm.trans e3)
    rw [h, ← o1] at o2
    omega

/-- The row of the first slice is wide. -/
theorem Model.wide {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) {j : ℕ} {rj : MosaicRequest} (j1 : (P865.reqs c)[j]? = some rj) (j2 : isRing rj = true)
    (hb : beg rj = .start) (hx : c.Realized x P m) : Wide (rowAt x P c.key.requests m (j, true, 0)) := by
  rw [rows_same hx M.real (port_mem (jump_index j1) true (.inl rfl))]
  obtain ⟨e, s, runs, ρ, g1, g2, O⟩ := outer_ring (adm_of M.real.1) j1 j2 hb
  obtain ⟨y, hy, z, hz, hne⟩ := O.two (M.long j rj j1 j2 e s runs g1 g2)
  exact wide_nodup (labels_mem (port_mem (jump_index j1) true (.inl rfl))) O.nd hy hz hne

/-- **The ring of a request in the text**: two rows which show its side at every realization. -/
theorem Model.rows {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) {i : ℕ} {r : MosaicRequest} (hi : (P865.reqs c)[i]? = some r) (hr : isRing r = true) :
    ∃ j i' : ℕ, j < (mosaicRequests c.key.requests).length ∧ i' < (mosaicRequests c.key.requests).length ∧
      ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks) (e : PeelEvent (ST1.representative x.2.1.1.1)), c.Realized x P m →
        (mosaicTrace x r.address)[firstAt x P m (P865.reqs c) i]? = some e →
        (SameHead (rowAt x P c.key.requests m (j, true, 0)) (rowAt x P c.key.requests m (i', false, 0)) ↔ e.step.side = .left) := by
  have h0 : i ∈ rings (P865.reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨j, rj, j1, j2, j3, j4, hj⟩ := M.start hi hr
  obtain ⟨i', k, hk, hn⟩ := next_of (adm_of M.real.1) M.sit M.loose hi hr
  obtain ⟨rk, k1, k2, k3⟩ := mem_rings.1 (Finset.mem_filter.1 hk).1
  have hlt : i' < (mosaicRequests c.key.requests).length := by rcases hn with ⟨_, h⟩ | h <;> exact jump_index h
  refine ⟨j, i', jump_index j1, hlt, fun x P m e hx he => ?_⟩
  refine side_ring hx j1 j2 j4 (M.wide j1 j2 j4 hx) hlt (by rw [j3, M.same h0 hj hx]; exact he) ?_
  exact next_head hx k1 (ring_jump k2).1 k3 hn (by rw [M.same h0 hk hx]; exact he)

/-- **Sides**: `P1800.side_of` without normality. -/
theorem Model.side {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (P865.reqs c)[i]? = some r)
    (hr : r.isJump = true) : (P866.jumpEvent c x P m i).map (·.step.side) = (P866.jumpEvent c x' P' m' i).map (·.step.side) := by
  obtain ⟨-, e, h1, -, h2⟩ := jump_event hx hi hr
  obtain ⟨-, e', h1', -, h2'⟩ := jump_event hx' hi hr
  rw [h1, h1', Option.map_some, Option.map_some]
  suffices h : e.step.side = .left ↔ e'.step.side = .left by
    cases a : e.step.side <;> cases b : e'.step.side <;> simp_all
  have ring : isRing r = true → (e.step.side = .left ↔ e'.step.side = .left) := by
    intro hg
    obtain ⟨j, i', hj, hi', key⟩ := M.rows hi hg
    rw [← key x P m e hx h2, ← key x' P' m' e' hx' h2', rows_same hx hx' (port_mem hj true (.inl rfl)), rows_same hx hx' (port_mem hi' false (.inl rfl))]
  cases r with
  | bridge n κ => rw [← bridge_side hx hi h2, ← bridge_side hx' hi h2', rows_same hx hx' (port_mem (jump_index hi) false (.inl rfl))]
  | face n κ => exact ring rfl
  | chunk n κ t u => exact ring rfl
  | _ => cases hr

/-- `K16.right_same` without normality. -/
theorem Model.right {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (P865.reqs c)[i]? = some r)
    (h : FoundRight (readMosaicPiece x P (P865.reqs c) m i r)) : FoundRight (readMosaicPiece x' P' (P865.reqs c) m' i r) := by
  unfold FoundRight at h ⊢
  rw [P865.request_eq] at h ⊢
  have key : r.isJump = true → (∃ e ∈ (readMosaicPiece x P (P865.reqs c) m i r).events, e.step.side = .right) →
      ∃ e ∈ (readMosaicPiece x' P' (P865.reqs c) m' i r).events, e.step.side = .right := by
    rintro hr ⟨e, he, hs⟩
    obtain ⟨e1, h1, h2⟩ := K16.jump_one hx hi hr
    obtain ⟨e2, h3, h4⟩ := K16.jump_one hx' hi hr
    rw [h1, List.mem_singleton] at he
    subst he
    have := M.side hx hx' hi hr
    rw [h2, h4] at this
    refine ⟨e2, by rw [h3]; exact List.mem_singleton_self _, ?_⟩
    rw [← hs]
    exact (Option.some.inj this).symm
  cases r <;> first | exact h.elim | exact key rfl h

/-- **The entries `FoundRight` of the tables of a code with a good realization.** -/
theorem Model.link {x₀ P₀ m₀} (M : Model c x₀ P₀ m₀) (hx : c.Realized x P m) (hx' : c.Realized x' P' m') (i : ℕ) :
    (linkAt c x P m i i).1 = (linkAt c x' P' m' i i).1 := by
  unfold linkAt
  rw [show (finiteMosaicPieces x P c.key.requests m)[i]? = _ from P865.pieces_get x P c.key.requests m i,
    show (finiteMosaicPieces x' P' c.key.requests m')[i]? = _ from P865.pieces_get x' P' c.key.requests m' i]
  unfold pieceAt
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none => rfl
  | some r => exact decide_eq_decide.2 ⟨M.right hx hx' hi, M.right hx' hx hi⟩

end CriticalFK.P2134
