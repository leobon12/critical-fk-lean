import CriticalFK.P2092Scene

/-! P2092: the words of the readers, piece by piece. -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)
open P1986 (wl)

variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ} {ι : S12.Address → ℕ} {B : ℕ → Blueprint} {W : ℕ → Views}

/-- First step of the piece number j in x_i. -/
def begOf (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (i j : ℕ) : ℕ :=
  ((requests c)[j]?.map fun r => (pieceOf c (X i) (Q i) (M i) j r).first).getD 0

/-- The word of the piece number j in B_i. -/
def cutW (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (B : ℕ → Blueprint) (a : S12.Address) (j i : ℕ) : List F14.Step :=
  ((((B i).sheet a).steps.drop (placeOf c (Q i) (M i) (X i) (mineOf c Q M X i) a (begOf c Q M X i j))).take (wide c (mineOf c Q M X i) j)).map Prod.fst

/-- The word of the piece number j in the blueprint of k'_i. -/
def twinW (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (σ : ℕ → F14.Side) (a : S12.Address) (j i : ℕ) :
    List F14.Step := (pieceWord c (Q i) (M i) (X i) (K i) σ a j).map Prod.fst

theorem one_step {α : Type} {l : List α} {n : ℕ} {e : α} (h : l[n]? = some e) : (l.drop n).take 1 = [e] := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons h1, h2]; rfl

theorem side_vals (F : ∀ i, Sound c (K i)) {n : ℕ} (hn : n < c.key.schema.sweeps) (t : F14.Side) (l : ℕ → List F14.Step) (h : ∀ i, (l i).map S08.forgetStep = keyWord c (K i) n) (i : ℕ) :
    part t (l i) = val c (K i) (match t with | .left => .sweepLeft n | .right => .sweepRight n) := by
  rw [part_ends, h i, (F i).ends n hn]
  cases t <;> rfl

/-- One step whose increment is in the group. -/
theorem words_one {T : Set Pair} (D : Duo T) {t : F14.Side} {e e' : ℕ → F14.Step} (h1 : ∀ i, (e i).side = t) (h2 : ∀ i, (e' i).side = t)
    (h3 : (fun i => (e i).increment, fun i => (e' i).increment) ∈ T) (h4 : ∀ᶠ i in atTop, Real [e' i]) : Words T (fun i => [e i]) fun i => [e' i] := by
  have key : ∀ u, (fun i => part u [e i], fun i => part u [e' i]) ∈ T := fun u => by
    simp only [part_one, h1, h2]
    by_cases h : t = u
    · simpa only [ite_eq_left h] using h3
    · simpa only [ite_eq_right h] using D.const 0
  refine ⟨h4, key, fun u => ?_⟩
  simp only [dip_one]
  exact D.min_mem (D.const 0) (key u)

namespace Scene
variable (H : Scene c Q Q' M X K s σ β L ι B W)
include H

theorem beg_width {a : S12.Address} (ha : a ∈ callers c) {q j : ℕ} (hq : (L a)[q]? = some j) (i : ℕ) (k' : RawChartKey c) :
    placeOf c (Q i) (M i) (X i) k' a (begOf c Q M X i j) = width c k' ((L a).take q) := by
  obtain ⟨r, h1, -⟩ := ((H.site i).row a ha).kind j (List.mem_of_getElem? hq)
  have := (((H.site i).row a ha).first q j r hq h1).2 k'
  simpa [begOf, h1] using this

/-- The steps of B_i. -/
theorem left_all {a : S12.Address} (ha : a ∈ callers c) (i : ℕ) : ((B i).sheet a).steps.map Prod.fst = (L a).flatMap fun j => cutW c Q M X B a j i := by
  refine word_eq (w := wide c (mineOf c Q M X i)) ?_ fun q j hq => ?_
  · rw [List.length_map, (H.drawn i).length a ha]
    exact ((H.site i).row a ha).stop.2 _
  · rw [cutW, H.beg_width ha hq]; simp only [width, List.map_take, List.map_drop]

theorem cut_length {a : S12.Address} (ha : a ∈ callers c) (i : ℕ) : ∀ j ∈ L a, (cutW c Q M X B a j i).length = wide c (mineOf c Q M X i) j := by
  intro j hj
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hj
  have h1 : (((B i).sheet a).steps).length = width c (mineOf c Q M X i) (L a) := ((H.drawn i).length a ha).trans (((H.site i).row a ha).stop.2 _)
  have h2 : width c (mineOf c Q M X i) ((L a).take q) + wide c (mineOf c Q M X i) j ≤ width c (mineOf c Q M X i) (L a) := by
    obtain ⟨hn, hv⟩ := List.getElem?_eq_some_iff.1 hq
    have h3 : (L a).take (q + 1) = (L a).take q ++ [j] := by rw [List.take_add_one, hq]; rfl
    rw [← width_snoc, ← h3]
    conv_rhs => rw [← List.take_append_drop (q + 1) (L a)]
    simp only [width, List.map_append, List.sum_append]; omega
  rw [cutW, H.beg_width ha hq, List.length_map, List.length_take, List.length_drop]; omega

/-- A sweep. -/
theorem words_sweep {a : S12.Address} {j t u} (h : (requests c)[j]? = some (.sweep a t u)) (A : Set ℕ) :
    Words (Group c A (mineOf c Q M X) K) (cutW c Q M X B a j) (twinW c Q M X K σ a j) := by
  have hlt : sweepRank (requests c) j < c.key.schema.sweeps := (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isSweep _ h rfl)).1
  have h1 : ∀ i, (cutW c Q M X B a j i).map S08.forgetStep = keyWord c (mineOf c Q M X i) (sweepRank (requests c) j) := fun i => by
    have := (H.drawn i).word j a t u h
    rw [cutW, Site.wide_sweep h, List.map_map, begOf, h]
    exact this
  have h2 : ∀ i, (twinW c Q M X K σ a j i).map S08.forgetStep = keyWord c (K i) (sweepRank (requests c) j) := fun i => by
    rw [twinW, word_sweep h, List.map_map]; exact sweep_forget H.tan.run.sep (H.tan.sound i) _
  refine ⟨H.tan.fit.mono fun i F e he s runs hs => ?_, fun t => ?_, fun t => ?_⟩
  · rw [twinW, word_sweep h] at he
    obtain ⟨e', h3, rfl⟩ := List.mem_map.1 he
    exact (sweep_fair H.tan.run.sep F.sound F.one F.fine _ e' h3).real s runs hs
  · simp only [side_vals H.tan.mine hlt t _ h1, side_vals H.tan.sound hlt t _ h2]
    refine val_mem H.tan.nodup A _ _ ?_ ?_
    · cases t <;> exact P881.key_mem h (by simp [requestCoordinates]) nofun
    · cases t <;> exact fun _ _ => nofun
  · simp only [dip_forget, h1, h2]
    exact dip_mem A _ _ hlt _

/-- A bridge. -/
theorem cut_bridge {a : S12.Address} {j ε} (h : (requests c)[j]? = some (.bridge a ε)) (i : ℕ) :
    cutW c Q M X B a j i = [.bridge (σ j) (val c (mineOf c Q M X i) (.bridge j)).toNat] := by
  obtain ⟨l, e, t, n, n', f, h1, h2, h3, h4, h5⟩ := (H.drawn i).bridge j a ε h
  have h6 := P1921.piece_desig (H.site i).st h rfl
  have h7 : (pieceOf c (X i) (Q i) (M i) j (.bridge a ε)).first = l := Option.some.inj (h6.symm.trans h1)
  have h8 := (H.site i).side j _ e h rfl (by rw [h7]; exact h2)
  rw [h3] at h8
  have h8 : t = σ j := h8
  rw [cutW, Site.wide_jump h rfl, begOf, h]
  simp only [Option.map_some, Option.getD_some]
  rw [h7, one_step h4, ← h5, ← h8]; rfl

theorem words_bridge {a : S12.Address} {j ε} (h : (requests c)[j]? = some (.bridge a ε)) (A : Set ℕ) :
    Words (Group c A (mineOf c Q M X) K) (cutW c Q M X B a j) (twinW c Q M X K σ a j) := by
  have e1 : cutW c Q M X B a j = fun i => [.bridge (σ j) (val c (mineOf c Q M X i) (.bridge j)).toNat] := funext (H.cut_bridge h)
  have e2 : twinW c Q M X K σ a j = fun i => [.bridge (σ j) (val c (K i) (.bridge j)).toNat] := funext fun i => by rw [twinW, word_bridge h]; rfl
  rw [e1, e2]
  have D := H.tan.duo A
  refine words_one D (fun _ => rfl) (fun _ => rfl) ?_ (.of_forall fun i e he s runs hs => ?_)
  · simp only [F14.Step.increment]
    exact D.shift (D.neg (D.nat_mem (H.tan.bridge_tied A h))) (-2)
  · rw [List.mem_singleton.1 he] at hs; cases hs

/-- The slices of the ring of the jump j. -/
def ringOf (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (a : S12.Address) (i j : ℕ) : Finset ℕ :=
  ringAt c (Q i) (M i) (X i) a (begOf c Q M X i j)

omit H in
theorem ringOf_get {a : S12.Address} {i j j' : ℕ} (h : j' ∈ ringOf c Q M X a i j) : ∃ r, (requests c)[j']? = some r ∧ P865.isRing r = true ∧ r.address = a :=
  let ⟨r, h1, h2, h3, _⟩ := (Finset.mem_filter.1 h).2; ⟨r, h1, h2, h3⟩

/-- It is the same in all charts. -/
theorem ringOf_eq {j r} (h : (requests c)[j]? = some r) (hr : r.isJump = true) (i : ℕ) : ringOf c Q M X r.address i j = ringOf c Q M X r.address 0 j := by
  have key : ∀ i, ringOf c Q M X r.address i j = P1986.ringSet c (Q i) (M i) (X i) r.address j := fun i => by
    ext j'
    simp only [ringOf, ringAt, P1986.ringSet, Finset.mem_filter, P865.mem_rings, Finset.mem_range]
    have e : P865.firstAt (X i) (Q i) (M i) (requests c) j = begOf c Q M X i j := by rw [P865.firstAt_eq h, begOf, h]; rfl
    constructor
    · rintro ⟨-, r', h1, h2, h3, h4⟩
      refine ⟨⟨r', h1, h2, h3⟩, ?_⟩
      have h5 := P1921.piece_desig (H.site i).st h1 (P1986.jump_of_ring h2)
      rw [h3, h4] at h5
      rw [e, P865.firstAt_eq h1]; exact (Option.some.inj h5).symm
    · rintro ⟨⟨r', h1, h2, h3⟩, h4⟩
      refine ⟨(List.getElem?_eq_some_iff.1 h1).1, r', h1, h2, h3, ?_⟩
      have h5 := P1921.piece_desig (H.site i).st h1 (P1986.jump_of_ring h2)
      rw [h3] at h5
      rw [h5, ← e, ← h4, P865.firstAt_eq h1]
  rw [key, key]; exact H.tan.run.ringSet_eq h hr i 0

/-- A ring in B_i. -/
theorem cut_ring {j r} (h : (requests c)[j]? = some r) (hr : P865.isRing r = true) (i : ℕ) : ∃ runs, cutW c Q M X B r.address j i = [.face (σ j) runs] ∧
    RingDrawn c (Q i) (M i) (X i) (mineOf c Q M X i) (ringOf c Q M X r.address i j) runs := by
  obtain ⟨l, e, t, runs, runs', f, h1, h2, h3, h4, h5⟩ := (H.drawn i).ring j r h hr
  have hj := P1986.jump_of_ring hr
  have h6 := P1921.piece_desig (H.site i).st h hj
  have h7 : (pieceOf c (X i) (Q i) (M i) j r).first = l := Option.some.inj (h6.symm.trans h1)
  have h8 := (H.site i).side j _ e h hj (by rw [h7]; exact h2)
  rw [h3] at h8
  have h8 : t = σ j := h8
  have h9 : begOf c Q M X i j = l := by rw [begOf, h]; exact h7
  refine ⟨runs', ?_, by rw [ringOf, h9]; exact h5⟩
  rw [cutW, Site.wide_jump h hj, h9, one_step h4, ← h8]; rfl

theorem twin_ring {j r} (h : (requests c)[j]? = some r) (hr : P865.isRing r = true) (i : ℕ) :
    twinW c Q M X K σ r.address j i = [.face (σ j) (ringRuns c (Q i) (M i) (X i) (K i) (ringOf c Q M X r.address i j))] := by
  rw [twinW, word_ring h hr (P1921.piece_desig (H.site i).st h (P1986.jump_of_ring hr)), ringOf, begOf, h]; rfl

/-- The lengths of a ring, counted from outside at its caller, from inside at its children. -/
theorem ring_ties {j r} (h : (requests c)[j]? = some r) (hr : P865.isRing r = true) : ∃ f f' : ℕ → List ℕ,
    cutW c Q M X B r.address j = (fun i => [.face (σ j) (f i)]) ∧ twinW c Q M X K σ r.address j = (fun i => [.face (σ j) (f' i)]) ∧
    (∀ᶠ i in atTop, 0 < (f' i).length) ∧
    (∀ A : Set ℕ, (∀ j' ∈ ringOf c Q M X r.address 0 j, chunkRank (requests c) j' ∉ A) → Tied (Group c A (mineOf c Q M X) K) (fun i => (f i).length) fun i => (f' i).length) ∧
    ∀ A : Set ℕ, (∀ j' ∈ ringOf c Q M X r.address 0 j, chunkRank (requests c) j' ∈ A) → Tied (Group c A (mineOf c Q M X) K) (fun i => (f i).sum) fun i => (f' i).sum := by
  choose f h1 h2 using H.cut_ring h hr
  have hj := P1986.jump_of_ring hr
  have e := H.ringOf_eq h hj
  have h3 : ∀ᶠ i in atTop, RingDrawn c (Q i) (M i) (X i) (K i) (ringOf c Q M X r.address i j) (ringRuns c (Q i) (M i) (X i) (K i) (ringOf c Q M X r.address i j)) :=
    H.tan.fit.mono fun i F => ((H.site i).ring_word F r.address _).1
  have ap : ∀ i, Apart c (Q i) (M i) (X i) (ringOf c Q M X r.address i j) := fun i => ring_apart (H.site i).draft _ _
  refine ⟨f, _, funext h1, funext (H.twin_ring h hr), ?_, fun A hA => ?_, fun A hA => ?_⟩
  · filter_upwards [h3, H.tan.fit] with i h4 F
    rw [h4.length]
    have h5 : j ∈ ringOf c Q M X r.address i j := by
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h).1, r, h, hr, rfl, ?_⟩
      rw [begOf, h]; exact P1921.piece_desig (H.site i).st h hj
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i' => outerOf c (K i) i') (fun _ _ => Nat.zero_le _) h5)
    have h6 : 1 ≤ val c (K i) (.outer (chunkRank (requests c) j)) := (F.outer j r h (P865.chunk_of_ring hr)).1
    change 0 < (val c (K i) (.outer (chunkRank (requests c) j))).toNat
    omega
  · refine H.tan.ring_out A (ringOf c Q M X r.address 0 j) (fun j' hj' => ?_) (h3.mono fun i hi => ⟨?_, ?_⟩)
    · obtain ⟨r', g1, g2, -⟩ := ringOf_get hj'
      exact ⟨r', g1, P865.chunk_of_ring g2, hA j' hj'⟩
    · rw [← e i]; exact (h2 i).length
    · rw [hi.length, e i]
  · refine H.tan.ring_in A (ringOf c Q M X r.address 0 j) (fun j' hj' => ?_) (h3.mono fun i hi => ⟨?_, ?_⟩)
    · obtain ⟨r', g1, g2, -⟩ := ringOf_get hj'
      exact ⟨r', g1, P865.chunk_of_ring g2, hA j' hj'⟩
    · rw [← e i]; exact ring_total (ap i) (h2 i)
    · rw [ring_total (ap i) hi, e i]

theorem words_ring {j r} (h : (requests c)[j]? = some r) (hr : P865.isRing r = true) {A : Set ℕ} (hA : ∀ j' ∈ ringOf c Q M X r.address 0 j, chunkRank (requests c) j' ∉ A) :
    Words (Group c A (mineOf c Q M X) K) (cutW c Q M X B r.address j) (twinW c Q M X K σ r.address j) := by
  obtain ⟨f, f', h1, h2, h3, h4, -⟩ := H.ring_ties h hr
  rw [h1, h2]
  refine words_one (H.tan.duo A) (fun _ => rfl) (fun _ => rfl) ?_ (h3.mono fun i hi e he s runs hs => ?_)
  · simp only [F14.Step.increment, sub_eq_add_neg]
    exact (H.tan.duo A).shift (h4 A hA) (-2)
  rw [List.mem_singleton.1 he] at hs; cases hs; exact hi

end Scene
end CriticalFK.P2092
