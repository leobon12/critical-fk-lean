import CriticalFK.P1695Plan
import CriticalFK.P1694Slots
import CriticalFK.P1694Eval

/-! P1788: slots of one finite caller. Which slots leave the boundary at a step, how many leave at steps whose side lengths are close to each other, and
which slots a sweep and a terminal consume. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1788
open I01 S08 P965 P1645 P1647 P1694

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- The slot u leaves the boundary of the caller n at step k. -/
def Leaves (x : PalmSample) (n : S12.Address) (k u : ℕ) : Prop :=
  ∃ z w, mosaicState x n k = some z ∧ mosaicState x n (k + 1) = some w ∧ u ∈ z.disk.boundary ∧ u ∉ w.disk.boundary

theorem state_lengths (hc : mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z) :
    P661.callerSides x.2.1 c l = z.frame.lengths := by
  have h1 := P1374.state_length (by rw [hz]; rfl)
  cases l with
  | zero =>
    rw [P874.requestState_zero hc] at hz
    cases hz
    simp [P661.callerSides]; rfl
  | succ k =>
    obtain ⟨e, h2⟩ : ∃ e, (mosaicTrace x n)[k]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    rw [P874.requestState_succ hc h2] at hz
    cases hz
    rw [P874.requestTrace_eq hc] at h1 h2
    simp only [P661.callerSides, List.length_cons, List.length_map, Nat.add_sub_cancel, min_eq_left h1, List.getElem?_cons_succ, List.getElem?_map, h2,
      Option.map_some, Option.getD_some]

theorem side_get (hc : mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z) (s : F14.Side) :
    (P661.callerSides x.2.1 c l).get s = (z.frame.sideList s).length := by
  rw [state_lengths hc hz]; cases s <;> rfl

theorem state_ex (hc : mosaicCaller x n = some c) {l : ℕ} (h : l ≤ (mosaicTrace x n).length) : ∃ z, mosaicState x n l = some z := by
  cases l with
  | zero => exact ⟨_, P874.requestState_zero hc⟩
  | succ k => exact ⟨_, P874.requestState_succ hc (List.getElem?_eq_getElem (show k < _ by omega))⟩

theorem target_stays (hc : mosaicCaller x n = some c) {l l' : ℕ} (h0 : 0 < (mosaicTrace x n).length) {z w} (hz : mosaicState x n l = some z)
    (hw : mosaicState x n l' = some w) : z.frame.target ∈ w.disk.boundary := by
  have h1 := P874.requestState_zero hc
  rw [target_state hc h1 hz, ← target_state hc h1 hw]
  exact (mem_boundary (valid_state hc h0 hw)).2 (.inr (.inl rfl))

/-- A slot is still there after N steps, or it left at one step before. -/
theorem stays_or_leaves (hc : mosaicCaller x n = some c) {N : ℕ} {w} (hw : mosaicState x n N = some w) {u : ℕ} (hu : u ∈ c.disk.boundary) :
    u ∈ w.disk.boundary ∨ ∃ k < N, Leaves x n k u := by
  induction N generalizing w with
  | zero => rw [P874.requestState_zero hc] at hw; cases hw; exact .inl hu
  | succ k ih =>
    obtain ⟨z, hz⟩ := state_ex hc (l := k) (by have := P1374.state_length (by rw [hw]; rfl); omega)
    rcases ih hz with h | ⟨k', h1, h2⟩
    · by_cases h3 : u ∈ w.disk.boundary
      · exact .inl h3
      · exact .inr ⟨k, by omega, z, w, hz, hw, h, h3⟩
    · exact .inr ⟨k', by omega, h2⟩

/-- A slot of a state which leaves later stands on a side at a height between the lengths of this side around the step at which it leaves. -/
theorem leaves_height (hc : mosaicCaller x n = some c) {A k u : ℕ} (hA : A ≤ k) {y} (hy : mosaicState x n A = some y) (hu : u ∈ c.disk.boundary)
    (hl : Leaves x n k u) : u = y.frame.active ∨ ∃ s, ∃ h : ℕ, (y.frame.sideList s)[h]? = some u ∧
      min ((P661.callerSides x.2.1 c k).get s) ((P661.callerSides x.2.1 c (k + 1)).get s) ≤ h := by
  obtain ⟨z, w, hz, hw, h1, h2⟩ := hl
  have h0 : 0 < (mosaicTrace x n).length := by have := P1374.state_length (l := k + 1) (n := n) (x := x) (by rw [hw]; rfl); omega
  have huy : u ∈ y.disk.boundary := P866.slot_between hc (Nat.zero_le _) hA (P874.requestState_zero hc) hy hz hu h1
  rcases (mem_boundary (valid_state hc h0 hy)).1 huy with h | h | ⟨s, h, hs⟩
  · exact .inl h
  · exact absurd (h ▸ target_stays hc h0 hy hw) h2
  · refine .inr ⟨s, h, hs, ?_⟩
    have hi : (y.frame.sideList s).idxOf u = h := by
      obtain ⟨q1, q2⟩ := List.getElem?_eq_some_iff.1 hs
      rw [← q2]; exact (side_nodup (valid_state hc h0 hy).2.1 s).1.idxOf_getElem _ q1
    rw [side_get hc hz, side_get hc hw]
    rcases P866.height_kept hc hA hy hz (List.mem_of_getElem? hs) h1 huy with ⟨h3, h4⟩ | ⟨-, h4⟩
    · by_contra hlt
      rw [hi] at h4
      have h5 : (z.frame.sideList s)[h]? = some u := by rw [← h4]; exact List.getElem?_idxOf h3
      have h6 : h < low x n k (k + 1) s := by
        obtain ⟨i, i1, i2, i3⟩ : ∃ i, k ≤ i ∧ i ≤ k + 1 ∧ low x n k (k + 1) s = sideLen x n i s := by
          have h7 : {r | ∃ i, k ≤ i ∧ i ≤ k + 1 ∧ r = sideLen x n i s}.Nonempty := ⟨_, k, le_rfl, Nat.le_succ k, rfl⟩
          exact Nat.sInf_mem h7
        rw [i3]
        obtain rfl | rfl : i = k ∨ i = k + 1 := by omega
        · rw [sideLen_eq hz]; omega
        · rw [sideLen_eq hw]; omega
      exact h2 ((mem_boundary (valid_state hc h0 hw)).2 (.inr (.inr ⟨s, h, side_new hc h0 (Nat.le_succ k) hz hw h5 h6⟩)))
    · omega

/-- **Few slots leave at steps with almost equal side lengths.** -/
theorem window_count (hc : mosaicCaller x n = some c) (K : Set ℕ) (ℓ : F14.Side → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hK : ∀ k ∈ K, k < (mosaicTrace x n).length ∧ ∀ s, |((P661.callerSides x.2.1 c k).get s : ℝ) - ℓ s| ≤ r ∧
      |((P661.callerSides x.2.1 c (k + 1)).get s : ℝ) - ℓ s| ≤ r) :
    ((c.disk.boundary.toFinset.filter fun u => ∃ k ∈ K, Leaves x n k u).card : ℝ) ≤ 4 * r + 1 := by
  by_cases hne : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp only [mem_empty_iff_false, false_and, exists_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    positivity
  have hA := Nat.sInf_mem hne
  obtain ⟨y, hy⟩ := state_ex hc (hK _ hA).1.le
  let R : F14.Side → Finset ℕ := fun s => (Finset.Ico ⌈ℓ s - r⌉₊ (y.frame.sideList s).length).image fun h => (y.frame.sideList s)[h]?.getD 0
  have hR : ∀ s, ((R s).card : ℝ) ≤ 2 * r := fun s => by
    have h1 : (R s).card ≤ (y.frame.sideList s).length - ⌈ℓ s - r⌉₊ := Finset.card_image_le.trans (by rw [Nat.card_Ico])
    have h2 := (abs_le.1 ((hK _ hA).2 s).1).2
    rw [side_get hc hy] at h2
    have h3 := Nat.le_ceil (ℓ s - r)
    rcases Nat.le_total ⌈ℓ s - r⌉₊ (y.frame.sideList s).length with h4 | h4
    · have h5 : ((R s).card : ℝ) ≤ (y.frame.sideList s).length - ⌈ℓ s - r⌉₊ := by rw [← Nat.cast_sub h4]; exact_mod_cast h1
      linarith
    · have h5 : (R s).card = 0 := by omega
      rw [h5, Nat.cast_zero]; positivity
  have hsub : (c.disk.boundary.toFinset.filter fun u => ∃ k ∈ K, Leaves x n k u) ⊆ insert y.frame.active (R .left ∪ R .right) := by
    intro u hu
    obtain ⟨h1, k, hk, h2⟩ := Finset.mem_filter.1 hu
    rcases leaves_height hc (Nat.sInf_le hk) hy (List.mem_toFinset.1 h1) h2 with h | ⟨s, h, h3, h4⟩
    · exact Finset.mem_insert.2 (.inl h)
    · refine Finset.mem_insert.2 (.inr ?_)
      have h5 : u ∈ R s := Finset.mem_image.2 ⟨h, Finset.mem_Ico.2 ⟨Nat.ceil_le.2 ?_, (List.getElem?_eq_some_iff.1 h3).1⟩, by rw [h3]; rfl⟩
      · cases s
        · exact Finset.mem_union_left _ h5
        · exact Finset.mem_union_right _ h5
      · have h6 : (min (((P661.callerSides x.2.1 c k).get s : ℕ) : ℝ) ((P661.callerSides x.2.1 c (k + 1)).get s : ℕ)) ≤ h := by exact_mod_cast h4
        have h7 := (abs_le.1 ((hK k hk).2 s).1).1
        have h8 := (abs_le.1 ((hK k hk).2 s).2).1
        exact (le_min (by linarith) (by linarith)).trans h6
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  have h2 : ((c.disk.boundary.toFinset.filter fun u => ∃ k ∈ K, Leaves x n k u).card : ℝ) ≤ (R .left).card + (R .right).card + 1 := by exact_mod_cast h1
  linarith [hR .left, hR .right]

/-- **The slots which leave at one step**: two slots, and at a bridge the boundary of the detached disk. -/
theorem step_leaves (hc : mosaicCaller x n = some c) {k : ℕ} {ev} (he : (mosaicTrace x n)[k]? = some ev) :
    ∃ p q, ∀ u, Leaves x n k u → u = p ∨ u = q ∨ u ∈ ev.child.boundary ∧ ∃ s j, ev.step = .bridge s j := by
  obtain ⟨z, hz, hev, -, -, hw⟩ := P872.step_data hc he
  have h0 := trace_len he
  have start : ∀ u, Leaves x n k u → u ∉ ev.after.disk.boundary ∧ (u = z.frame.active ∨ ∃ (s : F14.Side) (h : ℕ), (z.frame.sideList s)[h]? = some u) := by
    rintro u ⟨z', w, h1, h2, h3, h4⟩
    cases hz.symm.trans h1
    cases hw.symm.trans h2
    refine ⟨h4, ?_⟩
    rcases (mem_boundary hev.1).1 h3 with h | h | h
    · exact .inl h
    · exact absurd (h ▸ target_stays hc h0 hz hw) h4
    · exact .inr h
  cases hs : ev.step with
  | bridge s j =>
    refine ⟨z.frame.active, (z.frame.sideList s)[(ev.after.frame.sideList s).length + 1]?.getD 0, fun u hu => ?_⟩
    obtain ⟨h1, h2 | ⟨s', h, h2⟩⟩ := start u hu
    · exact .inl h2
    by_cases h3 : u ∈ ev.child.boundary
    · exact .inr (.inr ⟨h3, s, j, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := ((bridge_eats hc h0 hz he hs).2.2.2 s' h u h2).1 (by simp [h1, h3])
      exact .inr (.inl (by rw [h2]; rfl))
  | face s runs =>
    refine ⟨z.frame.active, z.frame.active, fun u hu => ?_⟩
    obtain ⟨h1, h2 | ⟨s', h, h2⟩⟩ := start u hu
    · exact .inl h2
    exfalso
    apply h1
    have hm := List.mem_of_getElem? h2
    refine (P866.slots_boundary hev.2.1 u).1 ((P669.mem_slots _ u s').2 ?_)
    obtain ⟨t, -, ho, hc⟩ := P669.step_cases hev.2.2.1
    by_cases hst : s' = t
    · subst hst
      rcases hc with ⟨j, p, hi, -⟩ | ⟨k', xs, o, -, ha, hl⟩ | ⟨k', xs, o, -, -, hl⟩
      · have := hev.2.2.2.2
        rw [hs, hi] at this; exact this.elim
      · rw [hl]
        rcases List.eq_nil_or_concat (z.frame.sideList s') with h3 | ⟨L, b, h3⟩
        · rw [h3] at hm; simp at hm
        · rw [h3] at hm ha ⊢
          simp only [List.concat_eq_append, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq, List.dropLast_concat,
            List.mem_append, List.mem_singleton] at hm ha ⊢
          rcases hm with hm | hm
          · exact .inr (.inr (.inl hm))
          · exact .inr (.inl (hm.trans ha))
      · rw [hl]; exact .inr (.inr (.inl (List.mem_append_left _ hm)))
    · have : s' = t.other := by cases s' <;> cases t <;> simp_all [F14.Side.other]
      subst this
      rw [ho]; exact .inr (.inr (.inl hm))

/-! What the pieces consume. -/

/-- A piece at the caller n, or at a caller below it, consumes the slot u. -/
def Eaten (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (g : S12.Address) (u : ℕ) : Prop :=
  ∃ (j : ℕ) (r : MosaicRequest) (o : ℕ), (mosaicRequests c.key.requests)[j]? = some r ∧ o < 2 ∧
    (r.address = g ∨ P594.Above g r.address) ∧ u ∈ (chartInterface x P c.key.requests m (j, false, o)).map Prod.fst

theorem above_trans {a b d : S12.Address} (h : P594.Above a b) (h' : P594.Above b d) : P594.Above a d := by
  have h1 := P1163.above_length h
  have h2 := P1163.above_length h'
  rcases h' with ⟨rfl, -⟩ | ⟨h3, h4, h5⟩
  · rcases h with ⟨-, h, -⟩ | ⟨h3, h4, h5⟩
    · exact absurd rfl h
    · exact absurd (List.prefix_nil.1 h4) h3
  · rcases h with ⟨rfl, h6, h7⟩ | ⟨h6, h7, h8⟩
    · refine .inl ⟨rfl, fun h => h3 (List.prefix_nil.1 (h ▸ h4)), ?_⟩
      obtain ⟨r, rfl⟩ := h4
      cases b with
      | nil => exact absurd rfl h3
      | cons i b => exact h7
    · exact .inr ⟨h6, h7.trans h4, fun h => by subst h; exact absurd (h1.trans h2) (lt_irrefl _)⟩

theorem Eaten.up {C : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {f g : S12.Address} {u : ℕ} (h : P594.Above g f) (hu : Eaten C x P m f u) :
    Eaten C x P m g u := by
  obtain ⟨j, r, o, h1, h2, h3, h4⟩ := hu
  refine ⟨j, r, o, h1, h2, .inr ?_, h4⟩
  rcases h3 with rfl | h3
  · exact h
  · exact above_trans h h3

variable {C : FiniteChartCode} {P : ℝ} {m : MosaicMarks}

theorem sweep_eats (hR : C.Realized x P m) (hc : mosaicCaller x n = some c) {j : ℕ} {y y'}
    (hj : (mosaicRequests C.key.requests)[j]? = some (.sweep n y y')) {k u : ℕ} (h1 : requestStep x P (mosaicRequests C.key.requests) m n y ≤ k)
    (h2 : k < requestStep x P (mosaicRequests C.key.requests) m n y') (hu : u ∈ c.disk.boundary) (hl : Leaves x n k u) : Eaten C x P m n u := by
  have hv := hR.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := x) (P := P) (m := m) hj))
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hv.2.2.1
  have hz' : mosaicState x n (requestStep x P (mosaicRequests C.key.requests) m n y) = some z := hz
  have hw' : mosaicState x n (requestStep x P (mosaicRequests C.key.requests) m n y') = some w := hw
  obtain ⟨a, b, ha, hb, h3, h4⟩ := hl
  have h0 : 0 < (mosaicTrace x n).length := by have := P1374.state_length (l := k + 1) (n := n) (x := x) (by rw [hb]; rfl); omega
  have h5 : u ∈ z.disk.boundary := P866.slot_between hc (Nat.zero_le _) h1 (P874.requestState_zero hc) hz' ha hu h3
  have h6 : u ∉ w.disk.boundary := fun h => h4 (P866.slot_between hc (Nat.le_succ k) h2 ha hb hw' h3 h)
  have hin : (readMosaicPiece x P (mosaicRequests C.key.requests) m j (.sweep n y y')).inputs = z.freshSides w.disk.boundary := by
    unfold MosaicPiece.inputs
    simp only [hz, hw]; rfl
  obtain ⟨s, d, hd⟩ : ∃ s d, (u, d) ∈ sideLabels z.frame s := by
    rcases (mem_boundary (valid_state hc h0 hz')).1 h5 with h | h | ⟨s, h, hs⟩
    · exact ⟨.left, 0, mem_sideLabels.2 (.inl ⟨rfl, h⟩)⟩
    · exact absurd (h ▸ target_stays hc h0 hz' hw') h6
    · exact ⟨s, (z.frame.sideList s).length - h, mem_sideLabels.2 (.inr ⟨h, by have := (List.getElem?_eq_some_iff.1 hs).1; omega, hs⟩)⟩
  have hf : (u, d) ∈ (sideLabels z.frame s).filter fun a => a.1 ∉ w.disk.boundary := List.mem_filter.2 ⟨hd, by simpa using h6⟩
  refine ⟨j, _, (match s with | .left => 0 | .right => 1), hj, by cases s <;> simp, .inl rfl, List.mem_map.2 ⟨(u, d), ?_, rfl⟩⟩
  simp only [chartInterface, P1159.piece_at hj, Bool.false_eq_true, ite_false, hin]
  cases s <;> exact hf

theorem terminal_eats (hc : mosaicCaller x n = some c) (h0 : 0 < (mosaicTrace x n).length) {j : ℕ} {y}
    (hj : (mosaicRequests C.key.requests)[j]? = some (.terminal n y)) {w} (hw : mosaicState x n (requestStep x P (mosaicRequests C.key.requests) m n y) = some w)
    {u : ℕ} (hu : u ∈ w.disk.boundary) : Eaten C x P m n u := by
  have hw' : (readMosaicPiece x P (mosaicRequests C.key.requests) m j (.terminal n y)).after = some w := hw
  have hin : (readMosaicPiece x P (mosaicRequests C.key.requests) m j (.terminal n y)).inputs = [w.disk.boundary.zipIdx] ∨
      (readMosaicPiece x P (mosaicRequests C.key.requests) m j (.terminal n y)).inputs =
        [(w.frame.active :: w.frame.left.reverse ++ [w.frame.target]).zipIdx, sideLabels w.frame .right] := by
    unfold MosaicPiece.inputs
    simp only [hw']
    change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  have zip : ∀ L : List ℕ, u ∈ L → u ∈ L.zipIdx.map Prod.fst := fun L h => by rwa [List.zipIdx_map_fst]
  have get : ∀ o L, (readMosaicPiece x P (mosaicRequests C.key.requests) m j (.terminal n y)).inputs[o]? = some L → o < 2 → u ∈ L.map Prod.fst →
      Eaten C x P m n u := fun o L h1 h2 h3 => ⟨j, _, o, hj, h2, .inl rfl, by
    simp only [chartInterface, P1159.piece_at hj, Bool.false_eq_true, ite_false, h1]; exact h3⟩
  rcases hin with hin | hin
  · exact get 0 _ (by rw [hin]; rfl) (by omega) (zip _ hu)
  · have hl := get 0 _ (by rw [hin]; rfl) (by omega)
    rcases (mem_boundary (valid_state hc h0 hw)).1 hu with h | h | ⟨s, h, hs⟩
    · exact hl (zip _ (by simp [h]))
    · exact hl (zip _ (by simp [h]))
    · cases s with
      | left => exact hl (zip _ (by have := List.mem_of_getElem? hs; simp only [SlotFrame.sideList] at this; simp [this]))
      | right =>
        refine get 1 _ (by rw [hin]; rfl) (by omega) (zip _ ?_)
        have := List.mem_of_getElem? hs
        simp [this]

end CriticalFK.P1788
#print axioms CriticalFK.P1788.window_count
#print axioms CriticalFK.P1788.step_leaves
#print axioms CriticalFK.P1788.sweep_eats
#print axioms CriticalFK.P1788.terminal_eats
