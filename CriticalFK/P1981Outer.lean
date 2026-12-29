import CriticalFK.P1981Source

/-! P1981. The texts of `P1648Outer` and `P1648Reach` for a regular sequence of charts: the outer labels of a slice of a designated ring are arcs on
the two sides just after the jump; who sees the labels of slices. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 S03 P799 P965 P1645 P872 P865 P1893
open P1647
open P1648 (arc_mem arc_mem_back back_arcs rimB rimB_eq root_disks inner_mono ringTimes ring_times central_read face_read outer_one low0 act0 sg slot_rel slot_place)
open P1514 (cuts birthStep birth_data)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

/-- The clock of a caller which is no reader has only the cut 0. -/
theorem cut_zero {t : MosaicTime} (ht : IsCut ch.key.requests n t) (j : ℕ) : stp ch Q M X n t j = 0 ∨ readsTarget ch n := by
  cases ht with
  | start => exact .inl rfl
  | sweep_first h => obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact .inr (reads_sweep hi)
  | sweep_last h => obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact .inr (reads_sweep hi)
  | stop h =>
    by_cases h0 : t = .start
    · subst h0; exact .inl rfl
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h; exact .inr (reads_stop hi h0)
  | before h h1 h2 => exact .inr (h1 ▸ reads_jump h h2)
  | after h h1 h2 => exact .inr (h1 ▸ reads_jump h h2)

section ring
variable (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- The outer labels are on the boundary after the jump and not before it. -/
theorem outer_mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (X j) r.address = some c ∧
    mosaicState (X j) r.address (stp ch Q M X r.address (.beforeJump i) j) = some z ∧
    mosaicState (X j) r.address (stp ch Q M X r.address (.afterJump i) j) = some w ∧
    stp ch Q M X r.address (.afterJump i) j = stp ch Q M X r.address (.beforeJump i) j + 1 ∧
    ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
  filter_upwards [ring_state E hi hr] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hv := legal (E.draft j) hi
  exact ⟨c, z, e.after, h1, h3.1, h5, h6, (outer_one hi hr hv h1 h2 h3 h7 (by omega) (valid_state h1 h2 h5) h4).2.2.2.2.2⟩

/-- **The outer side of a slice** is anchored just after the jump. -/
theorem outer_anch : Anch ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)) r.address (.afterJump i) := by
  have hj := (ring_jump hr).1
  have rd := reads_jump hi hj
  have C := cls E (reads_mem rd)
  obtain ⟨s, hs⟩ := ring_side E hi rfl hj hr
  obtain ⟨c1, c2, -⟩ := ring_times (m := M 0) hi hr
  have hcut : ∀ j, cuts (M j) r = (mosaicTime (M j) (ringTimes r).1, mosaicTime (M j) (ringTimes r).2) := fun j => (ring_times (m := M j) hi hr).2.2
  have ca : IsCut ch.key.requests r.address (.afterJump i) := .after hi rfl hj
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ c z e runs, mosaicCaller (X j) r.address = some c ∧ 0 < (mosaicTrace (X j) r.address).length ∧
      jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e ∧ mosaicState (X j) r.address (stp ch Q M X r.address (.afterJump i) j) = some e.after ∧
      e.step = .face s runs ∧ runs.length = N ∧ e.after.Valid ∧
      (e.after.frame.sideList s).length + 2 = (z.frame.sideList s).length + N ∧ 2 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s N]? = some e.after.frame.active ∧ act0 s N ≤ (e.after.frame.sideList .right).length ∧
      (∀ k d, Rel e.after.disk.boundary (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)) k d ↔
        max (low0 s N ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s N ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ - ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s N ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ : ℤ) + 1 * k) ∧
      ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)), v ∈ e.after.disk.boundary := by
    filter_upwards [ring_state E hi hr, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    have hv := legal (E.draft j) hi
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut j] at k1 k2 k5
    exact ⟨runs.length, c, z, e, runs, h1, h2, h3, h5, h7, rfl, hw, f1, by omega, k1, k2, k3, k4, k5, fun v hv => (k6 v hv).1⟩
  obtain ⟨N, G⟩ := G.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, h3, _, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6.symm⟩
  have Laft := fun s' => seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd ca s'
  have kN : KK ch Q M X r.address fun j => (N j : ℤ) := seen_ring_len E hi rfl hj hNj
  have kt : ∀ t, RingCut ch.key.requests i r.address t → KK ch Q M X r.address fun j => (⌊(N j : ℝ) * mosaicTime (M j) t⌋₊ : ℤ) := fun t ht => seen_cut E hi rfl hj ht hNj
  have k1 := kt _ c1
  have k2 := kt _ c2
  have kl : KK ch Q M X r.address fun j => (low0 s (N j) ⌊(N j : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ⌊(N j : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ : ℤ) := by
    unfold low0
    by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k1
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, _, h11, _⟩
      omega
  have kd : KK ch Q M X r.address fun j => ((⌊(N j : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ - ⌊(N j : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ : ℕ) : ℤ) := by
    refine C.congr (C.sub k2 k1) ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, h10, _⟩
    omega
  have ka : KK ch Q M X r.address fun j => (act0 s (N j) : ℤ) := by
    unfold act0
    by_cases h0 : s = .left
    · exact C.congr (C.const 0) (.of_forall fun j => by simp [h0])
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN (C.const 2)) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, h9, _⟩
      omega
  have kL : KK ch Q M X r.address fun j => (sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) .left +
      sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) .right + 2 : ℤ) := C.addc (C.add (Laft .left) (Laft .right)) 2
  have a := Arcs3.one (K := KK ch Q M X r.address) (τ := 1) (C.sub (C.max kl (C.const 1)) (C.const 1)) (C.sub (C.add kl kd) (C.const 1)) (C.sub (C.const 1) kl)
    (.of_forall fun _ _ _ => Iff.rfl)
  have len : ∀ {j} {w : PeelState (ST1.representative (X j).2.1.1.1)},
      mosaicState (X j) r.address (stp ch Q M X r.address (.afterJump i) j) = some w → w.Valid →
      ((w.disk.boundary.length : ℕ) : ℤ) = sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) .left +
      sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) .right + 2 := fun {j w} h1 h2 => by
    rw [sideLen_eq h1, sideLen_eq h1]
    obtain ⟨-, -, i, hr⟩ := h2
    have := congrArg List.length hr
    simp only [SlotFrame.slots, SlotFrame.sideList, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this ⊢
    omega
  refine ⟨rd, ca, ?_, fun s' => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, _, _, _, h15⟩
    exact ⟨_, h4, oldBoundary_of_subset h7.1 h15⟩
  · have hρ : sg s' = 1 ∨ sg s' = -1 := by cases s' <;> simp [sg]
    have hu : KK ch Q M X r.address fun j => (act0 s (N j) : ℤ) - sg s' * sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) s' :=
      C.sub ka (C.sgn (Laft s') hρ)
    refine ⟨1 * sg s', by simpa using hρ, ((((a.move C hρ (.inl rfl) hu).or ((a.move C hρ (.inl rfl) (C.add hu kL)).or
      (a.move C hρ (.inl rfl) (C.sub hu kL)))).ge C (C.const 0)).lt C (Laft s')).congr ?_⟩
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4, slot_rel h7 h12, h14, h14, h14, len h4 h7, sideLen_eq h4]
  · refine (a.point C hσ (.inl rfl) ka hy).congr ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ d b
    rw [AtS.iff h4, ← rel_at h12, h14]
  · refine (a.point C hσ (.inl rfl) (C.addc (C.add ka (Laft .left)) 1) hy).congr ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ d b
    obtain ⟨hL, -, q, h16, h17⟩ := slot_place h7 h12
    have h18 : ((act0 s (N j) : ℤ) + sideLen (X j) r.address (stp ch Q M X r.address (.afterJump i) j) .left + 1) = q := by
      rw [sideLen_eq h4]
      simp only [SlotFrame.sideList] at h13 ⊢
      rcases h17 with h | h
      · exact h.symm
      · omega
    rw [AtS.iff h4, ← rel_at h16, h14, h18]
/-- **The outer labels of a slice**, seen from every consumer. -/
theorem outer_seen (hn' : n' ∈ callers ch) {t' : MosaicTime} (ht' : IsCut ch.key.requests n' t') :
    SeenBy ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)) n' t' := by
  refine later_seen E (.jump hi rfl (ring_jump hr).1) (outer_anch E hi hr) ?_ hn' ht'
  filter_upwards [outer_mem E hi hr] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ z' w' hz' hw' v hv
  cases h2.symm.trans hz'; cases h3.symm.trans hw'
  exact h5 v hv

/-- **The inner labels of a slice of a designated ring**, seen from every consumer. -/
theorem inner_seen (hn' : n' ∈ callers ch) {t' : MosaicTime} (ht' : IsCut ch.key.requests n' t') :
    SeenBy ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)) n' t' := by
  have hj := (ring_jump hr).1
  have rd := reads_jump hi hj
  have hn := reads_mem rd
  have c0 : IsCut ch.key.requests r.address (.beforeJump i) := .before hi rfl hj
  have off : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) r.address = some c ∧
      mosaicState (X j) r.address (stp ch Q M X r.address (.beforeJump i) j) = some z ∧
      ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)), v ∉ z.disk.boundary ∧ ∃ d ∈ range z.disk.dart,
        d ∈ At (X j) r.address (stp ch Q M X r.address (.beforeJump i) j) ∧ sideNumber d = v := by
    filter_upwards [inner_mem E hi hr] with j ⟨c, z, e, h1, h2, h3⟩
    refine ⟨c, z, h1, h2.1, fun v hv => ⟨(h3 v hv).1, ?_⟩⟩
    obtain ⟨d, h4, h5⟩ := (h3 v hv).2
    have h6 := child_at h1 h2.2 h4
    obtain ⟨z', e', h7, -, h8, -⟩ := id h6
    cases h2.1.symm.trans h7
    exact ⟨d, h8, h6, h5⟩
  by_cases e2 : ∃ s, Under (child r.address s) n'
  · obtain ⟨s, hu⟩ := e2
    have hs := P1983.up_mem hu hn'
    obtain ⟨i', r', K⟩ := kid E hs
    refine (fun h : RimOK _ _ _ _ _ _ ∧ Pure _ _ _ => of_rim E (b := child r.address s) h.1 h.2 hu hn' ht') ?_
    have far : (∀ j, stp ch Q M X r.address (.beforeJump i) j ≠ stp ch Q M X r.address (.beforeJump i') j) →
        RimOK ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)) (child r.address s) ∧ Pure X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)) (child r.address s) := by
      intro k
      refine (fun h => ⟨RimOK.none hs h, Pure.none h⟩) ?_
      filter_upwards [off] with j ⟨c, z, h1, h2, h3⟩
      obtain ⟨c', h7⟩ := caller (E.draft j) hs
      refine ⟨c', h7, fun d hd hm => ?_⟩
      obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
      rw [← nameDarts_eq h7, k1] at hd
      obtain ⟨-, d', -, h9, h10⟩ := h3 _ hm
      obtain rfl := P656.sideNumber_injective h10
      have h6 : stp ch Q M X r.address (.beforeJump i) j ≠ birthStep (X j) r.address s := (K j).step ▸ k j
      exact Set.disjoint_left.mp (at_disj h1 h6) h9 (k2 hd)
    rcases order E hn c0 (u := .beforeJump i') (.before (K 0).get (K 0).addr (K 0).jump) with k | k | k
    · exact far fun j => (k j).ne
    · refine ⟨inner_rim E hi hr hs (.of_forall fun j => ?_), ?_⟩
      obtain ⟨z, e, ⟨⟨h1, h2⟩, h3⟩, -⟩ := (K j).born
      have k : requestStep (X j) (Q j) (mosaicRequests ch.key.requests) (M j) r.address (.beforeJump i) =
        requestStep (X j) (Q j) (mosaicRequests ch.key.requests) (M j) r.address (.beforeJump i') := k j
      exact ⟨z, e, ⟨by rw [k]; exact h1, by rw [k]; exact h2⟩, h3⟩
      obtain ⟨s', hs'⟩ := ring_side E hi rfl hj hr
      filter_upwards [hs'] with j h4 d hd
      obtain ⟨z, e, ⟨⟨h1, h2⟩, ⟨c, -, h3⟩⟩, -⟩ := (K j).born
      have k : requestStep (X j) (Q j) (mosaicRequests ch.key.requests) (M j) r.address (.beforeJump i) =
        requestStep (X j) (Q j) (mosaicRequests ch.key.requests) (M j) r.address (.beforeJump i') := k j
      obtain ⟨runs, h5⟩ := h4 z e ⟨by rw [k]; exact h1, by rw [k]; exact h2⟩
      cases h3.symm.trans hd
      refine .inl fun v _ hv => ?_
      rw [detachedCaller, h5] at hv ⊢
      exact fresh_rim _ _ hv
    · exact far fun j => (k j).ne'
  · refine .inl ?_
    filter_upwards [off] with j ⟨c, z, h1, h2, h3⟩ y hy v hv hm
    obtain ⟨h4, d, h5, h6, rfl⟩ := h3 v hv
    rcases new_seen (E.draft j) hn hn' (cut_zero ht' j) h2 h5 h4 hy hm with ⟨k, h7⟩ | k
    · obtain ⟨d', h8, h9⟩ := slot_of hm
      obtain rfl := P656.sideNumber_injective h9
      subst k
      exact Set.disjoint_left.mp (at_st h1 h7) h6 ⟨y, hy, h8⟩
    · exact e2 k
end ring

/-- **Labels on the rim of a root**, seen from every consumer. -/
theorem root_seen (E : Env ch Q M X) (hn : n = [] ∨ n = [0]) (R : RimOK ch Q M X S n) (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (X j) n)
    (hn' : n' ∈ callers ch) {t' : MosaicTime} (ht' : IsCut ch.key.requests n' t') : SeenBy ch Q M X S n' t' := by
  by_cases hu : Under n n'
  · exact of_rim E R (.root E hn R.mem) hu hn' ht'
  refine .inl ?_
  filter_upwards [hs] with j h1 y hy v hv hm
  obtain ⟨c, h2⟩ := caller (E.draft j) R.mem
  obtain ⟨c', h4⟩ := caller (E.draft j) hn'
  obtain ⟨c0, h0⟩ := caller (E.draft j) (P1983.nil_mem (E.draft j))
  have h5 := h1 v hv
  rw [rimB_eq h2] at h5
  obtain ⟨d, hd, e⟩ := mem_name h2 (P874.requestState_zero h2) h5
  obtain ⟨d', hd', e'⟩ := mem_name h4 hy hm
  obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
  rcases nest (E.draft j) R.mem hn' with k | ⟨s, k⟩ | ⟨s, k⟩ | k
  · exact hu (k ▸ .refl)
  · exact hu (.head ⟨s, rfl⟩ k)
  · have := k.length.1
    rw [P873.child_length] at this
    rcases hn with rfl | rfl
    · simp at this
    · simp only [List.length_cons, List.length_nil] at this
      have h0' : n' = [] := List.length_eq_zero_iff.1 (by omega)
      rw [h0'] at hd'
      exact Set.disjoint_left.mp (roots_apart h0) hd' hd
  · exact Set.disjoint_left.mp k hd hd'

end CriticalFK.P1981
