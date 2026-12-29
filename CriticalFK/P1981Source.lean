import CriticalFK.P1981Jump
import CriticalFK.P1648Outer

/-! P1981. The text of `P1648Source` for a regular sequence of charts: the labels created by a slice of the central ring are arcs on the rims of the
two roots, those on the inner side of a slice of a designated ring are arcs on the rim of the inside. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 S03 P799 P965 P1645 P872 P865 P1893
open P1647
open P1648 (arc_mem arc_mem_back back_arcs rimB rimB_eq root_disks inner_mono ringTimes ring_times central_read face_read fwd_rel)
open P1514 (cuts)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address}

theorem rim_ok (E : Env ch Q M X) (hn : n ∈ callers ch) {S : ℕ → List (ℕ × ℕ)} (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (X j) n)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (a : Arcs3 (KK ch Q M X n) τ fun j k d => Rel (rimB (X j) n) (S j) k d) : RimOK ch Q M X S n := by
  refine ⟨hn, ?_, τ, hτ, a.congr (.of_forall fun j k d => ?_)⟩
  · filter_upwards [hs] with j h3
    obtain ⟨c, h1⟩ := caller (E.draft j) hn
    exact ⟨c, h1, oldBoundary_of_subset (mosaic_valid h1).1 fun t ht => rimB_eq h1 ▸ h3 t ht⟩
  · obtain ⟨c, h1⟩ := caller (E.draft j) hn
    rw [rimB_eq h1]
    exact ⟨fun h => ⟨c, h1, h⟩, fun ⟨c', h3, h4⟩ => by cases h1.symm.trans h3; exact h4⟩

theorem red_mem (E : Env ch Q M X) : [0] ∈ callers ch := (E.draft 0).2.2.1.2.2.2

theorem palm_blue (E : Env ch Q M X) : ∀ᶠ j in atTop, rimLen (X j) [] = palmBlue (X j) ∧ rimLen (X j) [0] = palmRed (X j) ∧
    innerBefore (centralPanel (X j)) (palmBlue (X j)) = palmRed (X j) := by
  refine .of_forall fun j => ?_
  obtain ⟨c, hc⟩ := caller (E.draft j) (P1983.nil_mem (E.draft j))
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨d, d', k1, k2, k3, k4⟩ := root_disks hp
  refine ⟨?_, ?_, central_total ⟨c, hc⟩ (E.draft j).2.2.2.2.1⟩
  · rw [rimLen_eq k1, k2]; exact_mod_cast (P874.central_split _ hp).2.1
  · rw [rimLen_eq k3, k4]; exact_mod_cast (P874.central_split _ hp).2.2.1

section central
variable (E : Env ch Q M X) {i : ℕ} {a b : MosaicTime} (hi : (requests ch)[i]? = some (.central a b))
include E

theorem central_ev : ∀ᶠ j in atTop, ∃ pair c c', embeddedCut (markedLoop (X j)) = some pair ∧
    mosaicCaller (X j) [] = some c ∧ c.disk = pair.1 ∧
    mosaicCaller (X j) [0] = some c' ∧ c'.disk = pair.2 := by
  refine .of_forall fun j => ?_
  obtain ⟨c, h1⟩ := caller (E.draft j) (P1983.nil_mem (E.draft j))
  obtain ⟨pair, hp, -⟩ := Option.bind_eq_some_iff.mp (show mosaicCaller (X j) [] = some c from h1)
  obtain ⟨d, d', k1, k2, k3, k4⟩ := root_disks hp
  exact ⟨pair, d, d', hp, k1, k2, k3, k4⟩

include hi

/-- **The blue side of a slice.** -/
theorem blue_rim : RimOK ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)) [] ∧
    ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)), v ∈ rimB (X j) [] := by
  have hm := List.mem_of_getElem? hi
  have C := cls E (P1983.nil_mem (E.draft 0))
  have G : ∀ᶠ j in atTop, (rimB (X j) []).Nodup ∧ ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ≤ (rimB (X j) []).length ∧
      chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0) = (arc (rimB (X j) []) id ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊
        ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊).zipIdx := by
    filter_upwards [central_ev E] with j ⟨pair, c, c', hp, h1, h2, h4, h5⟩
    have hv := legal (E.draft j) hi
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h1]
    refine ⟨P656.boundary_nodup _ (mosaic_valid h1).1, ?_, by rw [h2]; exact k3⟩
    rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 0)), v ∈ rimB (X j) [] := by
    filter_upwards [G] with j ⟨h1, h2, h3⟩ v hv
    rw [h3] at hv
    exact arc_mem (fun r hr => hr.trans_le h2) hv
  refine ⟨rim_ok E (P1983.nil_mem (E.draft 0)) hs (.inl rfl) (.one (Seen.blue (Q := Q) (M := M) (X := X) hm (.inl rfl)) (Seen.blue (Q := Q) (M := M) (X := X) hm (.inr rfl)) (C.neg (Seen.blue (Q := Q) (M := M) (X := X) hm (.inl rfl))) ?_), hs⟩
  filter_upwards [G] with j ⟨h1, h2, h3⟩ k d
  exact fwd_rel h1 h2 h3 k d

/-- **The red side of a slice.** -/
theorem red_rim : RimOK ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)) [0] ∧
    ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)), v ∈ rimB (X j) [0] := by
  have hm := List.mem_of_getElem? hi
  have C := cls E (red_mem E)
  have hN : KK ch Q M X [0] fun j => (palmRed (X j) : ℤ) :=
    (Seen.rim [0]).congr ((palm_blue E).mono fun j hj => hj.2.1)
  have cut : ∀ t, t = a ∨ t = b → KK ch Q M X [0] fun j =>
      (innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) t⌋₊ : ℤ) := fun t ht =>
    .red hm ht
  have G : ∀ᶠ j in atTop, (rimB (X j) [0]).Nodup ∧ (rimB (X j) [0]).length = palmRed (X j) ∧
      innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊ ≤ palmRed (X j) ∧
      chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1) = (arc (rimB (X j) [0]) (fun r => (palmRed (X j) - r) % palmRed (X j))
        (innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) a⌋₊)
        (innerBefore (centralPanel (X j)) ⌊(palmBlue (X j) : ℝ) * mosaicTime (M j) b⌋₊)).zipIdx := by
    filter_upwards [central_ev E, palm_blue E] with j ⟨pair, c, c', hp, h1, h2, h4, h5⟩ hb
    have hv := legal (E.draft j) hi
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h4]
    refine ⟨P656.boundary_nodup _ (mosaic_valid h4).1, ?_, (inner_mono _ k2).trans hb.2.2.le, by rw [h5]; exact k3⟩
    rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)), v ∈ rimB (X j) [0] := by
    filter_upwards [G] with j ⟨h1, h2, h3, h4⟩ v hv
    rw [h4] at hv
    exact arc_mem_back h2 h3 hv
  exact ⟨rim_ok E (red_mem E) hs (.inr rfl) (back_arcs C hN (cut a (.inl rfl)) (cut b (.inr rfl)) G), hs⟩
end central

/-- The cuts of a designated ring from inside are readings. -/
theorem seen_inner (E : Env ch Q M X) {i : ℕ} {t : MosaicTime} {N y : ℕ → ℕ} (kN : KK ch Q M X n' fun j => (N j : ℤ)) (hc : RingCut ch.key.requests i n t)
    (hy : ∀ᶠ j in atTop, ∃ z e s runs, BornAt (X j) (Q j) ch.key.requests (M j) n n' i z e ∧ e.step = .face s runs ∧ N j = runs.sum ∧
      y j = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) t⌋₊) : KK ch Q M X n' fun j => (y j : ℤ) := by
  rcases hc with ⟨ε, -, rfl | rfl⟩ | ⟨ε, a, b, hr, ht⟩
  · refine (P1893.Seen.const n' 0).congr ?_
    filter_upwards [hy] with j ⟨z, e, s, runs, h1, h2, h3, h4⟩
    rw [h4]; simp [mosaicTime, innerBefore]
  · refine kN.congr ?_
    filter_upwards [hy] with j ⟨z, e, s, runs, h1, h2, h3, h4⟩
    rw [h4, h3, ← (P1646.Gap5_of.2 _ _ _ z e s runs h1.1.1 h1.1.2 h2).2.1]; simp [mosaicTime]
  · exact .inner hr ht (hy.mono fun j ⟨z, e, s, runs, h1, h2, h3, h4⟩ => ⟨z, e, s, runs, h1, h2, by rw [h4]⟩)

section ring
variable (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (hr : isRing r = true)
include E hi hr

/-- The state, the step and the state after it. -/
theorem ring_state : ∀ᶠ j in atTop, ∃ c z e s runs, mosaicCaller (X j) r.address = some c ∧ 0 < (mosaicTrace (X j) r.address).length ∧
    jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e ∧ IsPeelEvent (X j).2.1 z e ∧
    mosaicState (X j) r.address (stp ch Q M X r.address (.afterJump i) j) = some e.after ∧
    stp ch Q M X r.address (.afterJump i) j = stp ch Q M X r.address (.beforeJump i) j + 1 ∧ e.step = .face s runs ∧ 3 ≤ runs.length := by
  have hj := (ring_jump hr).1
  filter_upwards [jump_facts E hi rfl hj, ring_big E hi rfl hj hr 3] with j ⟨c, z, e, k3, k4, k6, k5, _⟩ hb
  obtain ⟨z1, e1, s, runs, k5', -, k7, -⟩ := face_read hi hr (legal (E.draft j) hi)
  cases k5.1.symm.trans k5'.1; cases k5.2.symm.trans k5'.2
  obtain ⟨z', hz', hpe, -, -, k8⟩ := step_data k3 k5.2
  cases k5.1.symm.trans hz'
  have k9 := after_stp E hi rfl hj j
  exact ⟨c, z, e, s, runs, k3, k4, k5, hpe, by rw [k9]; exact k8, k9, k7, hb z e s runs k5 k7⟩

/-- **The inner side of a slice** on the rim of the inside. -/
theorem inner_rim (hn' : n' ∈ callers ch) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (X j) (Q j) ch.key.requests (M j) r.address n' i z e) :
    RimOK ch Q M X (fun j => chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)) n' := by
  have C := cls E hn'
  obtain ⟨s, hs⟩ := ring_side E hi rfl (ring_jump hr).1 hr
  obtain ⟨c1, c2, -⟩ := ring_times (m := M 0) hi hr
  have hcut : ∀ j, cuts (M j) r = (mosaicTime (M j) (ringTimes r).1, mosaicTime (M j) (ringTimes r).2) := fun j => (ring_times (m := M j) hi hr).2.2
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, BornAt (X j) (Q j) ch.key.requests (M j) r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) (ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (X j).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime (M j) (ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ (rimB (X j) n').Nodup ∧ (rimB (X j) n').length = q.1 ∧
      chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1) = (arc (rimB (X j) n') (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1)).zipIdx := by
    filter_upwards [hb, hs] with j ⟨z, e, h1⟩ h2
    have hv := legal (E.draft j) hi
    obtain ⟨c, h3⟩ := caller (E.draft j) hn'
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (X j).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut j] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, rfl, rfl, rfl, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le, ?_, ?_, ?_⟩
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (mosaic_valid hc).1
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
    · rw [rimB_eq hc, hd]; exact k6
  obtain ⟨q, G⟩ := G.choice
  have kN : KK ch Q M X n' fun j => ((q j).1 : ℤ) := by
    refine C.congr (.rim n') ?_
    filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, _, _, _, h1, _⟩
    obtain ⟨c, h2⟩ := caller (E.draft j) hn'
    rw [rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2, h1]
  have k1 : KK ch Q M X n' fun j => ((q j).2.1 : ℤ) := by
    refine seen_inner E kN c1 (N := fun j => (q j).1) ?_
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, h3, h4⟩
  have k2 : KK ch Q M X n' fun j => ((q j).2.2 : ℤ) := by
    refine seen_inner E kN c2 (N := fun j => (q j).1) ?_
    filter_upwards [G] with j ⟨z, e, runs, h1, h2, h3, _, h4, _⟩
    exact ⟨z, e, s, runs, h1, h2, h3, h4⟩
  refine rim_ok E hn' ?_ (.inr rfl) (back_arcs C (N := fun j => (q j).1) (u := fun j => if s = .left then (q j).2.1 else (q j).1 - (q j).2.2)
    (w := fun j => if s = .left then (q j).2.2 else (q j).1 - (q j).2.1) kN ?_ ?_ ?_)
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5⟩ v hv
    rw [h5] at hv
    exact arc_mem_back h4 (by split_ifs <;> omega) hv
  · by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k1
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k2
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k1) ?_
      filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, _⟩
      omega
  · filter_upwards [G] with j ⟨z, e, runs, _, _, _, _, _, h1, h2, h3, h4, h5⟩
    exact ⟨h3, h4, by split_ifs <;> omega, h5⟩

/-- The inner labels are new, and in the inside. -/
theorem inner_mem : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (X j) r.address = some c ∧ jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e ∧
    ∀ v ∈ Lb (chartInterface (X j) (Q j) ch.key.requests (M j) (i, true, 1)), v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v := by
  filter_upwards [ring_state E hi hr] with j ⟨c, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hv := legal (E.draft j) hi
  refine ⟨c, z, e, h1, h3, fun v hv' => ?_⟩
  obtain ⟨z', e', s', runs', k1, -, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
  cases h3.1.symm.trans k1.1; cases h3.2.symm.trans k1.2; cases h7.symm.trans k3
  have hsum := ((step_lengths k1.1 k1.2).2 s runs h7).1
  have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h7).2.1
  have hle := (inner_mono (facePanel (X j).2.1 z e) k5).trans hall.le
  rw [k6] at hv'
  have hb : v ∈ e.child.boundary := arc_mem_back (by rw [P656.boundary_length, hsum]) (by split_ifs <;> omega) hv'
  exact ⟨P961.face_child_new h4 (oldBoundary_of_subset h4.1.1 fun t ht => ht) h7 v hb, slot_of hb⟩
end ring

end CriticalFK.P1981
