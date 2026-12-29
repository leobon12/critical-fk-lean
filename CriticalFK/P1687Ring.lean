import CriticalFK.P1687Window

/-! P1687: the labels of the slices, as `P1648Outer` and `P1648Source`, with ends which are early readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {D : MosaicTime → Prop}

theorem rimK_of {K : (ℕ → ℤ) → Prop} (E : Env p ω h m) (hn : Named (mosaicRequests h) n) {S : ℕ → List (ℕ × ℕ)}
    (hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (S j), v ∈ rimB (p.finite j ω) n)
    {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) (a : Arcs3 K τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d) : RimK p ω K S n := by
  have hp := trace_pos E hn
  refine ⟨?_, τ, hτ, a.congr ?_⟩
  · filter_upwards [hp, hs] with j ⟨c, h1, h2⟩ h3
    exact ⟨c, h1, h2, oldBoundary_of_subset (disk_inj h1 h2) fun t ht => rimB_eq h1 ▸ h3 t ht⟩
  · filter_upwards [hp] with j ⟨c, h1, h2⟩ k d
    rw [rimB_eq h1]
    exact ⟨fun h => ⟨c, h1, h⟩, fun ⟨c', h3, h4⟩ => by cases h1.symm.trans h3; exact h4⟩

theorem old_slice (E : Env p ω h m) {i t} {N : ℕ → ℕ} (hc : RingCut h i n t) (hN' : Old p ω h m n D fun j => (N j : ℤ))
    (hN : ∀ᶠ j in atTop, ∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .face s runs ∧ N j = runs.length) :
    Old p ω h m n D fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := by
  rcases ring_ends E.set.legal hc with rfl | rfl | ⟨ε, a, b, hr', ht, hneu⟩
  · exact (Old.const 0).congr (.of_forall fun j => by simp [mosaicTime])
  · exact hN'.congr (.of_forall fun j => by simp [mosaicTime])
  · exact .slice hr' ht hneu hN

/-- **The outer side of a slice**. -/
theorem outer_sideK (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true)
    (eb : D (.beforeJump i)) (ea : D (.afterJump i)) :
    SideK p ω h m (Old p ω h m r.address D) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) r.address (.afterJump i) := by
  have hj := (ring_jump hr).1
  have C := clsOld E.set r.address D
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut h r.address (.afterJump i) := .after hi rfl hj
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, ∃ c z e runs, mosaicCaller (p.finite j ω) r.address = some c ∧ 0 < (mosaicTrace (p.finite j ω) r.address).length ∧
      jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some e.after ∧
      e.step = .face s runs ∧ runs.length = N ∧ e.after.Valid ∧
      (e.after.frame.sideList s).length + 2 = (z.frame.sideList s).length + N ∧ 2 ≤ N ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ≤ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      e.after.disk.boundary[act0 s N]? = some e.after.frame.active ∧ act0 s N ≤ (e.after.frame.sideList .right).length ∧
      (∀ k d, Rel e.after.disk.boundary (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) k d ↔
        max (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) 1 - 1 ≤ k ∧
        k < (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) +
          (⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) - 1 ∧
        d = 1 - (low0 s N ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) + 1 * k) ∧
      ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ e.after.disk.boundary := by
    filter_upwards [ring_state E hi hr, E.set.legal.at hi, hs] with j ⟨c, z, e, s', runs, h1, h2, h3, h4, h5, h6, h7, h8⟩ hv h9
    obtain ⟨runs', h10⟩ := h9 z e h3
    cases h7.symm.trans h10
    have hw := valid_state h1 h2 h5
    obtain ⟨-, f1, -⟩ := face_eats h1 h2 h3.1 h3.2 h7 (by omega)
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := outer_one hi hr hv h1 h2 h3 h7 (by omega) hw h4
    rw [hcut] at k1 k2 k5
    exact ⟨runs.length, c, z, e, runs, h1, h2, h3, h5, h7, rfl, hw, f1, by omega, k1, k2, k3, k4, k5, fun v hv => (k6 v hv).1⟩
  obtain ⟨N, G⟩ := G.choice
  have hNj : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i z e ∧ e.step = .face s runs ∧ N j = runs.length := by
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, h3, _, h5, h6, _⟩; exact ⟨z, e, runs, h3, h5, h6.symm⟩
  have Lbef := old_len (p := p) (ω := ω) (m := m) (.before hi rfl hj) eb s
  have Laft := fun s' => old_len (p := p) (ω := ω) (m := m) ca ea s'
  have kN : Old p ω h m r.address D fun j => (N j : ℤ) := by
    refine C.congr (C.addc (C.sub (Laft s) Lbef) 2) ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, h3, h4, _, _, _, h8, _⟩
    rw [sideLen_eq h4, sideLen_eq h3.1]; omega
  have kt : ∀ t, RingCut h i r.address t → Old p ω h m r.address D fun j => (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht =>
    old_slice E ht kN (hNj.mono fun j ⟨z, e, runs, k⟩ => ⟨z, e, s, runs, k⟩)
  have k1 := kt _ c1
  have k2 := kt _ c2
  have kl : Old p ω h m r.address D fun j => (low0 s (N j) ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ : ℤ) := by
    unfold low0
    by_cases h0 : s = .left
    · simpa only [h0, ite_true] using k1
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN k2) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, _, h11, _⟩
      omega
  have kd : Old p ω h m r.address D fun j => ((⌊(N j : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - ⌊(N j : ℝ) * mosaicTime m (ringTimes r).1⌋₊ : ℕ) : ℤ) := by
    refine C.congr (C.sub k2 k1) ?_
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, _, h10, _⟩
    omega
  have ka : Old p ω h m r.address D fun j => (act0 s (N j) : ℤ) := by
    unfold act0
    by_cases h0 : s = .left
    · exact C.congr (C.const 0) (.of_forall fun j => by simp [h0])
    · simp only [h0, ite_false]
      refine C.congr (C.sub kN (C.const 2)) ?_
      filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, _, _, _, _, _, h9, _⟩
      omega
  have kL : Old p ω h m r.address D fun j => (sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left +
      sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .right + 2 : ℤ) := C.addc (C.add (Laft .left) (Laft .right)) 2
  have a := Arcs3.one (K := Old p ω h m r.address D) (τ := 1) (C.sub (C.max kl (C.const 1)) (C.const 1)) (C.sub (C.add kl kd) (C.const 1)) (C.sub (C.const 1) kl)
    (.of_forall fun _ _ _ => Iff.rfl)
  have len : ∀ {j} {w : PeelState (ST1.representative (p.finite j ω).2.1.1.1)},
      mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) = some w → w.Valid →
      ((w.disk.boundary.length : ℕ) : ℤ) = sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .left +
      sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) .right + 2 := fun {j w} h1 h2 => by
    rw [sideLen_eq h1, sideLen_eq h1]
    obtain ⟨-, -, i, hr⟩ := h2
    have := congrArg List.length hr
    simp only [SlotFrame.slots, SlotFrame.sideList, List.length_reverse, List.length_cons, List.length_append, List.length_rotate, List.length_nil] at this ⊢
    omega
  refine ⟨?_, ?_, fun s' => ?_⟩
  · filter_upwards [G] with j ⟨c, z, e, runs, h1, h2, _, h4, _⟩; exact ⟨c, _, h1, h2, h4⟩
  · filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, _, _, _, h15⟩
    exact ⟨_, h4, oldBoundary_of_subset h7.1 h15⟩
  · have hρ : sg s' = 1 ∨ sg s' = -1 := by cases s' <;> simp [sg]
    have hu : Old p ω h m r.address D fun j => (act0 s (N j) : ℤ) - sg s' * sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) s' :=
      C.sub ka (C.sgn (Laft s') hρ)
    refine ⟨1 * sg s', by simpa using hρ, ((((a.move C hρ (.inl rfl) hu).or ((a.move C hρ (.inl rfl) (C.add hu kL)).or
      (a.move C hρ (.inl rfl) (C.sub hu kL)))).ge C (C.const 0)).lt C (Laft s')).congr ?_⟩
    filter_upwards [G] with j ⟨c, z, e, runs, _, _, _, h4, _, _, h7, _, _, _, _, h12, h13, h14, h15⟩ k d
    rw [AtS.iff h4, slot_rel h7 h12, h14, h14, h14, len h4 h7, sideLen_eq h4]

/-- **The blue side of a slice.** -/
theorem blue_rimK (S : Spot p ω h m) (e0 : D .start) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b)) :
    RimK p ω (Old p ω h m [] D) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)) [] := by
  have E := S.env
  have cut : ∀ t, t = a ∨ t = b → Old p ω h m [] D fun j => (⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    rcases central_ends E.set.legal (List.mem_of_getElem? hi) ht with rfl | rfl | hn
    · exact (Old.const 0).congr (.of_forall fun j => by simp [mosaicTime])
    · exact (old_rim S (here_root E.set.ready).1 e0).congr ((palm_blue E.set.ready).mono fun j hj => by simp [mosaicTime, hj.1])
    · exact .blue rfl (List.mem_of_getElem? hi) ht hn
  have hm := List.mem_of_getElem? hi
  have C := clsOld E.set [] D
  have G : ∀ᶠ j in atTop, (rimB (p.finite j ω) []).Nodup ∧ ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ (rimB (p.finite j ω) []).length ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0) = (arc (rimB (p.finite j ω) []) id ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊
        ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊).zipIdx := by
    filter_upwards [central_ev E hi, E.set.legal.at hi] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv
    obtain ⟨k1, k2, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h1]
    refine ⟨P656.boundary_nodup _ (disk_inj h1 h3), ?_, by rw [h2]; exact k3⟩
    rw [P656.boundary_length, h2, (P874.central_split _ hp).2.1]; exact k2
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 0)), v ∈ rimB (p.finite j ω) [] := by
    filter_upwards [G] with j ⟨h1, h2, h3⟩ v hv
    rw [h3] at hv
    exact arc_mem (fun r hr => hr.trans_le h2) hv
  refine rimK_of E (.inl rfl) hs (.inl rfl) (.one (cut a (.inl rfl)) (cut b (.inr rfl)) (C.neg (cut a (.inl rfl))) ?_)
  filter_upwards [G] with j ⟨h1, h2, h3⟩ k d
  exact fwd_rel h1 h2 h3 k d

/-- **The red side of a slice.** -/
theorem red_rimK (S : Spot p ω h m) (e0 : D .start) {i : ℕ} {a b : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.central a b)) :
    RimK p ω (Old p ω h m [0] D) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) [0] := by
  have E := S.env
  have hm := List.mem_of_getElem? hi
  have C := clsOld E.set [0] D
  have hN : Old p ω h m [0] D fun j => (palmRed (p.finite j ω) : ℤ) :=
    (old_rim S (here_root E.set.ready).2 e0).congr ((palm_blue E.set.ready).mono fun j hj => hj.2.1)
  have cut : ∀ t, t = a ∨ t = b → Old p ω h m [0] D fun j =>
      (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m t⌋₊ : ℤ) := fun t ht => by
    rcases central_ends E.set.legal hm ht with rfl | rfl | hn
    · exact (Old.const 0).congr (.of_forall fun j => by simp [mosaicTime, innerBefore])
    · exact hN.congr ((palm_blue E.set.ready).mono fun j hj => by simp [mosaicTime, hj.2.2])
    · exact .red rfl hm ht hn
  have G : ∀ᶠ j in atTop, (rimB (p.finite j ω) [0]).Nodup ∧ (rimB (p.finite j ω) [0]).length = palmRed (p.finite j ω) ∧
      innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊ ≤ palmRed (p.finite j ω) ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) [0]) (fun r => (palmRed (p.finite j ω) - r) % palmRed (p.finite j ω))
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m a⌋₊)
        (innerBefore (centralPanel (p.finite j ω)) ⌊(palmBlue (p.finite j ω) : ℝ) * mosaicTime m b⌋₊)).zipIdx := by
    filter_upwards [central_ev E hi, E.set.legal.at hi, palm_blue E.set.ready] with j ⟨pair, c, c', hp, h1, h2, h3, h4, h5, h6⟩ hv hb
    obtain ⟨k1, k2, -, k3, -⟩ := central_read hi hv hp
    rw [rimB_eq h4]
    refine ⟨P656.boundary_nodup _ (disk_inj h4 h6), ?_, (inner_mono _ k2).trans hb.2.2.le, by rw [h5]; exact k3⟩
    rw [P656.boundary_length, h5, (P874.central_split _ hp).2.2.1]
  have hs : ∀ᶠ j in atTop, ∀ v ∈ Lb (chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)), v ∈ rimB (p.finite j ω) [0] := by
    filter_upwards [G] with j ⟨h1, h2, h3, h4⟩ v hv
    rw [h4] at hv
    exact arc_mem_back h2 h3 hv
  exact rimK_of E (.inr (.inl rfl)) hs (.inr rfl) (back_arcs C hN (cut a (.inl rfl)) (cut b (.inr rfl)) G)

/-- **The inner side of a slice.** -/
theorem inner_rimK (S : Spot p ω h m) (e0 : D .start) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hn' : Named (mosaicRequests h) n') (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e) :
    RimK p ω (Old p ω h m n' D) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1)) n' := by
  have E := S.env
  have C := clsOld E.set n' D
  obtain ⟨s, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have G : ∀ᶠ j in atTop, ∃ q : ℕ × ℕ × ℕ, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧ e.step = .face s runs ∧ q.1 = runs.sum ∧
      q.2.1 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).1⌋₊ ∧
      q.2.2 = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧
      q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ (rimB (p.finite j ω) n').Nodup ∧ (rimB (p.finite j ω) n').length = q.1 ∧
      chartInterface (p.finite j ω) (p.scale j) h m (i, true, 1) = (arc (rimB (p.finite j ω) n') (fun k => (q.1 - k) % q.1)
        (if s = .left then q.2.1 else q.1 - q.2.2) (if s = .left then q.2.2 else q.1 - q.2.1)).zipIdx := by
    filter_upwards [hb, hs, E.set.legal.at hi, trace_pos E hn'] with j ⟨z, e, h1⟩ h2 hv ⟨c, h3, h4⟩
    obtain ⟨runs, h5⟩ := h2 z e h1.1
    obtain ⟨z', e', s', runs', k1, k2, k3, k4, k5, -, k6, -⟩ := face_read hi hr hv
    cases h1.1.1.symm.trans k1.1; cases h1.1.2.symm.trans k1.2
    cases h5.symm.trans k3
    obtain ⟨-, hc⟩ := h1
    obtain ⟨c0, hc0, hc⟩ := hc
    cases h3.symm.trans hc
    have hd : (detachedCaller (p.finite j ω).2.1 c0 e).disk = e.child := P505.detachedCaller_disk _ _ _
    have hsum := ((step_lengths k1.1 k1.2).2 s runs h5).1
    have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 h5).2.1
    rw [hcut] at k4 k5 k6
    refine ⟨(runs.sum, _, _), z, e, runs, ⟨k1, c0, hc0, hc⟩, h5, rfl, rfl, rfl, inner_mono _ k4.le, (inner_mono _ k5).trans hall.le, ?_, ?_, ?_⟩
    · rw [rimB_eq hc]; exact P656.boundary_nodup _ (disk_inj hc h4)
    · rw [rimB_eq hc, P656.boundary_length, hd, hsum]
    · rw [rimB_eq hc, hd]; exact k6
  obtain ⟨q, G⟩ := G.choice
  have kN : Old p ω h m n' D fun j => ((q j).1 : ℤ) := by
    have hh : Here p ω n' := (trace_pos E hn').mono fun j ⟨c, h1, _⟩ => ⟨c, h1⟩
    refine C.congr (old_rim S hh e0) ?_
    filter_upwards [G, trace_pos E hn'] with j ⟨z, e, runs, _, _, _, _, _, _, _, _, h1, _⟩ ⟨c, h2, _⟩
    rw [rimLen_eq h2, ← P656.boundary_length, ← rimB_eq h2, h1]
  have ends : ∀ (y : ℕ → ℕ) t, RingCut h i r.address t → (∀ᶠ j in atTop, ∃ z e runs, BornAt (p.finite j ω) (p.scale j) h m r.address n' i z e ∧
      e.step = .face s runs ∧ (q j).1 = runs.sum ∧ y j = innerBefore (facePanel (p.finite j ω).2.1 z e) ⌊(runs.length : ℝ) * mosaicTime m t⌋₊) →
      Old p ω h m n' D fun j => (y j : ℤ) := by
    intro y t ht hy
    rcases ring_ends E.set.legal ht with rfl | rfl | ⟨ε, a, b, hr', ht', hneu⟩
    · refine (Old.const 0).congr (hy.mono fun j ⟨z, e, runs, _, _, _, h4⟩ => ?_)
      dsimp only; rw [h4]; simp [mosaicTime, innerBefore]
    · refine kN.congr (hy.mono fun j ⟨z, e, runs, h1, h2, h3, h4⟩ => ?_)
      have hall := (P1646.Gap5_of.2 _ _ _ z e s runs h1.1.1 h1.1.2 h2).2.1
      dsimp only; rw [h4, h3, ← hall]; simp [mosaicTime]
    · exact .inner hr' ht' hneu (hy.mono fun j ⟨z, e, runs, h1, h2, _, h4⟩ => ⟨z, e, s, runs, h1, h2, by rw [h4]⟩)
  have k1 := ends (fun j => (q j).2.1) _ c1 (G.mono fun j ⟨z, e, runs, h1, h2, h3, h4, _⟩ => ⟨z, e, runs, h1, h2, h3, h4⟩)
  have k2 := ends (fun j => (q j).2.2) _ c2 (G.mono fun j ⟨z, e, runs, h1, h2, h3, _, h4, _⟩ => ⟨z, e, runs, h1, h2, h3, h4⟩)
  refine rimK_of E hn' ?_ (.inr rfl) (back_arcs C (N := fun j => (q j).1) (u := fun j => if s = .left then (q j).2.1 else (q j).1 - (q j).2.2)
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

end CriticalFK.P1687
