import CriticalFK.P1513Pieces

/-! P1513: the kinds of requests one by one. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1513
open I01 S08 P1153 P1374 P1160

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

abbrev piece (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) (r : MosaicRequest) (j : ℕ) :
    MosaicPiece (p.finite j ω) := readMosaicPiece (p.finite j ω) (p.scale j) q m i r

/-- A legal time of one caller: its step is an end of a window, and its state persists. -/
theorem time_end (g : Ready p ω m) {n : S12.Address} {q : MosaicRequests} (hq : Positive q) {a v} (hv : (p.limit ω).tree a = .inr v)
    (hf : P873.Follows p ω n a) {t : MosaicTime} (h : ∃ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) q m n t ∧
      (mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) q m n t)).isSome) :
    ∃ f s, End p ω a v f s ∧ ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) q m n t = f j ∧
      ValidTime (p.finite j ω) (p.scale j) q m n t ∧
      (mosaicState (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) q m n t)).isSome := by
  have h1 := time_persist g.base hv hf hq (h.mono fun j hj => hj.1)
  obtain ⟨f, s, hs, hne, hs'⟩ := end_of g.base g.conv.good hv hf hq g.quiet h1
  have h2 := state_persist g.base hv hf hs hne ((h.and_eventually hs').mono fun j ⟨hj, e⟩ => e ▸ hj.2)
  exact ⟨f, s, hs, by filter_upwards [h1, h2, hs'] with j q1 q2 q3 using ⟨q3, q1, by rw [q3]; exact q2⟩⟩

theorem fresh_case (g : Ready p ω m) {q : MosaicRequests} {i : ℕ} {n : S12.Address}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.fresh n) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.fresh n) j).Valid (p.scale j) q m := by
  have hc := persist g.base n (h.mono fun j hj => ⟨_, hj.2.2.2.choose_spec.1⟩)
  obtain ⟨a, v, hv, hf⟩ := follow g.base n hc
  have hfr := fresh_persist g a ((h.and_eventually hf).mono fun j ⟨hj, e⟩ => by
    obtain ⟨-, -, -, c, h1, h2, -⟩ := hj
    exact ⟨c, e ▸ h1, h2⟩)
  obtain ⟨j₀, -, -, -, -, -, -, -, -, hr⟩ := h.exists
  filter_upwards [hc, hf, hfr, g.base.scale.eventually_gt_atTop 0] with j ⟨c, h1⟩ h2 h3 hP
  have hs : (mosaicState (p.finite j ω) n 0).isSome := state_isSome h1 (Nat.zero_le _)
  exact ⟨hP, hs, hs, c, h1, h3 c (h2 ▸ h1), (g.seeds j _).1, (g.seeds j _).2, hr⟩

theorem sweep_case (g : Ready p ω m) {q : MosaicRequests} (hq : Positive q) {i : ℕ} {n : S12.Address} {t u : MosaicTime}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.sweep n t u) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.sweep n t u) j).Valid (p.scale j) q m := by
  obtain ⟨a, v, hv, hf⟩ := follow g.base n (persist g.base n (h.mono fun j hj => P1311.state_caller hj.2.1))
  obtain ⟨f, s, hs, h1⟩ := time_end g hq hv hf (t := t) (h.mono fun j hj => ⟨hj.2.2.2.1, hj.2.1⟩)
  obtain ⟨f', s', hs', h2⟩ := time_end g hq hv hf (t := u) (h.mono fun j hj => ⟨hj.2.2.2.2.1, hj.2.2.1⟩)
  have h3 := order_persist g.base hv hs hs' ((h.and_eventually (h1.and h2)).mono fun j ⟨hj, q1, q2⟩ => by
    have h4 : requestStep (p.finite j ω) (p.scale j) q m n t < requestStep (p.finite j ω) (p.scale j) q m n u := hj.2.2.2.2.2.1
    rwa [q1.1, q2.1] at h4)
  filter_upwards [h1, h2, h3, g.base.scale.eventually_gt_atTop 0] with j ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hlt hP
  rw [← a1, ← b1] at hlt
  refine ⟨hP, a3, b3, a2, b2, hlt, ?_⟩
  have hl := state_length b3
  change (((mosaicTrace (p.finite j ω) n).drop (requestStep (p.finite j ω) (p.scale j) q m n t)).take
    (requestStep (p.finite j ω) (p.scale j) q m n u - requestStep (p.finite j ω) (p.scale j) q m n t)).length =
      requestStep (p.finite j ω) (p.scale j) q m n u - requestStep (p.finite j ω) (p.scale j) q m n t
  rw [List.length_take, List.length_drop]
  omega

theorem terminal_case (g : Ready p ω m) {q : MosaicRequests} (hq : Positive q) {i : ℕ} {n : S12.Address} {t : MosaicTime}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.terminal n t) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.terminal n t) j).Valid (p.scale j) q m := by
  obtain ⟨a, v, hv, hf⟩ := follow g.base n (persist g.base n (h.mono fun j hj => P1311.state_caller hj.2.1))
  obtain ⟨f, s, hs, h1⟩ := time_end g hq hv hf (t := t) (h.mono fun j hj => ⟨hj.2.2.2.1, hj.2.1⟩)
  have h3 : ∀ᶠ j in atTop, t ≠ .start → 0 < f j := by
    by_cases ht : t = .start
    · exact .of_forall fun j h => absurd ht h
    · refine (pos_persist g.base hv hs ((h.and_eventually h1).mono fun j ⟨hj, q1⟩ => ?_)).mono fun j hj _ => hj
      have h4 : 0 < requestStep (p.finite j ω) (p.scale j) q m n t := hj.2.2.2.2 ht
      rwa [q1.1] at h4
  filter_upwards [h1, h3, g.base.scale.eventually_gt_atTop 0] with j ⟨a1, a2, a3⟩ hlt hP
  rw [← a1] at hlt
  exact ⟨hP, a3, a3, a2, hlt⟩

theorem bridge_case (g : Ready p ω m) {q : MosaicRequests} {i : ℕ} {n : S12.Address} {ε : ℚ}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.bridge n ε) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.bridge n ε) j).Valid (p.scale j) q m := by
  obtain ⟨j₀, -, -, -, h0⟩ := h.exists
  rw [piece, P562.readMosaicPiece_request] at h0
  have hε : 0 < ε := h0.1
  obtain ⟨η, -, h1⟩ := jump_persist g hε (f := false) (r := m.2[i]?.getD 0)
    (h.mono fun j hj => P1311.jump_piece (r := .bridge n ε) rfl hj)
  filter_upwards [h1, g.base.scale.eventually_gt_atTop 0] with j ⟨k, e, h2, h3, _⟩ hP
  simp only [piece, readMosaicPiece, h2, MosaicRequest.address]
  exact ⟨hP, h3, rfl, hε, rfl⟩

theorem face_case (g : Ready p ω m) {q : MosaicRequests} {i : ℕ} {n : S12.Address} {ε : ℚ}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.face n ε) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.face n ε) j).Valid (p.scale j) q m := by
  obtain ⟨j₀, -, -, -, h0⟩ := h.exists
  rw [piece, P562.readMosaicPiece_request] at h0
  have hε : 0 < ε := h0.1
  obtain ⟨η, -, h1⟩ := jump_persist g hε (f := true) (r := m.2[i]?.getD 0)
    (h.mono fun j hj => P1311.jump_piece (r := .face n ε) rfl hj)
  filter_upwards [h1, g.base.scale.eventually_gt_atTop 0] with j ⟨k, e, h2, h3, _⟩ hP
  simp only [piece, readMosaicPiece, h2, MosaicRequest.address]
  exact ⟨hP, h3, rfl, hε, rfl⟩

theorem chunk_case (g : Ready p ω m) {q : MosaicRequests} {i : ℕ} {n : S12.Address} {ε : ℚ} {t u : MosaicTime}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.chunk n ε t u) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.chunk n ε t u) j).Valid (p.scale j) q m := by
  obtain ⟨j₀, -, -, -, h0⟩ := h.exists
  rw [piece, P562.readMosaicPiece_request] at h0
  obtain ⟨hε, s1, s2, s3, s4, s5, s6, -⟩ := h0
  obtain ⟨η, hη, h1⟩ := jump_persist g hε (f := true) (r := m.2[i]?.getD 0)
    (h.mono fun j hj => P1311.jump_piece (r := .chunk n ε t u) rfl hj)
  have hw : ∀ᶠ j in atTop, ∃ (N : ℕ), η * p.scale j ≤ N ∧ ∃ k e side runs,
      mosaicJump (p.finite j ω) n (p.scale j) ε true (m.2[i]?.getD 0) = some (k, e) ∧
      (mosaicState (p.finite j ω) n k).isSome ∧ e.step = .face side runs ∧ runs.length = N :=
    h1.mono fun j ⟨k, e, h2, h3, h4⟩ => by
      obtain ⟨side, runs, h5, h6⟩ := h4 rfl
      exact ⟨runs.length, h6, k, e, side, runs, h2, h3, h5, rfl⟩
  obtain ⟨N, hN⟩ := hw.choice
  have hT : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (hN.mono fun j hj => hj.1) (g.base.scale.const_mul_atTop hη)
  have hs := slice_persist hT s5 (t := mosaicTime m u) ((h.and_eventually hN).mono fun j ⟨hj, _, k, e, side, runs, h2, _, h4, h5⟩ => by
    have h6 := hj.2.2.2
    rw [piece, P562.readMosaicPiece_request] at h6
    have h7 := h6.2.2.2.2.2.2.2.1
    simp only [readMosaicPiece, h2, MosaicRequest.address, h4, h5] at h7
    exact h7)
  filter_upwards [hN, hs, g.base.scale.eventually_gt_atTop 0] with j ⟨_, k, e, side, runs, h2, h3, h4, h5⟩ h6 hP
  simp only [piece, readMosaicPiece, h2, MosaicRequest.address]
  refine ⟨hP, h3, rfl, hε, s1, s2, s3, s4, s5, s6, ?_, rfl, e, List.mem_singleton_self _, side, runs, h4, ?_⟩
  · simp only [h4, h5]; exact h6
  · simp only [h4]
    exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) s6)

theorem central_case (g : Ready p ω m) {q : MosaicRequests} {i : ℕ} {t u : MosaicTime}
    (h : ∃ᶠ j in atTop, (piece p ω m q i (.central t u) j).Valid (p.scale j) q m) :
    ∀ᶠ j in atTop, (piece p ω m q i (.central t u) j).Valid (p.scale j) q m := by
  obtain ⟨j₀, -, -, -, s1, s2, s3, s4, s5, s6, -⟩ := h.exists
  have hc := persist g.base [] (h.mono fun j hj => P1311.state_caller hj.2.1)
  have hT : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ)) atTop atTop := by
    refine (g.base.blue.pos_mul_atTop g.base.len g.base.scale).congr' ?_
    filter_upwards [g.base.scale.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  have hs := slice_persist hT s5 (t := mosaicTime m u) (h.mono fun j hj => hj.2.2.2.2.2.2.2.2.2.1)
  filter_upwards [hc, hs, g.base.scale.eventually_gt_atTop 0] with j ⟨c, h1⟩ h2 hP
  have h3 : (mosaicState (p.finite j ω) [] 0).isSome := state_isSome h1 (Nat.zero_le _)
  exact ⟨hP, h3, h3, s1, s2, s3, s4, s5, s6, h2, Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg _) s6)⟩

/-- **At a typical sample validity settles.** -/
theorem settle (g : Ready p ω m) (h : ℕ) (hv : ∃ᶠ j in atTop, P542.PiecesValid p ω h m j) : ∀ᶠ j in atTop, P542.PiecesValid p ω h m j := by
  have hq : Positive (mosaicRequests h) := by
    intro r hr b ε hk
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hr
    obtain ⟨j, hj⟩ := hv.exists
    obtain ⟨-, -, -, hj⟩ := hj _ (P1311.piece_mem hn)
    rw [P562.readMosaicPiece_request] at hj
    rcases hk with rfl | rfl | ⟨t, u, rfl⟩
    · exact hj.1
    · exact hj.1
    · exact hj.1
  have key : ∀ x ∈ (mosaicRequests h).zipIdx, ∀ᶠ j in atTop, (piece p ω m (mosaicRequests h) x.2 x.1 j).Valid (p.scale j) (mosaicRequests h) m := by
    rintro ⟨r, i⟩ hx
    have h1 : ∃ᶠ j in atTop, (piece p ω m (mosaicRequests h) i r j).Valid (p.scale j) (mosaicRequests h) m :=
      hv.mono fun j hj => hj _ (List.mem_map.2 ⟨(r, i), hx, rfl⟩)
    cases r with
    | fresh n => exact fresh_case g h1
    | sweep n t u => exact sweep_case g hq h1
    | bridge n ε => exact bridge_case g h1
    | face n ε => exact face_case g h1
    | chunk n ε t u => exact chunk_case g h1
    | central t u => exact central_case g h1
    | terminal n t => exact terminal_case g hq h1
  have all : ∀ᶠ j in atTop, ∀ x ∈ (mosaicRequests h).zipIdx.toFinset,
      (piece p ω m (mosaicRequests h) x.2 x.1 j).Valid (p.scale j) (mosaicRequests h) m :=
    (eventually_all_finset _).2 fun x hx => key x (List.mem_toFinset.1 hx)
  filter_upwards [all] with j hj q hq
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
  exact hj x (List.mem_toFinset.2 hx)

end CriticalFK.P1513
