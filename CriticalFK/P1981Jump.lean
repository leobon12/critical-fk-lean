import CriticalFK.P1981Use
import CriticalFK.P1986Rim

/-! P1981. The text of `P1647Jump` for a regular sequence of charts: designated jumps as consumers. The jump of a ring request is long because the
two sides of the ring are balanced; whether a slice holds the root settles because its two ends are readings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1981
open I01 S08 P799 P961 P965 P1645 P872 P865 P1893
open P1647
open P1514 (cuts ring_outer jump_first bridge_dart)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child IsCentral)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

abbrev pc (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (i : ℕ) (r : MosaicRequest) (j : ℕ) : MosaicPiece (X j) :=
  readMosaicPiece (X j) (Q j) (requests ch) (M j) i r

/-- The step of a ring request is above the cutoff of the request. -/
theorem ring_size {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {i l : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : isRing r = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) (hd : designatedStep x P q m r.address i = some l) :
    ∃ ε : ℚ, 0 < ε ∧ ((∃ a, r = .face a ε) ∨ ∃ a t u, r = .chunk a ε t u) ∧ ∀ e, (mosaicTrace x r.address)[l]? = some e → ∀ s runs, e.step = .face s runs → (ε : ℝ) * P < max runs.length runs.sum := by
  have key : ∀ (a : S12.Address) (ε : ℚ) (k : ℕ), (mosaicJumpIndices x a P ε true)[k]? = some l → ∀ e, (mosaicTrace x a)[l]? = some e → ∀ s runs, e.step = .face s runs → (ε : ℝ) * P < max runs.length runs.sum := by
    intro a ε k h e he s runs hs
    have h1 := (List.mem_filter.1 (List.mem_of_getElem? h)).2
    rw [he] at h1
    simpa [hs] using h1
  unfold MosaicPiece.Valid at hv
  rw [request_eq] at hv
  cases r <;> simp only [isRing, Bool.false_eq_true] at hr
  · next a ε =>
    simp only [designatedStep, hi, MosaicRequest.address, ite_true] at hd
    exact ⟨ε, hv.2.2.2.1, .inl ⟨a, rfl⟩, key a ε _ hd⟩
  · next a ε t u =>
    simp only [designatedStep, hi, MosaicRequest.address, ite_true] at hd
    exact ⟨ε, hv.2.2.2.1, .inr ⟨a, t, u, rfl⟩, key a ε _ hd⟩

/-- Multiples of the scale win against the allowed difference of the two sides of a ring. -/
theorem scale_wins {Q : ℕ → ℝ} (hQ : Tendsto Q atTop atTop) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∀ᶠ j in atTop, (N : ℝ) ≤ ε * Q j - Q j ^ (3/4 : ℝ) := by
  have h1 : Tendsto (fun j => Q j ^ (1/4 : ℝ)) atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp hQ
  filter_upwards [h1.eventually_ge_atTop ((N + 1) / ε), hQ.eventually_ge_atTop 1] with j h2 h3
  have h0 : 0 < Q j := by linarith
  have e : Q j = Q j ^ (3/4 : ℝ) * Q j ^ (1/4 : ℝ) := by rw [← Real.rpow_add h0]; norm_num
  have h4 : 1 ≤ Q j ^ (3/4 : ℝ) := Real.one_le_rpow h3 (by norm_num)
  have h5 : (N : ℝ) + 1 ≤ ε * Q j ^ (1/4 : ℝ) := by rw [div_le_iff₀ hε] at h2; linarith
  have h6 : ε * Q j - Q j ^ (3/4 : ℝ) = Q j ^ (3/4 : ℝ) * (ε * Q j ^ (1/4 : ℝ) - 1) := by nth_rewrite 1 [e]; ring
  rw [h6]
  have h7 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

section jump
variable (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
include E hi ha hj

theorem jump_facts : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧
    (designatedStep (X j) (Q j) (requests ch) (M j) n i).isSome ∧ jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧
    (pc ch Q M X i r j).before = some z ∧ (pc ch Q M X i r j).events = [e] ∧ (pc ch Q M X i r j).first = stp ch Q M X n (.beforeJump i) j := by
  subst ha
  refine .of_forall fun j => ?_
  have hr := reads_jump hi hj
  obtain ⟨c, h1⟩ := caller (E.draft j) (reads_mem hr)
  obtain ⟨z, e, h3, h4, h5, h6, h7⟩ := jump_read hi hj (legal (E.draft j) hi)
  have h8 : (pc ch Q M X i r j).first = stp ch Q M X r.address (.beforeJump i) j := by simp only [stp, requestStep, h3, Option.getD_some]
  refine ⟨c, z, e, h1, trace_pos (E.draft j) hr, by rw [h3]; rfl, ⟨?_, ?_⟩, h6, h7, h8⟩
  · rw [← h4]; exact congrArg _ h8.symm
  · rw [← h5]; exact congrArg _ h8.symm

/-- **The ring of a request is long.** -/
theorem ring_big (hr : isRing r = true) (N : ℕ) : ∀ᶠ j in atTop, ∀ z e side runs, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → e.step = .face side runs → N ≤ runs.length := by
  subst ha
  have hs : ∀ j, ∃ ε : ℚ, 0 < ε ∧ ((∃ a, r = .face a ε) ∨ ∃ a t u, r = .chunk a ε t u) ∧
      ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e → ∀ s runs, e.step = .face s runs → (ε : ℝ) * Q j < max runs.length runs.sum := fun j => by
    have hv := legal (E.draft j) hi
    obtain ⟨ε, h1, h2, h3⟩ := ring_size hi hr hv (jump_first hj hi hv).1
    refine ⟨ε, h1, h2, fun z e h4 => h3 e ?_⟩
    rw [show (readMosaicPiece (X j) (Q j) (requests ch) (M j) i r).first = stp ch Q M X r.address (.beforeJump i) j from (P1986.jump_stp (E.draft j) hi hj).1.symm]
    exact h4.2
  obtain ⟨ε, hε, h0, -⟩ := hs 0
  have hs' : ∀ j z e, jumpAt (X j) (Q j) ch.key.requests (M j) r.address i z e → ∀ s runs, e.step = .face s runs → (ε : ℝ) * Q j < max runs.length runs.sum := fun j => by
    obtain ⟨ε', -, h1, h2⟩ := hs j
    have : ε' = ε := by
      rcases h0 with ⟨a, h⟩ | ⟨a, t, u, h⟩ <;> rcases h1 with ⟨a', h'⟩ | ⟨a', t', u', h'⟩ <;> rw [h] at h' <;> cases h' <;> rfl
    exact this ▸ h2
  filter_upwards [scale_wins E.firm.scale (show (0 : ℝ) < ε by exact_mod_cast hε) N, jump_facts E hi rfl hj] with j h1 ⟨c, z, e, _, _, _, h2, _, h3, _⟩ z' e' s runs h4 h5
  cases h2.2.symm.trans h4.2
  have h6 := hs' j z e h2 s runs h5
  have h7 := abs_le.1 ((E.draft j).2.2.1.1.1 _ (P1598.pc_mem (c := ch) hi) e (by rw [show (P1598.pc ch (X j) (Q j) (M j) i r).events = [e] from h3]; simp) s runs h5)
  have h8 : (N : ℝ) ≤ runs.length := by
    rcases max_cases (runs.length : ℝ) (runs.sum : ℝ) with ⟨h, -⟩ | ⟨h, -⟩
    · have : (0 : ℝ) ≤ Q j ^ (3/4 : ℝ) := by have := h7.1.trans h7.2; linarith
      have h6' : (ε : ℝ) * Q j < max (runs.length : ℝ) (runs.sum : ℝ) := by exact_mod_cast h6
      rw [h] at h6'; linarith
    · have h6' : (ε : ℝ) * Q j < max (runs.length : ℝ) (runs.sum : ℝ) := by exact_mod_cast h6
      rw [h] at h6'; linarith [h7.2]
  exact_mod_cast h8

/-- The side of a designated ring settles. -/
theorem ring_side (hr : isRing r = true) : ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ∃ runs, e.step = .face s runs := by
  have rd : readsTarget ch n := ha ▸ reads_jump hi hj
  have key : ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ∃ s runs, e.step = .face s runs ∧
      (s = .left ↔ sideLen (X j) n (stp ch Q M X n (.beforeJump i) j) .left < sideLen (X j) n (stp ch Q M X n (.afterJump i) j) .left) := by
    filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj hr 3] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb z' e' h4'
    cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
    obtain ⟨-, e1, -, s, runs, -, -, -, k1, -, hs, -⟩ := ring_read hr (legal (E.draft j) hi)
    obtain rfl : e = e1 := by have := h6.symm.trans k1; simpa using this
    refine ⟨s, runs, hs, ?_⟩
    have hN := hb z e s runs h4 hs
    obtain ⟨-, k1, k2, -⟩ := face_eats h1 h2 h4.1 h4.2 hs (by omega)
    obtain ⟨-, -, -, -, -, h9⟩ := step_data h1 h4.2
    rw [after_stp E hi ha hj, sideLen_eq h4.1, sideLen_eq h9]
    cases s with
    | left => simp only [true_iff]; omega
    | right => simp only [reduceCtorEq, false_iff, not_lt]; rw [k2 _ (by simp)]
  rcases (cls E (reads_mem rd)).le (seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd (.after hi ha hj) .left) (seen_len rd (.before hi ha hj) .left) with h1 | h1
  · refine ⟨.right, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    cases s with
    | right => exact ⟨k, h5⟩
    | left => exact absurd (h6.1 rfl) (by omega)
  · refine ⟨.left, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    obtain rfl := h6.2 (by omega)
    exact ⟨k, h5⟩

/-- The length of a designated ring is a reading. -/
theorem seen_ring_len {s : F14.Side} {N : ℕ → ℕ}
    (hN : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧ e.step = .face s runs ∧ N j = runs.length) :
    KK ch Q M X n fun j => (N j : ℤ) := by
  have rd : readsTarget ch n := ha ▸ reads_jump hi hj
  have C := cls E (reads_mem rd)
  refine C.congr (C.addc (C.sub (seen_len rd (.after hi ha hj) s) (seen_len rd (.before hi ha hj) s)) 2) ?_
  filter_upwards [hN] with j ⟨z, e, runs, ⟨hz, he⟩, hs, h2⟩
  have h3 := ((step_lengths hz he).2 s runs hs).2.1
  rw [after_stp E hi ha hj, show (sideLen (X j) n (stp ch Q M X n (.beforeJump i) j + 1) s : ℤ) = _ from h3, h2]; ring

/-- The cuts of a designated ring are readings. -/
theorem seen_cut {s : F14.Side} {N : ℕ → ℕ} {t : MosaicTime} (hc : RingCut ch.key.requests i n t)
    (hN : ∀ᶠ j in atTop, ∃ z e runs, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧ e.step = .face s runs ∧ N j = runs.length) :
    KK ch Q M X n fun j => (⌊(N j : ℝ) * mosaicTime (M j) t⌋₊ : ℤ) := by
  have rd : readsTarget ch n := ha ▸ reads_jump hi hj
  have C := cls E (reads_mem rd)
  rcases hc with ⟨ε, -, rfl | rfl⟩ | ⟨ε, a, b, hr, ht⟩
  · exact C.congr (C.const 0) (.of_forall fun j => by simp [mosaicTime])
  · exact C.congr (seen_ring_len E hi ha hj hN) (.of_forall fun j => by simp [mosaicTime])
  · exact .slice (N := N) hr ht (hN.mono fun j ⟨z, e, runs, h1, h2, h3⟩ => ⟨z, e, s, runs, h1, h2, h3⟩)

/-- Whether a piece of a ring holds the root settles. -/
theorem holds_fixed (hr : isRing r = true) : ∃ g : Prop, ∀ᶠ j in atTop, ((pc ch Q M X i r j).holdsRoot ↔ g) := by
  cases r with
  | face a ε => exact ⟨True, .of_forall fun j => by unfold MosaicPiece.holdsRoot; rw [request_eq]⟩
  | chunk a ε t u =>
    obtain ⟨s, hs⟩ := ring_side E hi ha hj hr
    have key : ∀ᶠ j in atTop, ∃ N : ℕ, 1 ≤ N ∧ (∃ z e runs, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧ e.step = .face s runs ∧ N = runs.length) ∧
        ⌊(N : ℝ) * mosaicTime (M j) t⌋₊ < ⌊(N : ℝ) * mosaicTime (M j) u⌋₊ ∧ ⌊(N : ℝ) * mosaicTime (M j) u⌋₊ ≤ N ∧
        ((pc ch Q M X i (.chunk a ε t u) j).holdsRoot ↔
          ⌊(N : ℝ) * mosaicTime (M j) t⌋₊ ≤ (if s = .left then 0 else N - 1) ∧ (if s = .left then 0 else N - 1) < ⌊(N : ℝ) * mosaicTime (M j) u⌋₊) := by
      filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj hr 1, hs] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb hs
      have hv := legal (E.draft j) hi
      obtain ⟨runs, hst⟩ := hs z e h4
      have hN := hb z e s runs h4 hst
      have k0 : (mosaicTrace (X j) a)[(pc ch Q M X i (.chunk a ε t u) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      obtain ⟨k1, k2⟩ := ring_outer hr hv k0 hst
      obtain ⟨-, e1, -, s1, runs1, -, -, -, k3, -, hs1, k4, k5, -⟩ := ring_read hr hv
      obtain rfl : e = e1 := by have := h6.symm.trans k3; simpa using this
      cases hst.symm.trans hs1
      simp only [cuts] at k1 k2
      refine ⟨runs.length, hN, ⟨z, e, runs, h4, hst, rfl⟩, by rw [← k1, ← k2]; exact k4, by rw [← k2]; exact k5, ?_⟩
      obtain ⟨-, k6⟩ := step_lengths h4.1 h4.2
      rw [← root_index hst (k6 s runs hst).2.2 (by omega), ← k1, ← k2]
      have k7 : (pc ch Q M X i (.chunk a ε t u) j).panel = facePanel (X j).2.1 z e := by
        unfold MosaicPiece.panel
        rw [request_eq, h5, h6]; rfl
      rw [← k7]
      unfold MosaicPiece.holdsRoot
      rw [request_eq]
    obtain ⟨N, key⟩ := key.choice
    have hN := key.mono fun j h => h.2.1
    have rd : readsTarget ch n := ha ▸ reads_jump hi hj
    have hi' : (requests ch)[i]? = some (.chunk n ε t u) := by have ha' : a = n := ha; rw [← ha']; exact hi
    have C := cls E (reads_mem rd)
    have kt := seen_cut (t := t) E hi ha hj (.inr ⟨ε, t, u, hi', .inl rfl⟩) hN
    have ku := seen_cut (t := u) E hi ha hj (.inr ⟨ε, t, u, hi', .inr rfl⟩) hN
    by_cases h0 : s = .left
    · simp only [h0, ite_true] at key
      rcases C.le kt (C.const 0) with h | h
      · refine ⟨True, ?_⟩
        filter_upwards [key, h] with j ⟨k1, _, k2, k3, k4⟩ h
        rw [k4]; simp only [iff_true]; omega
      · refine ⟨False, ?_⟩
        filter_upwards [key, h] with j ⟨k1, _, k2, k3, k4⟩ h
        rw [k4]; simp only [iff_false]; omega
    · simp only [h0, ite_false] at key
      rcases C.le (seen_ring_len E hi ha hj hN) ku with h | h
      · refine ⟨True, ?_⟩
        filter_upwards [key, h] with j ⟨k1, _, k2, k3, k4⟩ h
        rw [k4]; simp only [iff_true]; omega
      · refine ⟨False, ?_⟩
        filter_upwards [key, h] with j ⟨k1, _, k2, k3, k4⟩ h
        rw [k4]; simp only [iff_false]; omega
  | _ => cases hr
end jump

theorem use_all_jump (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hi : (requests ch)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (k : ℕ)
    (hA : Apart ch Q M X S n (.beforeJump i) ∨ Anch ch Q M X S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => ((pc ch Q M X i r j).inputs[k]?).getD [] := by
  have F := jump_facts E hi ha hj
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := holds_fixed E hi ha hj hr
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ((pc ch Q M X i r j).inputs[k]?).getD [] =
        if g then ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD [] else [] := by
      filter_upwards [F, hg] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 z' e' h4'
      cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
      have : (pc ch Q M X i r j).inputs = if (pc ch Q M X i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
        cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
      rw [this]
      by_cases h9 : g
      · rw [ite_eq_left (h8.2 h9), ite_eq_left h9]
      · rw [ite_eq_right (fun h => h9 (h8.1 h)), ite_eq_right h9]; rfl
    by_cases hk : k < 2
    · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
          ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
        interval_cases k
        · exact ⟨.left, fun z L => rfl⟩
        · exact ⟨.right, fun z L => rfl⟩
      refine use_jump E hi ha hj s g False hA hS ?_
      obtain ⟨s1, hs1⟩ := ring_side E hi ha hj hr
      filter_upwards [F, e, hs1, ring_big E hi ha hj hr 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 h10 z' hz' v b
      cases h4.1.symm.trans hz'
      obtain ⟨runs, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
      rw [h8 z e h4, hs]
      by_cases h11 : g
      · simp only [h11, ite_true, true_and, false_and, or_false]
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
        constructor
        · rintro ⟨⟨rfl, h12⟩ | ⟨q, -, h12⟩, h13⟩
          · exact ⟨rfl, h12⟩
          · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
        · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
      · simp [h11]
    · refine empty_fixed ?_
      filter_upwards [F, e] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      rw [h8 z e h4]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_comm]
      split <;> rfl
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (X j) n = some c ∧ jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧ e.step = .bridge s k := by
      filter_upwards [F] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart (legal (E.draft j) hi)
      have k3 : (mosaicTrace (X j) a)[(pc ch Q M X i (.bridge a ε) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := bridge_side E hi ha hj hstep
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ((pc ch Q M X i (.bridge a ε) j).inputs[k]?).getD [] =
        (((z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] := by
      filter_upwards [F] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ z' e' h4'
      cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
      congr 2
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    by_cases hk : k < 2
    · obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
          (((z.freshSides L).map fun l => l.map fun a => (a.1, 0))[k]?).getD [] = ((sideLabels z.frame s).filter fun a => a.1 ∉ L).map fun a => (a.1, 0) := by
        interval_cases k
        · exact ⟨.left, fun z L => rfl⟩
        · exact ⟨.right, fun z L => rfl⟩
      refine use_jump E hi ha hj s True (s = s1) hA hS ?_
      filter_upwards [F, e, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 z' hz' v b
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      rw [h8 z e h4, hs, after_stp E hi ha hj, sideLen_eq h10, List.mem_map]
      simp only [true_and]
      constructor
      · rintro ⟨⟨v', d⟩, h11, h12⟩
        cases h12
        refine ⟨rfl, ?_⟩
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at h11
        rcases h11 with ⟨⟨-, h11⟩ | ⟨q', -, h11⟩, h13⟩
        · exact .inl h11
        · obtain ⟨rfl, rfl⟩ := (k2 _ _ _ h11).1 h13
          exact .inr ⟨rfl, h11⟩
      · rintro ⟨rfl, rfl | ⟨rfl, h11⟩⟩
        · refine ⟨(z.frame.active, 0), ?_, rfl⟩
          rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
          exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
        · have h12 := (List.getElem?_eq_some_iff.1 h11).1
          refine ⟨(v, (z.frame.sideList s).length - ((e.after.frame.sideList s).length + 1)), ?_, rfl⟩
          rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
          exact ⟨.inr ⟨_, by omega, h11⟩, (k2 _ _ _ h11).2 ⟨rfl, rfl⟩⟩
    · refine empty_fixed ?_
      filter_upwards [F, e] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8
      rw [h8 z e h4]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hk)
      rw [Nat.add_comm]; rfl

end CriticalFK.P1981
