import CriticalFK.P1647Read

/-! P1647: designated jumps as consumers: a bridge reads the active and the paired slot, the slice of a ring which holds the root reads the active slot. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514
open P873 (IsCentral)

/-- The base number of the first letter of a ring. -/
theorem root_index {x : PalmSample} {z : PeelState (ST1.representative x.2.1.1.1)} {e s runs} (hs : e.step = .face s runs)
    (hf : ∃ f, FacePanelIdentification x.2.1 z s runs e.child e.after.disk f) (hr : 0 < runs.length) (lo hi : ℕ) :
    (∃ i : Fin (facePanel x.2.1 z e).length, i.val = 0 ∧ lo ≤ (facePanel x.2.1 z e).baseIndex i ∧ (facePanel x.2.1 z e).baseIndex i < hi) ↔
      lo ≤ (if s = .left then 0 else runs.length - 1) ∧ (if s = .left then 0 else runs.length - 1) < hi := by
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = facePanel x.2.1 z e →
      ((∃ i : Fin r.length, i.val = 0 ∧ lo ≤ r.baseIndex i ∧ r.baseIndex i < hi) ↔
        lo ≤ (if s = .left then 0 else runs.length - 1) ∧ (if s = .left then 0 else runs.length - 1) < hi) := by
    intro r hrr
    unfold facePanel at hrr
    split at hrr
    · next h => rw [h] at hs; cases hs
    · next s' runs' h =>
      rw [h] at hs
      cases hs
      rw [dite_eq_left hf] at hrr
      subst hrr
      dsimp only
      have h3 : 0 < (runWord s runs).length := by
        have := P490.run_true s runs
        unfold P490.ct at this
        rw [List.take_length] at this
        have h4 := List.length_filter_le (fun c => c == true) (runWord s runs)
        omega
      have h5 : ((runWord s runs).take (0 + 1)).count true - 1 = 0 := by
        have h6 := List.count_le_length (a := true) (l := (runWord s runs).take (0 + 1))
        rw [List.length_take] at h6
        omega
      constructor
      · rintro ⟨⟨i, hi⟩, rfl, h7⟩
        simpa only [h5, Nat.sub_zero] using h7
      · exact fun h7 => ⟨⟨0, h3⟩, rfl, by simpa only [h5, Nat.sub_zero] using h7⟩
  exact key _ rfl

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

abbrev pc (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest) (j : ℕ) : MosaicPiece (p.finite j ω) :=
  readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r

section jump
variable (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
include E hi ha hj

theorem jump_facts : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
    (pc p ω h m i r j).before = some z ∧ (pc p ω h m i r j).events = [e] ∧ (pc p ω h m i r j).first = stp p ω h m n (.beforeJump i) j := by
  subst ha
  have hnc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hj
  filter_upwards [trace_pos E (named_of_occurs (occurs_of hi hnc)), E.set.legal.at hi] with j ⟨c, h1, h2⟩ hv
  obtain ⟨z, e, h3, h4, h5, h6, h7⟩ := jump_read hi hj hv
  have h8 : (pc p ω h m i r j).first = stp p ω h m r.address (.beforeJump i) j := by simp only [stp, requestStep, h3, Option.getD_some]
  refine ⟨c, z, e, h1, h2, by rw [h3]; rfl, ⟨?_, ?_⟩, h6, h7, h8⟩
  · rw [← h4]; exact congrArg _ h8.symm
  · rw [← h5]; exact congrArg _ h8.symm

theorem jump_live : Live p ω h m n (.beforeJump i) :=
  (jump_facts E hi ha hj).mono fun _ ⟨c, z, _, h1, h2, _, h3, _⟩ => ⟨c, z, h1, h2, h3.1⟩

theorem ring_big (N : ℕ) : ∀ᶠ j in atTop, ∀ z e side runs, jumpAt (p.finite j ω) (p.scale j) h m n i z e → e.step = .face side runs → N ≤ runs.length := by
  have T := typ_of E.set
  have hnc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hj
  obtain ⟨a, v, hv, hf⟩ := node_of T (ha ▸ named_of_occurs (occurs_of hi hnc))
  obtain ⟨f, s, F⟩ := lab_ends T hv hf (u := .first i) ⟨r, hi, ha, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  filter_upwards [ring_large T.base hv hf h0 hI N, F.eq, jump_facts E hi ha hj] with j k1 k2 ⟨_, _, _, _, _, _, _, _, _, k3⟩ z e side runs k4 k5
  refine k1 e side runs ?_ k5
  rw [← k2, P1514.val, firstAt_eq hi, show (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).first = _ from k3]
  exact k4.2

/-- The side of a designated ring settles. -/
theorem ring_side (hr : isRing r = true) : ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ runs, e.step = .face s runs := by
  have key : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs ∧
      (s = .left ↔ sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) .left < sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) .left) := by
    filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj 3, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb hv z' e' h4'
    cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
    obtain ⟨-, e1, -, s, runs, -, -, -, k1, -, hs, -⟩ := ring_read hr hv
    obtain rfl : e = e1 := by have := h6.symm.trans k1; simpa using this
    refine ⟨s, runs, hs, ?_⟩
    have hN := hb z e s runs h4 hs
    obtain ⟨-, k1, k2, -⟩ := face_eats h1 h2 h4.1 h4.2 hs (by omega)
    obtain ⟨-, -, -, -, -, h9⟩ := step_data h1 h4.2
    rw [stp, stp, after_eq h3, sideLen_eq h4.1, sideLen_eq h9]
    cases s with
    | left => simp only [true_iff]; omega
    | right => simp only [reduceCtorEq, false_iff, not_lt]; rw [k2 _ (by simp)]
  rcases (cls E.set n).le (seen_len (p := p) (ω := ω) (m := m) (.after hi ha hj) .left) (seen_len (.before hi ha hj) .left) with h1 | h1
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

/-- Whether a piece of a ring holds the root settles. -/
theorem holds_fixed (hr : isRing r = true) : ∃ g : Prop, ∀ᶠ j in atTop, ((pc p ω h m i r j).holdsRoot ↔ g) := by
  cases r with
  | face a ε => exact ⟨True, .of_forall fun j => by unfold MosaicPiece.holdsRoot; rw [request_eq]⟩
  | chunk a ε t u =>
    obtain ⟨s, hs⟩ := ring_side E hi ha hj hr
    have hv := E.set.legal.at hi
    have hθ : 0 ≤ mosaicTime m t ∧ mosaicTime m u ≤ 1 := by
      obtain ⟨j, hj⟩ := hv.exists
      have := hj.2.2.2
      rw [request_eq] at this
      exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
    have key : ∀ᶠ j in atTop, ∃ N : ℕ, ⌈1 / mosaicTime m t⌉₊ + 1 ≤ N ∧ ⌊(N : ℝ) * mosaicTime m t⌋₊ < ⌊(N : ℝ) * mosaicTime m u⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m u⌋₊ ≤ N ∧
        ((pc p ω h m i (.chunk a ε t u) j).holdsRoot ↔
          ⌊(N : ℝ) * mosaicTime m t⌋₊ ≤ (if s = .left then 0 else N - 1) ∧ (if s = .left then 0 else N - 1) < ⌊(N : ℝ) * mosaicTime m u⌋₊) := by
      filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj (⌈1 / mosaicTime m t⌉₊ + 1), hv, hs] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb hv hs
      obtain ⟨runs, hst⟩ := hs z e h4
      have hN := hb z e s runs h4 hst
      have k0 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.chunk a ε t u) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      obtain ⟨k1, k2⟩ := ring_outer hr hv k0 hst
      obtain ⟨-, e1, -, s1, runs1, -, -, -, k3, -, hs1, k4, k5, -⟩ := ring_read hr hv
      obtain rfl : e = e1 := by have := h6.symm.trans k3; simpa using this
      cases hst.symm.trans hs1
      simp only [cuts] at k1 k2
      refine ⟨runs.length, hN, by rw [← k1, ← k2]; exact k4, by rw [← k2]; exact k5, ?_⟩
      obtain ⟨-, k6⟩ := step_lengths h4.1 h4.2
      rw [← root_index hst (k6 s runs hst).2.2 (by omega), ← k1, ← k2]
      have k7 : (pc p ω h m i (.chunk a ε t u) j).panel = facePanel (p.finite j ω).2.1 z e := by
        unfold MosaicPiece.panel
        rw [request_eq, h5, h6]; rfl
      rw [← k7]
      unfold MosaicPiece.holdsRoot
      rw [request_eq]
    have pos : ∀ N : ℕ, ⌈1 / mosaicTime m t⌉₊ + 1 ≤ N → (⌊(N : ℝ) * mosaicTime m t⌋₊ = 0 ↔ mosaicTime m t = 0) := by
      intro N hN
      constructor
      · intro h1
        by_contra h2
        have h3 := lt_of_le_of_ne hθ.1 (Ne.symm h2)
        rw [Nat.floor_eq_zero] at h1
        have h4 : 1 / mosaicTime m t ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
        rw [div_le_iff₀ h3] at h4
        linarith
      · intro h1; simp [h1]
    have stop : ∀ N : ℕ, 0 < N → (N ≤ ⌊(N : ℝ) * mosaicTime m u⌋₊ ↔ mosaicTime m u = 1) := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      constructor
      · intro h1
        refine le_antisymm hθ.2 (not_lt.1 fun h2 => ?_)
        rw [Nat.le_floor_iff' hN.ne'] at h1
        nlinarith
      · intro h1; simp [h1]
    by_cases h0 : s = .left
    · refine ⟨mosaicTime m t = 0, key.mono fun j ⟨N, k1, k2, k3, k4⟩ => ?_⟩
      rw [k4, ← pos N k1]
      simp only [h0, ite_true]
      omega
    · refine ⟨mosaicTime m u = 1, key.mono fun j ⟨N, k1, k2, k3, k4⟩ => ?_⟩
      rw [k4, ← stop N (by omega)]
      simp only [h0, ite_false]
      omega
  | _ => cases hr
end jump

theorem use_all_jump (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (k : ℕ)
    (hA : Apart p ω h m S n (.beforeJump i) ∨ Anch p ω h m S n (.beforeJump i)) (hS : ∀ᶠ j in atTop, (S j).Pairwise fun a b => a.2 < b.2) :
    Settled S fun j => ((pc p ω h m i r j).inputs[k]?).getD [] := by
  have F := jump_facts E hi ha hj
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := holds_fixed E hi ha hj hr
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ((pc p ω h m i r j).inputs[k]?).getD [] =
        if g then ((z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]?).getD [] else [] := by
      filter_upwards [F, hg] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 z' e' h4'
      cases h4.1.symm.trans h4'.1; cases h4.2.symm.trans h4'.2
      have : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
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
      refine use_jump E hi ha hj (jump_live E hi ha hj) s g False hA hS ?_
      obtain ⟨s1, hs1⟩ := ring_side E hi ha hj hr
      filter_upwards [F, e, hs1, ring_big E hi ha hj 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 h10 z' hz' v b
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
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.bridge a ε) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := bridge_side E.set hi ha hj hstep (F.mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
    have e : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ((pc p ω h m i (.bridge a ε) j).inputs[k]?).getD [] =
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
      refine use_jump E hi ha hj (jump_live E hi ha hj) s True (s = s1) hA hS ?_
      filter_upwards [F, e, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 z' hz' v b
      cases h4.1.symm.trans hz'
      obtain ⟨q, hst⟩ := h9 z e h4
      obtain ⟨k1, -, -, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
      obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
      rw [h8 z e h4, hs, stp, after_eq h3, sideLen_eq h10, List.mem_map]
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

end CriticalFK.P1647
