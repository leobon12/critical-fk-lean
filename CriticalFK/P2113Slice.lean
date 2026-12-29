import CriticalFK.P2113Rim

/-! P2113: ends of slices and numbers of inner bases are pairs of readings of the two runs. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1153 P1374 P1513

theorem jump_unique {x : PalmSample} {P h m n i w e w' e'} (H : P965.jumpAt x P h m n i w e) (H' : P965.jumpAt x P h m n i w' e') : w = w' ∧ e = e' :=
  ⟨Option.some.inj (H.1.symm.trans H'.1), Option.some.inj (H.2.symm.trans H'.2)⟩

theorem jump_moves {r : MosaicRequest} (h : r.isJump = true) : P866.moves r = true := by cases r <;> first | rfl | cases h
theorem ring_jump {r : MosaicRequest} (h : P865.isRing r = true) : r.isJump = true := by cases r <;> first | rfl | cases h
theorem ring_chunk {r : MosaicRequest} (h : r.isJump = true) (h' : r.isChunk = true) : P865.isRing r = true := by
  cases r with
  | central t u => cases h
  | face | chunk => rfl
  | _ => cases h'
theorem beg_jump {i : ℕ} {r : MosaicRequest} (h : r.isJump = true) : P1983.beg i r = .beforeJump i ∧ P1983.en i r = .afterJump i := by cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ}

/-- The length of a ring from the side of its step. -/
theorem ring_len {A : Run} {j : ℕ} (hA : Adms (A.stage j)) {i r} (hi : (mosaicRequests A.h)[i]? = some r) (hj : r.isJump = true) {w e s runs} (H : P965.jumpAt (A.X j) (A.P j) A.h A.m r.address i w e) (hs : e.step = .face s runs) :
    (runs.length : ℤ) = A.low r.address (P1983.en i r) (P1983.en i r) s j - A.low r.address (P1983.beg i r) (P1983.beg i r) s j + 2 ∧
      ((w.frame.sideList s).length : ℤ) = A.low r.address (P1983.beg i r) (P1983.beg i r) s j := by
  have h1 := ((step_lengths H.1 H.2).2 s runs hs).2.1
  have h2 := after_eq (h := A.h) (des (S := A.stage j) hA hi hj)
  rw [(beg_jump hj).1, (beg_jump hj).2, point_low, point_low]
  have e1 : Stp (A.stage j) r.address (.afterJump i) = Stp (A.stage j) r.address (.beforeJump i) + 1 := h2
  have h1 : ((sideLen (A.X j) r.address (Stp (A.stage j) r.address (.beforeJump i) + 1) s : ℕ) : ℤ) = sideLen (A.X j) r.address (Stp (A.stage j) r.address (.beforeJump i)) s + runs.length - 2 := h1
  rw [e1, h1]
  refine ⟨by ring, ?_⟩
  have hz : mosaicState (A.X j) r.address (Stp (A.stage j) r.address (.beforeJump i)) = some w := H.1
  simp only [sideLen, hz]; rfl

/-- The end of a slice is no jump. -/
theorem cut_time (S : Pt p z h) {i r} (hi : (mosaicRequests h)[i]? = some r) (hc : P1681.Cuts r) (b : Bool) :
    (run p z h).cut i b ∈ r.times ∧ ((run p z h).cut i b = .start ∨ (run p z h).cut i b = .stop ∨ Neutral ((run p z h).cut i b)) := by
  have hi' : (mosaicRequests (run p z h).h)[i]? = some r := hi
  unfold Run.cut
  rw [hi']
  rcases hc with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩
  · refine ⟨by cases b <;> simp [MosaicRequest.times], central_ends S.rings.legal (List.mem_of_getElem? hi) (by cases b <;> simp)⟩
  · refine ⟨by cases b <;> simp [MosaicRequest.times], ?_⟩
    rcases ring_ends S.rings.legal (.inr ⟨ε, t, u, hi, by cases b <;> simp⟩ : RingCut h i n (if b then u else t)) with h1 | h1 | ⟨_, _, _, _, _, h1⟩
    exacts [.inl h1, .inr (.inl h1), .inr (.inr h1)]

theorem num_start (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) : P1681.ringNum x P h m false i .start = 0 := by simp [P1681.ringNum, mosaicTime]
theorem num_stop (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) : P1681.ringNum x P h m false i .stop = P1681.ringLen x P h m i := by simp [P1681.ringNum, mosaicTime]
end one

section duo
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
variable (D : Duo p z h p' z' h')
include D

/-- The ends of two slices with one number are alike. -/
theorem Duo.cut_cases {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hc : P1681.Cuts r) (b : Bool) :
    ((run p z h).cut i b = .start ∧ (run p' z' h').cut i b = .start) ∨ ((run p z h).cut i b = .stop ∧ (run p' z' h').cut i b = .stop) ∨ (Neutral ((run p z h).cut i b) ∧ Neutral ((run p' z' h').cut i b)) := by
  have hf := (D.form.form _ _ _ h1 h2).1
  have a := (cut_time D.one h1 hc b).2
  have a' := (cut_time D.two h2 (same_cuts hf hc) b).2
  have st : SameTime ((run p z h).cut i b) ((run p' z' h').cut i b) := by
    have h1' : (mosaicRequests (run p z h).h)[i]? = some r := h1
    have h2' : (mosaicRequests (run p' z' h').h)[i]? = some r' := h2
    unfold Run.cut
    rw [h1', h2']
    rcases hc with ⟨t, u, rfl⟩ | ⟨n, ε, t, u, rfl⟩ <;> cases r' <;> first | exact hf.elim | (cases b <;> first | exact hf.1 | exact hf.2)
  generalize (run p z h).cut i b = t at *
  generalize (run p' z' h').cut i b = t' at *
  rcases a with rfl | rfl | ⟨lo, hi, k, rfl⟩ <;> rcases a' with rfl | rfl | ⟨lo', hi', k', rfl⟩ <;> first | exact st.elim | skip
  exacts [.inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), .inr (.inr ⟨⟨_, _, _, rfl⟩, _, _, _, rfl⟩)]

/-- **Side and length of a designated ring.** -/
theorem Duo.ring_data {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hr : P865.isRing r = true) :
    ∃ s : F14.Side, (∀ᶠ j in atTop, ∀ w e s' runs, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e → e.step = .face s' runs → s' = s) ∧
      (∀ᶠ j in atTop, ∀ w e s' runs, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → e.step = .face s' runs → s' = s) ∧
      Both (run p z h) (run p' z' h') (Rings p z h p' z' h') r.address r'.address
        (fun j => (run p z h).low r.address (P1983.en i r) (P1983.en i r) s j - (run p z h).low r.address (P1983.beg i r) (P1983.beg i r) s j + 2)
        fun j => (run p' z' h').low r'.address (P1983.en i r') (P1983.en i r') s j - (run p' z' h').low r'.address (P1983.beg i r') (P1983.beg i r') s j + 2 := by
  have hj := ring_jump hr
  have hf := (D.form.form _ _ _ h1 h2).1
  have hj' : r'.isJump = true := (P2111.same_jump' hf).trans hj
  obtain ⟨s, hs⟩ := D.one.sides h1 hj
  have m := jump_moves hj
  have m' := jump_moves hj'
  refine ⟨s, ?_, ?_, ((Both.low s (.last h1 h2 rfl rfl m m') (.last h1 h2 rfl rfl m m')).sub (.low s (.first h1 h2 rfl rfl m m') (.first h1 h2 rfl rfl m m'))).addc 2⟩
  · filter_upwards [hs, D.one.site.adm] with j hs hA w e s' runs k1 k2
    obtain ⟨w', e', k3, k4, -⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    obtain ⟨-, rfl⟩ := jump_unique k1 k3
    have := hs _ k4
    rw [k2] at this; exact this
  · filter_upwards [hs, D.one.site.adm, D.two.site.adm, D.link.side h1 h2 hj hj'] with j hs hA hA' hS w e s' runs k1 k2
    obtain ⟨w', e', k3, k4, -⟩ := jump_data (S := (run p' z' h').stage j) hA' h2 hj'
    obtain ⟨-, rfl⟩ := jump_unique k1 k3
    obtain ⟨w₁, e₁, -, k5, -⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    rw [k4, k5] at hS
    have := hs _ k5
    have hS : e₁.step.side = e.step.side := Option.some.inj hS
    rw [hS, k2] at this; exact this

/-- The length of a ring of a jump request. -/
theorem Duo.ring_len {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hr : P865.isRing r = true) :
    ∃ N N', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') r.address r'.address N N' ∧
      (∀ᶠ j in atTop, ∃ w e s runs, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e ∧ e.step = .face s runs ∧ (runs.length : ℤ) = N j) ∧
      ∀ᶠ j in atTop, ∃ w e s runs, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e ∧ e.step = .face s runs ∧ (runs.length : ℤ) = N' j := by
  obtain ⟨s, k1, k2, H⟩ := D.ring_data h1 h2 hr
  have hj := ring_jump hr
  have hf := (D.form.form _ _ _ h1 h2).1
  have hj' : r'.isJump = true := (P2111.same_jump' hf).trans hj
  have hr' : P865.isRing r' = true := by cases r <;> cases r' <;> first | rfl | exact hf.elim | cases hr
  refine ⟨_, _, H, ?_, ?_⟩
  · filter_upwards [k1, D.one.site.adm] with j k1 hA
    obtain ⟨w, e, a, -, -, -, ⟨-, b⟩ | ⟨s', runs, b, -⟩⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    · rw [hr] at b; cases b
    · obtain rfl := k1 _ _ _ _ a b
      exact ⟨w, e, _, runs, a, b, (P2113.ring_len (A := run p z h) hA h1 hj a b).1⟩
  · filter_upwards [k2, D.two.site.adm] with j k1 hA
    obtain ⟨w, e, a, -, -, -, ⟨-, b⟩ | ⟨s', runs, b, -⟩⟩ := jump_data (S := (run p' z' h').stage j) hA h2 hj'
    · rw [hr'] at b; cases b
    · obtain rfl := k1 _ _ _ _ a b
      exact ⟨w, e, _, runs, a, b, (P2113.ring_len (A := run p' z' h') hA h2 hj' a b).1⟩

/-- **The ends of a slice** are a pair at the caller of the ring. -/
theorem Duo.slice_pair {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hr : P865.isRing r = true) (b : Bool) :
    ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') r.address r'.address y y' ∧ ∀ᶠ j in atTop, ((((run p z h).stage j).slice i b : ℕ) : ℤ) = y j ∧ ((((run p' z' h').stage j).slice i b : ℕ) : ℤ) = y' j := by
  obtain ⟨N, N', H, k1, k2⟩ := D.ring_len h1 h2 hr
  have hf := (D.form.form _ _ _ h1 h2).1
  have hn := D.caller (name_of D h1 h2)
  cases r with
  | face n ε =>
    cases r' with
    | face n' ε' =>
      cases b with
      | false =>
        refine ⟨_, _, .const _ _ 0, ?_⟩
        filter_upwards [k1, k2, D.one.site.adm, D.two.site.adm] with j ⟨w, e, s, runs, a, b, _⟩ ⟨w', e', s', runs', a', b', _⟩ hA hA'
        rw [face_slice (S := (run p z h).stage j) hA h1 a b, face_slice (S := (run p' z' h').stage j) hA' h2 a' b']
        exact ⟨rfl, rfl⟩
      | true =>
        refine ⟨_, _, H, ?_⟩
        filter_upwards [k1, k2, D.one.site.adm, D.two.site.adm] with j ⟨w, e, s, runs, a, b, c⟩ ⟨w', e', s', runs', a', b', c'⟩ hA hA'
        rw [face_slice (S := (run p z h).stage j) hA h1 a b, face_slice (S := (run p' z' h').stage j) hA' h2 a' b']
        exact ⟨c, c'⟩
    | _ => exact hf.elim
  | chunk n ε t u =>
    have hc : P1681.Cuts (.chunk n ε t u) := .inr ⟨_, _, _, _, rfl⟩
    cases r' with
    | chunk n' ε' t' u' =>
      have hc' : P1681.Cuts (.chunk n' ε' t' u') := .inr ⟨_, _, _, _, rfl⟩
      have e1 : ∀ᶠ j in atTop, ((((run p z h).stage j).slice i b : ℕ) : ℤ) = (run p z h).ring false i b j ∧ ((((run p' z' h').stage j).slice i b : ℕ) : ℤ) = (run p' z' h').ring false i b j := by
        filter_upwards [D.one.site.adm, D.two.site.adm] with j hA hA'
        exact ⟨slice_ring (A := run p z h) hA h1 hc b, slice_ring (A := run p' z' h') hA' h2 hc' b⟩
      rcases D.cut_cases h1 h2 hc b with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩
      · refine ⟨_, _, .const _ _ 0, e1.mono fun j hj => ?_⟩
        rw [hj.1, hj.2]; unfold Run.ring; rw [a, a', num_start, num_start]; exact ⟨rfl, rfl⟩
      · refine ⟨_, _, H, ?_⟩
        filter_upwards [e1, k1, k2] with j hj ⟨w, e, s, runs, b1, b2, b3⟩ ⟨w', e', s', runs', c1, c2, c3⟩
        rw [hj.1, hj.2, ← b3, ← c3]; unfold Run.ring; rw [a, a', num_stop, num_stop]
        exact ⟨congrArg Nat.cast (P1681.ringLen_chunk h1 b1 b2), congrArg Nat.cast (P1681.ringLen_chunk h2 c1 c2)⟩
      · refine ⟨_, _, .ring (b := false) (i := i) (e := b) ⟨⟨⟨_, h1, hc, (cut_time D.one h1 hc b).1⟩, a, ?_⟩, ⟨_, h2, hc', (cut_time D.two h2 hc' b).1⟩, a', ?_⟩, e1⟩
        · exact P1681.Reach.outside D.one.site.ready h1 hn.1
        · exact P1681.Reach.outside D.two.site.ready h2 hn.2
    | _ => exact hf.elim
  | _ => cases hr

/-- **The inner bases up to the end of a slice** are a pair at the caller inside of the ring. -/
theorem Duo.inner_pair {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hr : P865.isRing r = true) {n n'} (hn : Name h h' n n')
    (b1 : ∀ᶠ j in atTop, ∃ w e, P965.BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e) (b2 : ∀ᶠ j in atTop, ∃ w e, P965.BornAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address n' i w e) (b : Bool) :
    ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y' ∧ (∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e →
        (innerBefore (facePanel (p.finite j z.1).2.1 w e) (((run p z h).stage j).slice i b) : ℤ) = y j) ∧
      ∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → (innerBefore (facePanel (p'.finite j z'.1).2.1 w e) (((run p' z' h').stage j).slice i b) : ℤ) = y' j := by
  obtain ⟨N, N', -, k1, k2⟩ := D.ring_len h1 h2 hr
  have hf := (D.form.form _ _ _ h1 h2).1
  have hj := ring_jump hr
  have hj' : r'.isJump = true := (P2111.same_jump' hf).trans hj
  have hcA : r.isChunk = true := by cases r <;> first | rfl | cases hr
  have hcB : r'.isChunk = true := (same_chunk hf).trans hcA
  have hL := D.long hn 0
  have K := D.caller hn
  -- all of the ring, and nothing
  have F1 : ∀ᶠ j in atTop, ∃ w e s runs, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e ∧ e.step = .face s runs ∧ (innerBefore (facePanel (p.finite j z.1).2.1 w e) runs.length : ℤ) = (run p z h).rim n j := by
    filter_upwards [k1, b1, D.one.site.adm, hL.1] with j ⟨w, e, s, runs, a1, a2, _⟩ ⟨w', e', a3⟩ hA h0
    obtain ⟨rfl, rfl⟩ := jump_unique a1 a3.1
    obtain ⟨-, q1, q2⟩ := inside_le (S := (run p z h).stage j) hA h1 hj a3 a2 hcA h0 b
    exact ⟨w, e, s, runs, a1, a2, by rw [show innerBefore (facePanel (p.finite j z.1).2.1 w e) runs.length = _ from q2]; exact q1⟩
  have F2 : ∀ᶠ j in atTop, ∃ w e s runs, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e ∧ e.step = .face s runs ∧ (innerBefore (facePanel (p'.finite j z'.1).2.1 w e) runs.length : ℤ) = (run p' z' h').rim n' j := by
    filter_upwards [k2, b2, D.two.site.adm, hL.2] with j ⟨w, e, s, runs, a1, a2, _⟩ ⟨w', e', a3⟩ hA h0
    obtain ⟨rfl, rfl⟩ := jump_unique a1 a3.1
    obtain ⟨-, q1, q2⟩ := inside_le (S := (run p' z' h').stage j) hA h2 hj' a3 a2 hcB h0 b
    exact ⟨w, e, s, runs, a1, a2, by rw [show innerBefore (facePanel (p'.finite j z'.1).2.1 w e) runs.length = _ from q2]; exact q1⟩
  have zero : ∀ {k : ℕ+} {M : ST1.Decorated k} (q : RingPanel M), innerBefore q 0 = 0 := fun q => by simp [innerBefore]
  have none_ : (∀ᶠ j in atTop, ((run p z h).stage j).slice i b = 0 ∧ ((run p' z' h').stage j).slice i b = 0) → _ := fun H =>
    (⟨_, _, .const n n' 0, H.mono fun j hj w e _ => by rw [hj.1, zero]; rfl, H.mono fun j hj w e _ => by rw [hj.2, zero]; rfl⟩ : ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y' ∧ (∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e →
        (innerBefore (facePanel (p.finite j z.1).2.1 w e) (((run p z h).stage j).slice i b) : ℤ) = y j) ∧
      ∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → (innerBefore (facePanel (p'.finite j z'.1).2.1 w e) (((run p' z' h').stage j).slice i b) : ℤ) = y' j)
  have all_ : (∀ᶠ j in atTop, ∀ w e s runs, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e → e.step = .face s runs → ((run p z h).stage j).slice i b = runs.length) →
      (∀ᶠ j in atTop, ∀ w e s runs, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → e.step = .face s runs → ((run p' z' h').stage j).slice i b = runs.length) → _ := fun H H' =>
    (⟨_, _, D.rims hn, by
        filter_upwards [H, F1] with j hj ⟨w, e, s, runs, a1, a2, a3⟩ w' e' a4
        obtain ⟨rfl, rfl⟩ := jump_unique a1 a4
        rw [hj _ _ _ _ a1 a2]; exact a3, by
        filter_upwards [H', F2] with j hj ⟨w, e, s, runs, a1, a2, a3⟩ w' e' a4
        obtain ⟨rfl, rfl⟩ := jump_unique a1 a4
        rw [hj _ _ _ _ a1 a2]; exact a3⟩ : ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y' ∧ (∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e →
        (innerBefore (facePanel (p.finite j z.1).2.1 w e) (((run p z h).stage j).slice i b) : ℤ) = y j) ∧
      ∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → (innerBefore (facePanel (p'.finite j z'.1).2.1 w e) (((run p' z' h').stage j).slice i b) : ℤ) = y' j)
  cases r with
  | face m ε =>
    cases r' with
    | face m' ε' =>
      have k1' : ∀ᶠ j in atTop, ∀ w e s runs, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 m i w e → e.step = .face s runs → ((run p z h).stage j).slice i b = if b then runs.length else 0 :=
        D.one.site.adm.mono fun j hA w e s runs a c => face_slice (S := (run p z h).stage j) hA h1 a c b
      have k2' : ∀ᶠ j in atTop, ∀ w e s runs, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 m' i w e → e.step = .face s runs → ((run p' z' h').stage j).slice i b = if b then runs.length else 0 :=
        D.two.site.adm.mono fun j hA w e s runs a c => face_slice (S := (run p' z' h').stage j) hA h2 a c b
      cases b with
      | false => exact none_ (by filter_upwards [k1, k2, k1', k2'] with j ⟨w, e, s, runs, a1, a2, _⟩ ⟨w', e', s', runs', c1, c2, _⟩ q1 q2 using ⟨q1 _ _ _ _ a1 a2, q2 _ _ _ _ c1 c2⟩)
      | true => exact all_ k1' k2'
    | _ => exact hf.elim
  | chunk m ε t u =>
    have hc : P1681.Cuts (.chunk m ε t u) := .inr ⟨_, _, _, _, rfl⟩
    cases r' with
    | chunk m' ε' t' u' =>
      have hc' : P1681.Cuts (.chunk m' ε' t' u') := .inr ⟨_, _, _, _, rfl⟩
      have e1 : ∀ᶠ j in atTop, ((run p z h).stage j).slice i b = P1681.ringNum (p.finite j z.1) (p.scale j) h z.2 false i ((run p z h).cut i b) :=
        D.one.site.adm.mono fun j hA => Nat.cast_injective (R := ℤ) (slice_ring (A := run p z h) hA h1 hc b)
      have e2 : ∀ᶠ j in atTop, ((run p' z' h').stage j).slice i b = P1681.ringNum (p'.finite j z'.1) (p'.scale j) h' z'.2 false i ((run p' z' h').cut i b) :=
        D.two.site.adm.mono fun j hA => Nat.cast_injective (R := ℤ) (slice_ring (A := run p' z' h') hA h2 hc' b)
      rcases D.cut_cases h1 h2 hc b with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩
      · exact none_ (by filter_upwards [e1, e2] with j q1 q2; rw [q1, q2, a, a', num_start, num_start]; exact ⟨rfl, rfl⟩)
      · exact all_ (e1.mono fun j q w e s runs c1 c2 => by rw [q, a, num_stop]; exact P1681.ringLen_chunk h1 c1 c2) (e2.mono fun j q w e s runs c1 c2 => by rw [q, a', num_stop]; exact P1681.ringLen_chunk h2 c1 c2)
      · refine ⟨_, _, .ring (b := true) (i := i) (e := b) ⟨⟨⟨_, h1, hc, (cut_time D.one h1 hc b).1⟩, a, ?_⟩, ⟨_, h2, hc', (cut_time D.two h2 hc' b).1⟩, a', ?_⟩, ?_, ?_⟩
        · refine P1681.Reach.inside D.one.site.ready h1 ?_
          filter_upwards [k1, b1] with j ⟨w, e, s, runs, a1, a2, _⟩ ⟨w', e', a3⟩
          obtain ⟨rfl, rfl⟩ := jump_unique a1 a3.1
          exact ⟨w, e, a3, by rw [a2]; rfl⟩
        · refine P1681.Reach.inside D.two.site.ready h2 ?_
          filter_upwards [k2, b2] with j ⟨w, e, s, runs, a1, a2, _⟩ ⟨w', e', a3⟩
          obtain ⟨rfl, rfl⟩ := jump_unique a1 a3.1
          exact ⟨w, e, a3, by rw [a2]; rfl⟩
        · filter_upwards [k1, e1] with j ⟨w, e, s, runs, a1, a2, _⟩ q w' e' a3
          obtain ⟨rfl, rfl⟩ := jump_unique a1 a3
          refine congrArg Nat.cast ?_
          rw [q]
          refine Eq.trans ?_ (show P1681.ringNum (p.finite j z.1) (p.scale j) h z.2 true i ((run p z h).cut i b) = _ from P1681.ringNum_chunk h1 a1 a2).symm
          congr 1
          simp only [P1681.ringNum, Bool.false_eq_true, ite_false, P1681.ringLen_chunk h1 a1 a2]
        · filter_upwards [k2, e2] with j ⟨w, e, s, runs, a1, a2, _⟩ q w' e' a3
          obtain ⟨rfl, rfl⟩ := jump_unique a1 a3
          refine congrArg Nat.cast ?_
          rw [q]
          refine Eq.trans ?_ (show P1681.ringNum (p'.finite j z'.1) (p'.scale j) h' z'.2 true i ((run p' z' h').cut i b) = _ from P1681.ringNum_chunk h2 a1 a2).symm
          congr 1
          simp only [P1681.ringNum, Bool.false_eq_true, ite_false, P1681.ringLen_chunk h2 a1 a2]
    | _ => exact hf.elim
  | _ => cases hr
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.inner_pair
