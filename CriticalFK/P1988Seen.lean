import CriticalFK.P1988Alias
import CriticalFK.P1988Lists

/-! P1988: the readings of a sequence of charts which is a subsequence with other tapes are readings of the old sequence. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1988
open I01 S03 S08 P965 P1893 P1920
open P873 (child)
open P1302 (callers childStep readsTarget setTape)
open P1514 (birthStep)
open P1751 (requests)

section one
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds} (R : Retaped c P m x u) {a : S12.Address} (ha : readsTarget c a)
include R ha

theorem move_side (l : ℕ) (s : F14.Side) : sideLen (setTape x u) a l s = sideLen x a l s :=
  congrArg (fun o : Option (PeelState (ST1.representative x.2.1.1.1)) =>
    (o.map fun z : PeelState (ST1.representative x.2.1.1.1) => (z.frame.sideList s).length).getD 0) ((R.reader a ha).2 l)

theorem move_low (l r : ℕ) (s : F14.Side) : P965.low (setTape x u) a l r s = P965.low x a l r s := by
  unfold P965.low; simp only [move_side R ha]

theorem move_jumps (K : ℝ) (ε : ℚ) (f : Bool) : mosaicJumpIndices (setTape x u) a K ε f = mosaicJumpIndices x a K ε f :=
  congrArg (fun l : List (PeelEvent (ST1.representative x.2.1.1.1)) => (List.range l.length).filter fun i =>
    match ((l[i]?).map (fun e : PeelEvent (ST1.representative x.2.1.1.1) => e.step) : Option F14.Step) with
    | some (.bridge _ j) => !f ∧ (ε:ℝ)*K < j
    | some (.face _ runs) => f ∧ (ε:ℝ)*K < max runs.length runs.sum
    | none => false) (R.reader a ha).1

theorem move_birth (s : ℕ) : birthStep (setTape x u) a s = birthStep x a s := by
  unfold birthStep
  cases (Encodable.decode s : Option (Bool × ℚ × ℕ)) with
  | none => rfl
  | some q => exact congrArg (fun l : List ℕ => (l[q.2.2]?).getD 0) (move_jumps R ha _ _ _)

theorem move_designated (i : ℕ) : designatedStep (setTape x u) P (requests c) m a i = designatedStep x P (requests c) m a i := by
  unfold designatedStep
  cases (requests c)[i]? with
  | none => rfl
  | some r =>
    cases r with
    | bridge b ε | face b ε | chunk b ε s t =>
      dsimp only
      split_ifs with hb
      · exact congrArg (fun l : List ℕ => l[m.2[i]?.getD 0]?) (move_jumps R ha _ _ _)
      · rfl
    | _ => rfl

theorem move_stp (t : MosaicTime) : stp c P m (setTape x u) a t = stp c P m x a t := by
  unfold stp
  cases t with
  | stop => exact congrArg List.length (R.reader a ha).1
  | beforeJump i | afterJump i => simp only [requestStep, move_designated R ha]
  | _ => rfl

theorem move_jump {i : ℕ} {z e} : jumpAt (setTape x u) P c.key.requests m a i z e ↔ jumpAt x P c.key.requests m a i z e := by
  unfold jumpAt
  have h1 : requestStep (setTape x u) P (mosaicRequests c.key.requests) m a (.beforeJump i) = requestStep x P (mosaicRequests c.key.requests) m a (.beforeJump i) :=
    move_stp R ha _
  rw [h1, (R.reader a ha).2, (R.reader a ha).1]
  exact Iff.rfl
end one

/-- The event of a ring request. -/
theorem ring_event {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : Draft c P m x) {n : S12.Address} {i : ℕ} {ε a b}
    (hi : (requests c)[i]? = some (.chunk n ε a b)) : ∃ z e s runs, jumpAt x P c.key.requests m n i z e ∧ e.step = .face s runs := by
  obtain ⟨z, e, h1, h2, h3, h4, h5⟩ := P1647.jump_read (x := x) hi rfl (P1981.legal D hi)
  obtain ⟨-, e1, -, s, runs, -, -, -, k1, -, hs, -⟩ := P865.ring_read (x := x) (r := .chunk n ε a b) rfl (P1981.legal D hi)
  obtain rfl : e = e1 := by simpa using h5.symm.trans k1
  have h6 : requestStep x P (mosaicRequests c.key.requests) m n (.beforeJump i) = _ := (P1986.jump_stp D hi rfl).1
  exact ⟨z, e, s, runs, ⟨by rw [h6]; exact h2, by rw [h6]; exact h3⟩, hs⟩

theorem jump_inj {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks} {n : S12.Address} {i : ℕ} {z e z' e'} (h1 : jumpAt x P h m n i z e) (h2 : jumpAt x P h m n i z' e') :
    z = z' ∧ e = e' := ⟨Option.some.inj (h1.1.symm.trans h2.1), Option.some.inj (h1.2.symm.trans h2.2)⟩

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample}

/-- **READINGS GO BACK.** The caller n is in the new charts the caller p of the chart, perhaps under another name. -/
theorem seen_back (E : Firm c Q M X) {ψ : ℕ → ℕ} {u : ℕ → Seeds} (R : ∀ j, Retaped c (Q (ψ j)) (M (ψ j)) (X (ψ j)) (u j)) {n : S12.Address} {y' : ℕ → ℤ}
    (H : Seen c (fun j => Q (ψ j)) (fun j => M (ψ j)) (fun j => setTape (X (ψ j)) (u j)) n y') : ∀ p ∈ callers c,
    (∀ᶠ j in atTop, mosaicCaller (setTape (X (ψ j)) (u j)) n = mosaicCaller (setTape (X (ψ j)) (u j)) p) →
      ∃ y, Seen c Q M X p y ∧ ∀ᶠ j in atTop, y' j = y (ψ j) := by
  have same : ∀ {n p : S12.Address}, n ∈ callers c → p ∈ callers c → (∃ j, mosaicCaller (setTape (X (ψ j)) (u j)) n = mosaicCaller (setTape (X (ψ j)) (u j)) p) → n = p := by
    rintro n p hn hp ⟨j, h⟩
    obtain ⟨d, hd⟩ := caller_ex (R j).draft hn
    exact unique (R j).draft hn hp hd (h.symm.trans hd) rfl
  induction H with
  | const n k => exact fun p _ _ => ⟨_, .const p k, .of_forall fun _ => rfl⟩
  | rim n =>
    intro p hp hh
    refine ⟨_, .rim p, hh.mono fun j h => ?_⟩
    have h1 := h.trans ((R j).caller p hp)
    exact congrArg (fun o : Option (FanCaller (ST1.representative (X (ψ j)).2.1.1.1)) => (o.map fun c => (c.disk.boundary.length : ℤ)).getD 0) h1
  | @low n t v s hn ht hv =>
    intro p hp hh
    obtain rfl := same (reads_mem hn) hp hh.exists
    refine ⟨_, .low s hn ht hv, .of_forall fun j => ?_⟩
    dsimp only
    rw [move_low (R j) hn, move_stp (R j) hn, move_stp (R j) hn]
  | @source n hn =>
    intro p hp hh
    obtain rfl := same (reads_mem hn) hp hh.exists
    refine ⟨_, .source hn, .of_forall fun j => ?_⟩
    exact congrArg (fun o : Option (FanCaller (ST1.representative (X (ψ j)).2.1.1.1)) => (o.map fun c => (c.sourceIndex : ℤ)).getD 0) ((R j).caller n hp)
  | sub h1 h2 ih1 ih2 =>
    intro p hp hh
    obtain ⟨y1, a1, b1⟩ := ih1 p hp hh
    obtain ⟨y2, a2, b2⟩ := ih2 p hp hh
    exact ⟨_, a1.sub a2, (b1.and b2).mono fun j h => by dsimp only; rw [h.1, h.2]⟩
  | congr h1 h2 ih =>
    intro p hp hh
    obtain ⟨y1, a1, b1⟩ := ih p hp hh
    exact ⟨y1, a1, (b1.and h2).mono fun j h => h.2.symm.trans h.1⟩
  | @up n n' i y h1 h2 ih =>
    intro p hp hh
    have key : ∀ᶠ j in atTop, ∃ b s, p = child b s ∧ mosaicCaller (setTape (X (ψ j)) (u j)) n = mosaicCaller (setTape (X (ψ j)) (u j)) b ∧
        ∃ e σ k, (mosaicTrace (setTape (X (ψ j)) (u j)) n)[birthStep (setTape (X (ψ j)) (u j)) b s]? = some e ∧ e.step = .bridge σ k := by
      filter_upwards [h2, hh] with j ⟨z, e, σ, k, ⟨⟨a1, a2⟩, c0, a3, a4⟩, a5⟩ h
      obtain ⟨b, s, b1, b2, b3⟩ := parent_of (R j).draft hp a3 a2 (h.symm.trans a4)
      exact ⟨b, s, b1, b2, e, σ, k, by rw [b3]; exact a2, a5⟩
    obtain ⟨j0, b, s, rfl, k1, e, σ, k, k2, k3⟩ := key.exists
    have hr := P1981.kid_reads (E.draft 0).2 hp
    have hb := reads_mem hr
    obtain ⟨y0, a1, a2⟩ := ih b hb (key.mono fun j ⟨b', s', h1, h2, _⟩ => by
      have := congrArg List.dropLast h1
      rw [P1596.child_drop, P1596.child_drop] at this
      rw [this]; exact h2)
    obtain ⟨i0, r, K⟩ := kid E hp
    have hup : ¬ (P1923.isUp r = true) := by
      intro hup
      obtain ⟨z', e', c1, c2⟩ := (K (ψ j0)).born
      rw [ite_eq_left hup] at c2
      obtain ⟨σ', runs, c2⟩ := c2
      have c3 := c1.1.2
      rw [show requestStep (X (ψ j0)) (Q (ψ j0)) (mosaicRequests c.key.requests) (M (ψ j0)) b (.beforeJump i0) = birthStep (X (ψ j0)) b s from (K (ψ j0)).step] at c3
      rw [trace_same k1, move_birth (R j0) hr, ((R j0).reader b hr).1] at k2
      cases c3.symm.trans k2
      rw [k3] at c2; cases c2
    refine ⟨y0, a1.up (i := i0) (.of_forall fun j => ?_), a2⟩
    obtain ⟨z', e', c1, c2⟩ := (K j).born
    rw [ite_eq_right hup] at c2
    obtain ⟨σ', k', c2⟩ := c2
    exact ⟨z', e', σ', k', c1, c2⟩
  | @slice n i ε a b t N hi ht hN =>
    intro p hp hh
    have hr : readsTarget c n := P1981.reads_jump hi rfl
    obtain rfl := same (reads_mem hr) hp hh.exists
    choose z e s runs h1 h2 using fun j => ring_event (E.draft j).2 hi
    refine ⟨_, .slice (N := fun j => (runs j).length) hi ht (.of_forall fun j => ⟨z j, e j, s j, runs j, h1 j, h2 j, rfl⟩), ?_⟩
    filter_upwards [hN] with j ⟨z', e', s', runs', g1, g2, g3⟩
    obtain ⟨-, g4⟩ := jump_inj ((move_jump (R j) hr).1 g1) (h1 (ψ j))
    subst g4
    have := (h2 (ψ j)).symm.trans g2
    cases this
    rw [g3]
  | @blue a b t hi ht =>
    intro p hp hh
    obtain rfl := same (P1983.nil_mem (E.draft 0).2) hp hh.exists
    exact ⟨_, .blue hi ht, .of_forall fun j => rfl⟩
  | @red a b t hi ht =>
    intro p hp hh
    obtain rfl := same (E.draft 0).2.2.2.1.2.2.2 hp hh.exists
    exact ⟨_, .red hi ht, .of_forall fun j => rfl⟩
  | @inner n n' i ε a b t y hi ht h =>
    intro p hp hh
    have hr : readsTarget c n := P1981.reads_jump hi rfl
    obtain ⟨j0, ⟨z, e, σ, runs, ⟨⟨a1, a2⟩, c0, a3, a4⟩, a5, -⟩, h0⟩ := (h.and hh).exists
    obtain ⟨b', s, rfl, b2, b3⟩ := parent_of (R j0).draft hp a3 a2 (h0.symm.trans a4)
    obtain rfl := same (reads_mem hr) (P1981.kid_mem hp) ⟨j0, b2⟩
    obtain ⟨g1, g2⟩ := P1981.kid_ne n s
    have hstep : childStep (X (ψ j0)) (child n s) = designatedStep (X (ψ j0)) (Q (ψ j0)) (requests c) (M (ψ j0)) (child n s).dropLast i := by
      obtain ⟨d, hd⟩ := caller_ex (E.draft (ψ j0)).2 hp
      obtain ⟨-, l, -, -, k1, -⟩ := P1596.child_exists hd
      obtain ⟨-, -, k2, -⟩ := P1647.jump_read (x := X (ψ j0)) hi rfl (P1981.legal (E.draft (ψ j0)).2 hi)
      change designatedStep (X (ψ j0)) (Q (ψ j0)) (requests c) (M (ψ j0)) n i = _ at k2
      rw [P1596.child_drop, k1, k2, ← (P1986.jump_stp (E.draft (ψ j0)).2 hi rfl).1]
      rw [move_birth (R j0) hr, P1986.birth_child k1] at b3
      rw [b3]
      exact congrArg some (move_stp (R j0) hr _)
    have K : ∀ j, P1981.Kid c (Q j) (M j) (X j) n s i (.chunk n ε a b) := fun j =>
      P1981.kid_by (E.draft j).2 hp ⟨hi, rfl, (P1596.child_drop n s).symm, ((E.alike (ψ j0) j).child _ hp g1 g2 i (List.getElem?_eq_some_iff.1 hi).1).2 hstep⟩
    choose z' e' k1 k2 using fun j => (K j).born
    have k3 : ∀ j, ∃ σ runs, (e' j).step = .face σ runs := fun j => k2 j
    choose σ' runs' k3 using k3
    refine ⟨fun j => innerBefore (facePanel (X j).2.1 (z' j) (e' j)) ⌊((runs' j).length : ℝ) * mosaicTime (M j) t⌋₊,
      .inner hi ht (.of_forall fun j => ⟨z' j, e' j, σ' j, runs' j, k1 j, k3 j, rfl⟩), ?_⟩
    filter_upwards [h] with j ⟨z1, e1, σ1, runs1, m1, m2, m3⟩
    obtain ⟨g3, g4⟩ := jump_inj ((move_jump (R j) hr).1 m1.1) (k1 (ψ j)).1
    subst g3 g4
    cases (k3 (ψ j)).symm.trans m2
    rw [m3]; rfl

end CriticalFK.P1988
