import CriticalFK.P2128Step

/-! P2128: one bridge step in two scenes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
  {z' : PeelState (ST1.representative x'.1.1)} {e' : PeelEvent (ST1.representative x'.1.1)}

/-- The slots of one scene which a bridge uses up: the active one, those of the child, and the other side of the active edge. -/
theorem bridge_slot (H : Go x z e) {s j} (hs : e.step = .bridge s j) : ∃ A : TutteSide (ST1.representative x.1.1), (stk z.frame s)[0]? = some (lb A) ∧
    (stk z.frame s)[j+1]? = some (lb (tutteFlip _ A)) ∧ A ∉ range e.after.disk.dart ∧ tutteFlip _ A ∉ range e.after.disk.dart := by
  obtain ⟨A, h1, -, h2, h3⟩ := H.active
  obtain ⟨-, -, -, -, d, h4, h5⟩ := bridge_stk H.ev hs
  have : z.disk.dart d = A := lb_inj (h4.trans h1.symm)
  rw [H.loc.flip, this] at h5
  exact ⟨A, by rw [stk_zero, h1], h5, h2, h3⟩

theorem bridge_adv (H : Go x z e) (H' : Go x' z' e') {φ} (C : Child e.child e'.child φ) {s j} (hs : e.step = .bridge s j) (hs' : e'.step = .bridge s j) :
    Adv z e.after z' e'.after (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) := by
  have r1 : ringOf x z e = [] := by unfold ringOf; rw [hs]
  have r2 : ringOf x' z' e' = [] := by unfold ringOf; rw [hs']
  have fg0 {n : ℕ+} {M : ST1.Decorated n} : Fg ([] : List (TutteSide M)) = ∅ := Fg_plain (by simp)
  have bs0 {d d'} : ¬ Bs (ringOf x z e) (ringOf x' z' e') d d' := by
    rintro ⟨t, t', h, -⟩
    have := h.left
    rw [r1, fg0] at this; exact this
  obtain ⟨g1, g2, g3, g4, -⟩ := bridge_stk H.ev hs
  obtain ⟨g1', g2', g3', g4', -⟩ := bridge_stk H'.ev hs'
  obtain ⟨A, a0, a1, a2, a3⟩ := bridge_slot H hs
  obtain ⟨A', a0', a1', a2', a3'⟩ := bridge_slot H' hs'
  have len : (stk z.frame s).length = (z.frame.sideList s).length + 1 := by simp [stk]
  have len' : (stk z'.frame s).length = (z'.frame.sideList s).length + 1 := by simp [stk]
  -- the slots of the child
  have kid : ∀ i < j, ∀ a, boundaryDart e.child.filling.2 i = some a → ∃ i' < j, i' + 1 = (if s = .left then i + 1 else j - i) ∧
      (stk z.frame s)[i'+1]? = some (lb (e.child.dart a)) ∧ (stk z'.frame s)[i'+1]? = some (lb (e'.child.dart (φ a))) := by
    intro i hi a ha
    have h1 := bridge_child H.ev hs hi ha
    have h2 := bridge_child H'.ev hs' hi (C.rim i a ha)
    refine ⟨(if s = .left then i + 1 else j - i) - 1, by split_ifs <;> omega, by split_ifs <;> omega, ?_, ?_⟩
    · rw [show (if s = .left then i + 1 else j - i) - 1 + 1 = if s = .left then i + 1 else j - i by split_ifs <;> omega]; exact h1
    · rw [show (if s = .left then i + 1 else j - i) - 1 + 1 = if s = .left then i + 1 else j - i by split_ifs <;> omega]; exact h2
  have all : ∀ i < j, ∃ a, ¬ diskCrossed e.child.filling.2 a ∧ (stk z.frame s)[i+1]? = some (lb (e.child.dart a)) ∧ (stk z'.frame s)[i+1]? = some (lb (e'.child.dart (φ a))) := by
    intro i hi
    obtain ⟨a, ha⟩ := bd_exists e.child.filling.2 (by omega) (if s = .left then i else j - 1 - i)
    obtain ⟨i', -, h1, h2, h3⟩ := kid _ (by split_ifs <;> omega) a ha
    obtain rfl : i' = i := by split_ifs at h1 <;> omega
    exact ⟨a, Slot.uncrossed ⟨_, ha⟩, h2, h3⟩
  refine adv_of H H' C (by rw [r1, r2]; exact Pair.plain rfl (by simp) (by simp)) (fun t t' h => by have := h.left; rw [r1, fg0] at this; exact this.elim) (by rw [r1, fg0]; exact fun t h => h.elim) (by rw [r2, fg0]; exact fun t h => h.elim)
    s (j+2) [] [] rfl g2 g2' (by omega) (by omega) (by omega) g3 g3' (fun i hi => ?_) (fun i hi => absurd hi (by simp)) (fun i hi d d' h1 h2 => ?_)
    (fun i hi a ha => ?_) (fun d d' h => (bs0 h).elim)
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · rw [lb_inj (Option.some.inj (hd.symm.trans a0))]; exact a2
      · rw [lb_inj (Option.some.inj (hd.symm.trans a0'))]; exact a2'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain ⟨a, -, b1, b2⟩ := all i hij
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · rw [lb_inj (Option.some.inj (hd.symm.trans b1))]; exact disjoint_left.1 H.split.disj ⟨_, rfl⟩
      · rw [lb_inj (Option.some.inj (hd.symm.trans b2))]; exact disjoint_left.1 H'.split.disj ⟨_, rfl⟩
    · obtain rfl : i = j := by omega
      refine ⟨fun d hd => ?_, fun d hd => ?_⟩
      · rw [lb_inj (Option.some.inj (hd.symm.trans a1))]; exact a3
      · rw [lb_inj (Option.some.inj (hd.symm.trans a1'))]; exact a3'
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl := lb_inj (Option.some.inj (h1.symm.trans a0))
      obtain rfl := lb_inj (Option.some.inj (h2.symm.trans a0'))
      exact .inl ⟨s, j+1, a1, a1'⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rcases Nat.lt_or_ge i j with hij | hij
    · obtain ⟨a, ha, b1, b2⟩ := all i hij
      exact .inr (.inr ⟨a, ha, lb_inj (Option.some.inj (h1.symm.trans b1)), lb_inj (Option.some.inj (h2.symm.trans b2))⟩)
    · obtain rfl : i = j := by omega
      obtain rfl := lb_inj (Option.some.inj (h1.symm.trans a1))
      obtain rfl := lb_inj (Option.some.inj (h2.symm.trans a1'))
      rw [P70.tutteFlip_involutive, P70.tutteFlip_involutive]
      exact .inl ⟨s, 0, a0, a0'⟩
  · obtain ⟨i', -, -, h1, h2⟩ := kid i (by omega) a ha
    exact .inl ⟨s, i'+1, h1, h2⟩
end CriticalFK.P2128
#print axioms CriticalFK.P2128.bridge_adv
