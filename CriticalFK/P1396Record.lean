import CriticalFK.P580Read

/-! P1396: a slot which one run consumes sits at a strict descending record of the run, on one of
the two sides, with error at most one (p. 184 and p. 198). `P u a` is the path of the word. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P1396
open I01 F14 S19 P587 P580

/-- Path of a word in coordinate `a`. -/
def wpath (w : Word) (u : ℕ) (a : Fin 2) : ℤ := ((w.take u).map fun x => part x a).sum

lemma wpath_zero (w : Word) (a : Fin 2) : wpath w 0 a = 0 := by simp [wpath]
lemma wpath_succ (x : Step) (w : Word) (u : ℕ) (a : Fin 2) :
    wpath (x::w) (u+1) a = part x a + wpath w u a := by simp [wpath]

/-- Distance of slot `i` from the active slot, along the two sides. -/
def depth (q i : ℕ) (a : Fin 2) : ℤ := if a = 0 then i else (q:ℤ) - i

/-- One step: a slot which stays keeps its two distances up to the step; a slot which is
consumed is reached with error at most one. -/
lemma step_depth {q i : ℕ} {x : Step} (hx : x.Valid q) (h0 : 0 < i) (hi : i < q)
    (hn : (stepSlot q i x).1 = none) :
    ((stepSlot q i x).2 ≠ 0 → ∀ a, depth (x.next q) (stepSlot q i x).2 a = part x a + depth q i a) ∧
    ((stepSlot q i x).2 = 0 → ∃ a, part x a + depth q i a ≤ 0 ∧ -1 ≤ part x a + depth q i a) := by
  have hmod : ∀ {x m : ℕ}, x ≤ m → (x % m = 0 ∧ (x = 0 ∨ x = m)) ∨ (x % m = x ∧ x < m) :=
    fun {x m} h1 => by
      rcases h1.eq_or_lt with rfl | h1
      · exact Or.inl ⟨Nat.mod_self x, Or.inr rfl⟩
      · exact Or.inr ⟨Nat.mod_eq_of_lt h1, h1⟩
  rcases x with ⟨side,j⟩ | ⟨side,runs⟩ <;> cases side
  · obtain ⟨h1,-,-⟩ := hx
    simp only [stepSlot] at hn ⊢
    split_ifs at hn ⊢ with h2
    refine ⟨fun h3 a => ?_, fun h3 => ⟨0,?_⟩⟩
    · fin_cases a <;> simp [depth, part, S08.forgetStep, Step.side, Step.increment, Step.next] <;> omega
    · simp [depth, part, S08.forgetStep, Step.side, Step.increment]; omega
  · obtain ⟨h1,-,-⟩ := hx
    simp only [stepSlot] at hn ⊢
    split_ifs at hn ⊢ with h2 h3
    · refine ⟨fun h => absurd rfl h, fun _ => ⟨1,?_⟩⟩
      simp [depth, part, S08.forgetStep, Step.side, Step.increment]; omega
    · have h4 := hmod (show i ≤ q-(j+2) by omega)
      refine ⟨fun h5 a => ?_, fun h5 => ⟨1,?_⟩⟩
      · fin_cases a <;> simp [depth, part, S08.forgetStep, Step.side, Step.increment, Step.next] <;> omega
      · simp [depth, part, S08.forgetStep, Step.side, Step.increment]; omega
  · obtain ⟨h1,h2⟩ := hx
    simp only [stepSlot]
    refine ⟨fun h3 a => ?_, fun h3 => ⟨0,?_⟩⟩
    · fin_cases a <;> simp [depth, part, S08.forgetStep, Step.side, Step.increment, Step.next] <;> omega
    · simp [depth, part, S08.forgetStep, Step.side, Step.increment]; omega
  · obtain ⟨h1,h2⟩ := hx
    simp only [stepSlot]
    have h4 := hmod (show i ≤ q+runs.length-2 by omega)
    refine ⟨fun h3 a => ?_, fun h3 => ⟨1,?_⟩⟩
    · fin_cases a <;> simp [depth, part, S08.forgetStep, Step.side, Step.increment, Step.next] <;> omega
    · simp [depth, part, S08.forgetStep, Step.side, Step.increment]; omega

/-- The consumed slot is reached at a time at which the path is strictly below its past. -/
theorem consumed_record (w : Word) : ∀ (q : ℕ), ValidWord q w → ∀ i, 0 < i → i < q →
    slotDestination q i w = none → ∃ (a : Fin 2) (v : ℕ), 0 < v ∧ v ≤ w.length ∧
      (∀ u < v, 0 < wpath w u a + depth q i a) ∧
      wpath w v a + depth q i a ≤ 0 ∧ -1 ≤ wpath w v a + depth q i a := by
  induction w with
  | nil =>
    intro q _ i h0 _ h
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    simp [slotDestination] at h
  | cons x w ih =>
    intro q hq i h0 hi h
    have hpos : ∀ a, 0 < depth q i a := by
      intro a; unfold depth; split_ifs <;> omega
    rw [dest_cons h0] at h
    cases h1 : (stepSlot q i x).1 with
    | some i' => rw [h1] at h; simp at h
    | none =>
      rw [h1] at h
      obtain ⟨f1,f2⟩ := step_depth hq.1 h0 hi h1
      by_cases h2 : (stepSlot q i x).2 = 0
      · obtain ⟨a,h3,h4⟩ := f2 h2
        refine ⟨a,1,one_pos,by simp,fun u hu => ?_,?_,?_⟩
        · obtain rfl : u = 0 := by omega
          rw [wpath_zero, zero_add]; exact hpos a
        · rw [wpath_succ, wpath_zero, add_zero]; exact h3
        · rw [wpath_succ, wpath_zero, add_zero]; exact h4
      · have h3 := (step_facts hq.1 h0 h0 hi hi).2.1 h1 h2
        obtain ⟨a,v,g1,g2,g3,g4,g5⟩ := ih _ hq.2 _ (Nat.pos_of_ne_zero h2) h3
          (Option.map_eq_none_iff.1 h)
        have e := f1 h2 a
        rw [e] at g3 g4 g5
        refine ⟨a,v+1,by omega,by simpa using g2,fun u hu => ?_,?_,?_⟩
        · rcases u with _ | u
          · rw [wpath_zero, zero_add]; exact hpos a
          · have := g3 u (by omega)
            rw [wpath_succ]; omega
        · rw [wpath_succ]; omega
        · rw [wpath_succ]; omega

end CriticalFK.P1396
