import CriticalFK.P874Central
import CriticalFK.P873Node
import CriticalFK.P661Node

/-! P1483: two different addresses name different callers, as soon as the first two children of each cell above the first
address have a boundary. For addresses beside each other the disks have no common dart; for nested addresses one of the two
children lies beside the inner one. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1483
open I01 S48

section one
variable {k : ℕ} {x : FiniteSample k}

theorem not_apart {d : FanCaller (ST1.representative x.1.1)} (hd : 0 < d.disk.filling.1) :
    ¬ Disjoint (P913.rg d.disk) (P913.rg d.disk) :=
  fun h => P874.key_ne_of_disjoint hd h rfl

/-- A caller is no strict descendant of itself. -/
theorem no_loop {c : FanCaller (ST1.representative x.1.1)} {i : ℕ} {l : List ℕ}
    (hk : ∀ i < 2, ∃ k, descendCaller x c [i] = some k ∧ 0 < k.disk.filling.1) (h : descendCaller x c (i :: l) = some c) : False := by
  obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨m, hm, hne⟩ : ∃ m < 2, m ≠ i := by
    rcases eq_or_ne i 0 with rfl | h0
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨0, by omega, h0.symm⟩
  obtain ⟨k, h3, h4⟩ := hk m hm
  obtain ⟨k', h5, h6⟩ := Option.bind_eq_some_iff.1 h3
  cases Option.some.inj h6
  exact not_apart h4 ((P913.children_apart hne h5 h1).mono_right
    (((P913.children_split c).2 _ (List.mem_of_getElem? h5)).trans (P913.descend_subset l h2)))

theorem descend_inj (b : List ℕ) : ∀ (b' : List ℕ) {c d : FanCaller (ST1.representative x.1.1)}, 0 < d.disk.filling.1 →
    (∀ A, A <+: b → ∀ i < 2, ∃ k, descendCaller x c (A ++ [i]) = some k ∧ 0 < k.disk.filling.1) →
    descendCaller x c b = some d → descendCaller x c b' = some d → b = b' := by
  induction b with
  | nil =>
    intro b' c d hd hk h h'
    cases Option.some.inj h
    cases b' with
    | nil => rfl
    | cons i l => exact (no_loop (hk [] List.prefix_rfl) h').elim
  | cons i b ih =>
    intro b' c d hd hk h h'
    cases b' with
    | nil =>
      cases Option.some.inj h'
      exact (no_loop (hk [] List.nil_prefix) h).elim
    | cons i' b' =>
      obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨e', h3, h4⟩ := Option.bind_eq_some_iff.1 h'
      by_cases hi : i = i'
      · subst hi
        cases h1.symm.trans h3
        rw [ih b' hd (fun A hA m hm => ?_) h2 h4]
        have h5 := hk (i :: A) ((List.prefix_cons_inj i).2 hA) m hm
        simpa only [List.cons_append, descendCaller, h1, Option.bind_some] using h5
      · exact (not_apart hd (Disjoint.mono (P913.descend_subset b h2) (P913.descend_subset b' h4) (P913.children_apart hi h1 h3))).elim

end one

/-- The two roots. -/
theorem finite_root {x : PalmSample} {s : Bool} {a : List ℕ} {d} (h : finiteCaller x (sideAddress s a) = some d) :
    ∃ pair, embeddedCut (markedLoop x) = some pair ∧
      descendCaller x.2.1 (freshCaller x.2.1 (if s then pair.2 else pair.1) true) a = some d := by
  unfold finiteCaller at h
  obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨pair, hp, ?_⟩
  cases s <;> cases a <;> exact h

/-- **Different addresses name different callers.** -/
theorem finite_inj {x : PalmSample} {s s' : Bool} {b b' : List ℕ} {d} (hd : 0 < d.disk.filling.1)
    (hk : ∀ A, A <+: b → ∀ i < 2, ∃ k, finiteCaller x (sideAddress s (A ++ [i])) = some k ∧ 0 < k.disk.filling.1)
    (h : finiteCaller x (sideAddress s b) = some d) (h' : finiteCaller x (sideAddress s' b') = some d) : s = s' ∧ b = b' := by
  obtain ⟨pair, hp, h1⟩ := finite_root h
  obtain ⟨pair', hp', h2⟩ := finite_root h'
  cases hp.symm.trans hp'
  have h3 := (P874.central_split x hp).1
  by_cases hs : s = s'
  · subst hs
    refine ⟨rfl, descend_inj b b' hd (fun A hA i hi => ?_) h1 h2⟩
    obtain ⟨k, h4, h5⟩ := hk A hA i hi
    obtain ⟨pair', hp', h6⟩ := finite_root h4
    cases hp.symm.trans hp'
    exact ⟨k, h6, h5⟩
  · have h4 := P913.descend_subset b h1
    have h5 := P913.descend_subset b' h2
    refine (not_apart hd ?_).elim
    cases s <;> cases s' <;> first | exact absurd rfl hs | skip
    · exact Disjoint.mono h4 h5 h3
    · exact Disjoint.mono h4 h5 h3.symm

end CriticalFK.P1483
#print axioms CriticalFK.P1483.finite_inj
