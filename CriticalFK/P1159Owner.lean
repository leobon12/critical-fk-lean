import CriticalFK.P1159Nest
import CriticalFK.P865Full
import CriticalFK.P865Nest

/-! P1159: at one sample a disk of the tree which has a triangle lies in exactly one piece: a sweep or a terminal. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153 S48

section finite
variable {k : ℕ} {x : FiniteSample k}

theorem desc_apart (B : List ℕ) : ∀ (L : List ℕ) {c d f : FanCaller (ST1.representative x.1.1)}, ¬ B <+: L → ¬ L <+: B →
    descendCaller x c B = some f → descendCaller x c L = some d → Disjoint (P913.rg f.disk) (P913.rg d.disk) := by
  induction B with
  | nil => intro L c d f h _ _ _; exact absurd List.nil_prefix h
  | cons i B ih =>
    intro L c d f h h' hf hL
    cases L with
    | nil => exact absurd List.nil_prefix h'
    | cons i' L =>
      obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
      obtain ⟨e', h4, h5⟩ := Option.bind_eq_some_iff.1 hL
      by_cases hi : i = i'
      · subst hi
        cases h1.symm.trans h4
        exact ih L (fun q => h ((List.prefix_cons_inj i).2 q)) (fun q => h' ((List.prefix_cons_inj i).2 q)) h2 h5
      · exact Disjoint.mono (P913.descend_subset B h2) (P913.descend_subset L h5) (P913.children_apart hi h1 h4)

end finite

/-- Disks which are not nested by their addresses have no common dart. -/
theorem apart_of {x : PalmSample} {b l : S12.Address} {f d} (hf : finiteCaller x b = some f) (hd : finiteCaller x l = some d)
    (h : ¬ Under b l) (h' : ¬ Under l b) : Disjoint (range f.disk.dart) (range d.disk.dart) := by
  rw [← P661.sideAddress_sideOf b] at hf
  rw [← P661.sideAddress_sideOf l] at hd
  obtain ⟨pair, hp, h1⟩ := P1483.finite_root hf
  obtain ⟨pair', hp', h2⟩ := P1483.finite_root hd
  cases hp.symm.trans hp'
  have h3 := (P874.central_split x hp).1
  by_cases he : (P661.sideOf b).1 = (P661.sideOf l).1
  · rw [he] at h1
    exact desc_apart _ _ (fun q => h ⟨he, q⟩) (fun q => h' ⟨he.symm, q⟩) h1 h2
  · have h4 := P913.descend_subset _ h1
    have h5 := P913.descend_subset _ h2
    revert he h4 h5
    generalize (P661.sideOf b).1 = s
    generalize (P661.sideOf l).1 = s'
    intro he h4 h5
    cases s <;> cases s' <;> first | exact absurd rfl he | skip
    · exact Disjoint.mono h4 h5 h3
    · exact Disjoint.mono h4 h5 h3.symm

theorem Under.refl (a : S12.Address) : Under a a := ⟨rfl, List.prefix_rfl⟩

theorem Under.trans {a b c : S12.Address} (h : Under a b) (h' : Under b c) : Under a c :=
  ⟨h.1.trans h'.1, h.2.trans h'.2⟩

theorem Under.eq {a b : S12.Address} (h : Under a b) (h' : Under b a) : a = b := by
  rw [← P661.sideAddress_sideOf a, ← P661.sideAddress_sideOf b, h.1, h.2.eq_of_length (le_antisymm h.2.length_le h'.2.length_le)]

theorem sideOf_child (a : S12.Address) (i : ℕ) :
    P661.sideOf (P873.child a i) = ((P661.sideOf a).1, (P661.sideOf a).2 ++ [i]) := by
  rcases a with _ | ⟨_ | n, a⟩ <;> simp [P873.child, P661.sideOf]

theorem under_child (a : S12.Address) (i : ℕ) : Under a (P873.child a i) ∧ ¬ Under (P873.child a i) a := by
  refine ⟨⟨by rw [sideOf_child], by rw [sideOf_child]; exact List.prefix_append _ _⟩, fun h => ?_⟩
  have h1 := h.2.length_le
  rw [sideOf_child] at h1
  simp at h1

/-- Strictly above means above or equal to a child. -/
theorem strict_child {a l : S12.Address} (h : Under a l) (h' : ¬ Under l a) : ∃ i, Under (P873.child a i) l := by
  obtain ⟨h1, m, hm⟩ := h
  cases m with
  | nil => exact absurd ⟨h1.symm, by rw [← hm, List.append_nil]⟩ h'
  | cons i m => exact ⟨i, by rw [Under, sideOf_child]; exact ⟨h1, m, by rw [← hm]; simp⟩⟩

/-- Two different children are not above the same address. -/
theorem child_unique {a l : S12.Address} {i i' : ℕ} (h : Under (P873.child a i) l) (h' : Under (P873.child a i') l) : i = i' := by
  rw [Under, sideOf_child] at h h'
  have h1 := List.prefix_of_prefix_length_le h.2 h'.2 (by simp)
  simpa using h1

theorem flag_of {x : PalmSample} {D : EmbeddedDisk (ST1.representative x.2.1.1.1)} (hD : P874.Good D)
    (h : 0 < S03.diskVolume D.filling.2) : ∃ t, Sum.inl t ∈ range D.dart := by
  have h1 := P84.crossed_card D.filling.2
  have h2 : 0 < Nat.card {d : S03.DiskDart D.filling.2 // S03.diskCrossed D.filling.2 d} := by omega
  obtain ⟨⟨a, ha⟩⟩ := (Nat.card_pos_iff.1 h2).1
  obtain ⟨t, ht⟩ := (hD.1 a).1 ha
  exact ⟨t, a, ht⟩

end CriticalFK.P1159
#print axioms CriticalFK.P1159.apart_of
#print axioms CriticalFK.P1159.child_unique
#print axioms CriticalFK.P1159.flag_of
