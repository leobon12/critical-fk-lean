import CriticalFK.P1159Defs
import CriticalFK.P1374Cells

/-! P1159: one disk of the tree inside of another. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153 S48

section finite
variable {k : ℕ} {x : FiniteSample k}

/-- If the disk at L lies in the disk at B, and L has two children with a boundary, then B is above L. -/
theorem desc_nest (B : List ℕ) : ∀ (L : List ℕ) {c d f : FanCaller (ST1.representative x.1.1)}, 0 < d.disk.filling.1 →
    (∀ i < 2, ∃ k, descendCaller x c (L ++ [i]) = some k ∧ 0 < k.disk.filling.1) → descendCaller x c B = some f →
    descendCaller x c L = some d → P913.rg d.disk ⊆ P913.rg f.disk → B <+: L := by
  induction B with
  | nil => intro L c d f _ _ _ _ _; exact List.nil_prefix
  | cons i B ih =>
    intro L c d f hd hk hf hL hs
    obtain ⟨e, h1, h2⟩ := Option.bind_eq_some_iff.1 hf
    have h3 := hs.trans (P913.descend_subset B h2)
    cases L with
    | nil =>
      cases Option.some.inj hL
      obtain ⟨m, hm, hne⟩ : ∃ m < 2, m ≠ i := by
        rcases eq_or_ne i 0 with rfl | h0
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, h0.symm⟩
      obtain ⟨k, h4, h5⟩ := hk m hm
      obtain ⟨k', h6, h7⟩ := Option.bind_eq_some_iff.1 h4
      cases Option.some.inj h7
      exact (P1483.not_apart h5 ((P913.children_apart hne h6 h1).mono_right
        (((P913.children_split c).2 _ (List.mem_of_getElem? h6)).trans h3))).elim
    | cons i' L =>
      obtain ⟨e', h4, h5⟩ := Option.bind_eq_some_iff.1 hL
      by_cases hi : i = i'
      · subst hi
        cases h1.symm.trans h4
        refine (List.prefix_cons_inj i).2 (ih L hd (fun m hm => ?_) h2 h5 hs)
        simpa only [List.cons_append, descendCaller, h1, Option.bind_some] using hk m hm
      · exact (P1483.not_apart hd (Disjoint.mono h3 (P913.descend_subset L h5) (P913.children_apart hi h1 h4))).elim

end finite

/-- The disk at b contains the disk at l, by the addresses. -/
def Under (b l : S12.Address) : Prop :=
  (P661.sideOf b).1 = (P661.sideOf l).1 ∧ (P661.sideOf b).2 <+: (P661.sideOf l).2

theorem child_sideOf (a : S12.Address) (i : ℕ) :
    P873.child a i = sideAddress (P661.sideOf a).1 ((P661.sideOf a).2 ++ [i]) := by
  rcases a with _ | ⟨_ | n, a⟩ <;> simp [P873.child, P661.sideOf, sideAddress]

theorem under_of_sub {x : PalmSample} {b l : S12.Address} {f d} (hd : finiteCaller x l = some d) (h0 : 0 < d.disk.filling.1)
    (hk : ∀ i < 2, ∃ k, finiteCaller x (P873.child l i) = some k ∧ 0 < k.disk.filling.1) (hf : finiteCaller x b = some f)
    (hs : range d.disk.dart ⊆ range f.disk.dart) : Under b l := by
  rw [← P661.sideAddress_sideOf b] at hf
  rw [← P661.sideAddress_sideOf l] at hd
  obtain ⟨pair, hp, h1⟩ := P1483.finite_root hf
  obtain ⟨pair', hp', h2⟩ := P1483.finite_root hd
  cases hp.symm.trans hp'
  have h3 := (P874.central_split x hp).1
  by_cases he : (P661.sideOf b).1 = (P661.sideOf l).1
  · refine ⟨he, ?_⟩
    rw [he] at h1
    refine desc_nest _ _ h0 (fun i hi => ?_) h1 h2 hs
    obtain ⟨k, h4, h5⟩ := hk i hi
    rw [child_sideOf] at h4
    obtain ⟨pair', hp', h6⟩ := P1483.finite_root h4
    cases hp.symm.trans hp'
    exact ⟨k, h6, h5⟩
  · have h4 := P913.descend_subset _ h1
    have h5 := P913.descend_subset _ h2
    have h6 := hs.trans h4
    refine (P1483.not_apart h0 ?_).elim
    revert he h4 h5 h6
    generalize (P661.sideOf b).1 = s
    generalize (P661.sideOf l).1 = s'
    intro he h4 h5 h6
    cases s <;> cases s' <;> first | exact absurd rfl he | skip
    · exact Disjoint.mono h6 h5 h3
    · exact Disjoint.mono h6 h5 h3.symm

theorem sub_of_under {x : PalmSample} {b l : S12.Address} {f d} (hd : finiteCaller x l = some d)
    (hf : finiteCaller x b = some f) (h : Under b l) : range d.disk.dart ⊆ range f.disk.dart := by
  obtain ⟨h1, m, hm⟩ := h
  rw [← P661.sideAddress_sideOf l, ← hm, ← h1, P1374.side_caller] at hd
  rw [← P661.sideAddress_sideOf b, P1374.side_caller] at hf
  obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨q', hq', hf⟩ := Option.bind_eq_some_iff.1 hf
  cases hq.symm.trans hq'
  rw [P1374.descend_append, hf] at hd
  exact P913.descend_subset m hd

/-- Two steps which cut off disks with a common dart are equal. -/
theorem step_eq {x : PalmSample} {a : S12.Address} {s s' : ℕ} {e e'} (h : (requestTrace x a)[s]? = some e)
    (h' : (requestTrace x a)[s']? = some e') {d : EmbeddedDisk (ST1.representative x.2.1.1.1)} (hd : 0 < d.filling.1)
    (h1 : range d.dart ⊆ range e.child.dart) (h2 : range d.dart ⊆ range e'.child.dart) : s = s' := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at h
  | some c =>
    have htr : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
    rw [htr] at h h'
    have hp : (callerTrace x.2.1 c).Pairwise fun a b => Disjoint (P913.rg a.child) (P913.rg b.child) := by
      unfold callerTrace
      split
      · exact List.Pairwise.nil
      · exact (P913.trace_split _ _).1
    obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.mp h'
    have hnd : ¬ Disjoint (range d.dart) (range d.dart) := fun h => P874.key_ne_of_disjoint hd h rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := List.pairwise_iff_getElem.mp hp s s' hi hj hlt
      rw [hi', hj'] at this
      exact hnd (Disjoint.mono h1 h2 this)
    · have := List.pairwise_iff_getElem.mp hp s' s hj hi hlt
      rw [hi', hj'] at this
      exact hnd (Disjoint.mono h2 h1 this)

end CriticalFK.P1159
#print axioms CriticalFK.P1159.step_eq
