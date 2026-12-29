import CriticalFK.P1986Marks
import CriticalFK.P1629Free

/-! P1986. Geometry: if the disk which is cut off from n at the jump of a request is the disk of the caller a, then n has the disk of the
parent of a, and a leaves its parent at that step. The name n needs not be a caller. -/
noncomputable section
open Set
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1649 (Alive IsA Bd)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut BornAt jumpAt rimLen)
open P865 (Under)
open P873 (child nameDarts)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a n n' : S12.Address}

theorem darts_congr (h : mosaicCaller x n = mosaicCaller x n') : nameDarts x n = nameDarts x n' := by unfold nameDarts; rw [h]
theorem trace_congr (h : mosaicCaller x n = mosaicCaller x n') : mosaicTrace x n = mosaicTrace x n' := by unfold mosaicTrace; rw [h]
theorem rim_congr (h : mosaicCaller x n = mosaicCaller x n') : rimLen x n = rimLen x n' := by unfold rimLen; rw [h]

theorem child_two {s : ℕ} {d} (h : mosaicCaller x (child n s) = some d) : ∃ C l e, mosaicCaller x n = some C ∧ childStep x (child n s) = some l ∧
    (mosaicTrace x n)[l]? = some e ∧ d = detachedCaller x.2.1 C e ∧ nameDarts x (child n s) = range e.child.dart := by
  obtain ⟨C, l, e, h1, h2, h3, h4⟩ := P1596.child_exists h
  exact ⟨C, l, e, h1, h2, h3, h4, by rw [P865.nameDarts_eq h, h4, P505.detachedCaller_disk]⟩

/-- A child has not all darts. -/
theorem strict {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) : ¬ nameDarts x n ⊆ range e.child.dart := by
  intro hsub
  obtain ⟨d, hd⟩ := P1118.caller_of_trace he
  obtain ⟨z, hz, hv, -, hs, hz'⟩ := P872.step_data hd he
  have H : Alive x n := ⟨⟨d, hd⟩, by have := (List.getElem?_eq_some_iff.1 he).1; omega⟩
  obtain ⟨w, hw, hb⟩ := P1649.IsA.bd H (l := l + 1) (v := e.after.frame.active) ⟨_, hz', rfl⟩
  obtain rfl := Option.some.inj (hz'.symm.trans hw)
  obtain ⟨g, hg, -⟩ := P874.boundary_side hb
  exact Set.disjoint_left.1 hs.disj (hsub (P872.st_sub hd (l + 1) ⟨_, hz', hg⟩)) hg

theorem roots_apart {d} (h : mosaicCaller x n = some d) : Disjoint (nameDarts x []) (nameDarts x [0]) := by
  obtain ⟨pair, hp⟩ := P865.cut_of h
  rw [(P865.root_darts hp).1, (P865.root_darts hp).2]; exact (P874.central_split x hp).1

/-- A disk which meets the disk of a is the disk of a name above a, or lies in a child of a. -/
theorem meet {ρ : S12.Address} (hρ : ρ = [] ∨ ρ = [0]) (hn : Under ρ n) : (nameDarts x n ∩ nameDarts x a).Nonempty → ∀ {D A}, mosaicCaller x n = some D →
    mosaicCaller x a = some A → (∃ u, Under u a ∧ mosaicCaller x u = mosaicCaller x n) ∨
      ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)), (mosaicTrace x a)[l]? = some e ∧ nameDarts x n ⊆ range e.child.dart := by
  induction hn with
  | refl =>
    rintro ⟨g, hg1, hg2⟩ D A hD hA
    refine .inl ⟨ρ, ?_, rfl⟩
    have hR := roots_apart hD
    rcases P865.under_root a with h | h
    · rcases hρ with rfl | rfl
      · exact h
      · exact absurd hg1 (Set.disjoint_left.1 hR ((P865.under_some h hA).choose_spec.2 hg2))
    · rcases hρ with rfl | rfl
      · exact absurd ((P865.under_some h hA).choose_spec.2 hg2) (Set.disjoint_left.1 hR hg1)
      · exact h
  | @tail u v hu hv ih =>
    obtain ⟨s, rfl⟩ := hv
    rintro ⟨g, hg1, hg2⟩ D A hD hA
    obtain ⟨C, l, e, h1, h2, h3, h4, h5⟩ := child_two hD
    have hsub : nameDarts x (child u s) ⊆ nameDarts x u := (P865.under_some (.single ⟨s, rfl⟩) hD).choose_spec.2
    rcases ih ⟨g, hsub hg1, hg2⟩ h1 hA with ⟨w, hw, hw'⟩ | ⟨l', e', g1, g2⟩
    · rcases Relation.ReflTransGen.cases_head hw with rfl | ⟨v, ⟨s', rfl⟩, hv⟩
      · exact .inr ⟨l, e, by rw [trace_congr hw']; exact h3, h5.le⟩
      · obtain ⟨V, hV, hV'⟩ := P865.under_some hv hA
        obtain ⟨C', l', e', k1, k2, k3, k4, k5⟩ := child_two hV
        obtain rfl := Option.some.inj (h1.symm.trans (hw'.symm.trans k1))
        rw [trace_congr hw'] at k3
        have hl : l = l' := by
          by_contra hl
          refine Set.disjoint_left.1 (P872.at_disj h1 hl) (P872.child_at h1 h3 (h5 ▸ hg1)) (P872.child_at h1 k3 (k5 ▸ hV' hg2))
        subst hl
        obtain rfl := Option.some.inj (h3.symm.trans k3)
        exact .inl ⟨_, hv, by rw [hV, hD, h4, k4]⟩
    · exact .inr ⟨l', e', g1, hsub.trans g2⟩

theorem caller_darts (h : Draft c P m x) (ha : a ∈ callers c) : (nameDarts x a).Nonempty := by
  obtain ⟨t, ht⟩ := (whole' h).2.2.1.1 a ha
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  obtain ⟨d, -, hne, hsub⟩ := (adm' h).darts hj
  exact hne.mono hsub

/-- **The parent of a disk which is cut off.** -/
theorem born_same (h : Draft c P m x) {i z e} (hB : BornAt x P c.key.requests m n n' i z e) (ha : a ∈ callers c)
    (he : mosaicCaller x n' = mosaicCaller x a) : a ≠ [] ∧ a ≠ [0] ∧ mosaicCaller x n = mosaicCaller x a.dropLast ∧
      childStep x a = some (stp c P m x n (.beforeJump i)) := by
  obtain ⟨⟨-, h1⟩, C, h2, h3⟩ := hB
  set l := stp c P m x n (.beforeJump i) with hl
  have h1 : (mosaicTrace x n)[l]? = some e := h1
  have hA := he.symm.trans h3
  obtain ⟨g, hg⟩ := caller_darts h ha
  have hD : nameDarts x a = range e.child.dart := by rw [P865.nameDarts_eq hA, P505.detachedCaller_disk]
  have hsub : nameDarts x a ⊆ nameDarts x n := by
    rw [hD]; exact (P872.child_at h2 h1).trans ((P872.at_sub l).trans (P872.st_sub h2 l))
  obtain ⟨u, hu, hu'⟩ : ∃ u, Under u a ∧ mosaicCaller x u = mosaicCaller x n := by
    have key : ∀ ρ, (ρ = [] ∨ ρ = [0]) → Under ρ n → _ := fun ρ hρ h => meet (a := a) hρ h ⟨g, hsub hg, hg⟩ h2 hA
    rcases (P865.under_root n).elim (key _ (.inl rfl)) (key _ (.inr rfl)) with h4 | ⟨l', e', g1, g2⟩
    · exact h4
    · exact absurd (hsub.trans g2) (strict g1)
  rcases Relation.ReflTransGen.cases_head hu with rfl | ⟨v, ⟨s', rfl⟩, hv⟩
  · exact absurd (by rw [← darts_congr hu', hD]) (strict h1)
  obtain ⟨V, hV, hV'⟩ := P865.under_some hv hA
  obtain ⟨C', l', e', k1, k2, k3, k4, k5⟩ := child_two hV
  obtain rfl := Option.some.inj (h2.symm.trans (hu'.symm.trans k1))
  rw [trace_congr hu'] at k3
  have hll : l = l' := by
    by_contra hll
    exact Set.disjoint_left.1 (P872.at_disj h2 hll) (P872.child_at h2 h1 (hD ▸ hg)) (P872.child_at h2 k3 (k5 ▸ hV' hg))
  subst hll
  obtain rfl := Option.some.inj (h1.symm.trans k3)
  rcases Relation.ReflTransGen.cases_head hv with h5 | ⟨w, ⟨s'', rfl⟩, hw⟩
  · rw [← h5]
    refine ⟨?_, ?_, ?_, k2⟩
    · unfold child; split_ifs <;> simp
    · unfold child; split_ifs with h6
      · simp
      · intro h7; have := congrArg List.length h7
        simp only [List.length_append, List.length_singleton] at this
        exact h6 (List.length_eq_zero_iff.1 (by omega))
    · rw [← hu']; congr 1
      unfold child; split_ifs with h6
      · simp [h6]
      · simp
  · obtain ⟨W, hW, hW'⟩ := P865.under_some hw hA
    obtain ⟨-, l2, e2, -, -, q3, -, q5⟩ := child_two hW
    exact absurd (by rw [k5, ← hD, ← q5]; exact hW') (strict q3)

end CriticalFK.P1986
