import CriticalFK.P950Lists

/-! P950: initialization of the eligible side prefixes. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P950
open I01 S03 S08 S48 P490 P656 P657 P799

/-- Assembly from the purely list-theoretic inherited-window assertion.
Fresh callers use the already certified initial frame. -/
theorem initialPrefixes_of_list
    (hwindow : ∀ (xs : List ℕ), xs.Nodup → ∀ (lo hi t : ℕ),
      t ∈ (xs.take hi).drop lo → t ≠ xs[0]?.getD 0 →
      SidePrefix ((xs.take hi).drop lo) (frameAt xs 0 (xs.idxOf t))
        (initialCounts (some (lo, hi)) (frameAt xs 0 (xs.idxOf t)).lengths)) :
    CriticalFK.P799.Gap1 := by
  intro D _ u w _ J _ t ht
  have hc : CallerValid (x := seeded J u) (startCaller J u w) :=
    fan_valid D J u w [] rfl
  cases w with
  | none =>
    have hz := caller_initial hc ht
    obtain ⟨_, _, i, hi⟩ := hz
    let b := frameAt (startCaller J u none).disk.boundary
      (startCaller J u none).sourceIndex
      ((startCaller J u none).disk.boundary.idxOf t)
    change SidePrefix J.interior.boundary b b.lengths
    intro s
    have hlen : b.lengths.get s = (b.sideList s).length := by cases s <;> rfl
    rw [hlen]
    refine ⟨le_rfl, fun j hj => iff_of_true ?_ hj⟩
    have hm : (b.sideList s)[j] ∈ b.slots.reverse := by
      apply List.mem_reverse.mpr
      have hh := List.getElem_mem hj
      cases s <;> simp_all [SlotFrame.sideList, SlotFrame.slots]
    change b.slots.reverse = J.interior.boundary.rotate i at hi
    rw [hi, List.mem_rotate] at hm
    exact hm
  | some w =>
    have hs := target_spec ht
    exact hwindow J.interior.boundary (boundary_nodup _ hc.1)
      w.1 w.2 t hs.1 hs.2

theorem Gap1_of : CriticalFK.P799.Gap1 :=
  initialPrefixes_of_list window_prefix

end CriticalFK.P950

#print axioms CriticalFK.P950.Gap1_of
