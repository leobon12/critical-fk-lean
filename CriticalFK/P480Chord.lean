import CriticalFK.P480Bridge

/-! P480: the boundary list of the survivor of a ring step, read in the chord permutation of P73. -/
noncomputable section
open scoped Classical ENNReal
namespace CriticalFK.P480
open Equiv ST1 S03 P84 S48

variable {q : ℕ} (E : Disk q) (k : ℕ)

theorem chord_apply (x : P73.ChordDart E) : P73.chordFace E k x =
    P73.pointPrepend (P73.capFace E) ((P73.capFace E)^[k] (.inr ()))
      (@swap (P73.ChordDart E) (Classical.decEq _) (.inl (.inr ())) (.inr ()) x) := by
  rw [P73.chordFace_eq]; rfl

theorem chord_root : P73.chordFace E k (.inl (.inr ())) = .inl ((P73.capFace E)^[k] (.inr ())) := by
  let : DecidableEq (P73.ChordDart E) := Classical.decEq _
  rw [chord_apply, swap_apply_left, prep_new]

theorem chord_tip : P73.chordFace E k (.inr ()) =
    if P73.capFace E (.inr ()) = (P73.capFace E)^[k] (.inr ()) then .inr () else .inl (P73.capFace E (.inr ())) := by
  let : DecidableEq (P73.ChordDart E) := Classical.decEq _
  rw [chord_apply, swap_apply_right, prep_old]
  congr

theorem chord_old (x : DiskDart E) : P73.chordFace E k (.inl (.inl x)) =
    if P73.capFace E (.inl x) = (P73.capFace E)^[k] (.inr ()) then .inr () else .inl (P73.capFace E (.inl x)) := by
  let : DecidableEq (P73.ChordDart E) := Classical.decEq _
  rw [chord_apply, swap_apply_of_ne_of_ne (by simp) (by simp), prep_old]
  congr

theorem cap_period : Function.minimalPeriod (P73.capFace E) (.inr ()) = q + 1 := by
  rw [← P73.cycleSize_eq_period, P73.capFace_root_size]

theorem cap_iter_inj {i j : ℕ} (hi : i ≤ q) (hj : j ≤ q)
    (h : (P73.capFace E)^[i] (.inr ()) = (P73.capFace E)^[j] (.inr ())) : i = j :=
  Function.iterate_injOn_Iio_minimalPeriod (by simp only [Set.mem_Iio, cap_period]; omega)
    (by simp only [Set.mem_Iio, cap_period]; omega) h

theorem cap_full : (P73.capFace E)^[q + 1] (.inr ()) = .inr () := by
  have := Function.iterate_minimalPeriod (f := P73.capFace E) (x := .inr ())
  rwa [cap_period] at this

/-- The slots of a disk are the iterates of the cap. -/
theorem cap_iter (j : ℕ) (hj : j < q) :
    ∃ d, boundaryDart E j = some d ∧ (P73.capFace E)^[j + 1] (.inr ()) = .inl d := by
  rcases E with u | T
  · have := u.2; omega
  · induction j with
    | zero => exact ⟨root T.1, rfl, cap_new _⟩
    | succ j ih =>
      obtain ⟨d, h1, h2⟩ := ih (by omega)
      refine ⟨diskNext (.inr T) d, ?_, ?_⟩
      · rw [bd_inr] at h1 ⊢
        rw [Function.iterate_succ_apply']
        exact congrArg (fun z => some (nu T z)) (Option.some.inj h1)
      · rw [Function.iterate_succ_apply', h2, cap_old]
        refine ite_eq_right fun h => ?_
        obtain ⟨c, hd⟩ := disk_abs T
        rw [← h1, bd_inr, bd_inr] at h
        have := Function.iterate_injOn_Iio_minimalPeriod (f := nu T) (x := root T.1)
          (by simp only [Set.mem_Iio, hd.per]; omega) (by simp only [Set.mem_Iio, hd.per]; omega) (Option.some.inj h)
        omega

theorem chord_iter (hle : k ≤ q + 1) (r : ℕ) (h1 : 1 ≤ r) (hr : r < k) :
    (P73.chordFace E k)^[r] (.inr ()) = .inl ((P73.capFace E)^[r] (.inr ())) := by
  have hne : ∀ r, 1 ≤ r → r < k → (P73.capFace E)^[r] (.inr ()) ≠ (P73.capFace E)^[k] (.inr ()) := by
    intro r h1 hr h
    by_cases hk : k = q + 1
    · subst hk
      rw [cap_full] at h
      have := cap_iter_inj E (i := r) (j := 0) (by omega) (by omega) h
      omega
    · have := cap_iter_inj E (by omega) (by omega) h
      omega
  induction r, h1 using Nat.le_induction with
  | base =>
    change P73.chordFace E k (.inr ()) = _
    rw [chord_tip]
    exact ite_eq_right (hne 1 le_rfl hr)
  | succ r h1 ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨d, -, hd⟩ := cap_iter E (r - 1) (by omega)
    rw [show r - 1 + 1 = r by omega] at hd
    have h2 := hne (r + 1) (by omega) hr
    rw [Function.iterate_succ_apply'] at h2 ⊢
    rw [hd] at h2 ⊢
    rw [chord_old]
    exact ite_eq_right h2

/-- Slot `r` of the list of the outer bases. -/
theorem chord_slot (hle : k ≤ q + 1) (r : ℕ) (h1 : 1 ≤ r) (hr : r < k) :
    ∃ d, boundaryDart E (r - 1) = some d ∧ (P73.chordFace E k)^[r] (.inr ()) = .inl (.inl d) := by
  obtain ⟨d, h, h'⟩ := cap_iter E (r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega] at h'
  exact ⟨d, h, by rw [chord_iter E k hle r h1 hr, h']⟩

theorem chord_root' (hk : 0 < k) (hle : k ≤ q + 1) :
    P73.chordFace E k (.inl (.inr ())) =
      ((if k - 1 < q then (boundaryDart E (k - 1)).map (Sum.inl ∘ Sum.inl) else none).getD (.inl (.inr ())) :
        P73.ChordDart E) := by
  rw [chord_root]
  split_ifs with h
  · obtain ⟨d, h1, h2⟩ := cap_iter E (k - 1) h
    rw [show k - 1 + 1 = k by omega] at h2
    rw [h1, h2]; rfl
  · rw [show k = q + 1 by omega, cap_full]; rfl

/-- Old darts which are not outer bases. -/
theorem chord_old' (hk : 0 < k) (hle : k ≤ q + 1) (x : DiskDart E)
    (hx : ∀ r, 1 ≤ r → r < k → boundaryDart E (r - 1) ≠ some x) :
    P73.chordFace E k (.inl (.inl x)) = .inl (if boundaryDart E (q - 1) = some x then .inr () else .inl (diskNext E x)) := by
  rw [chord_old, ← cap_old]
  refine ite_eq_right fun h => ?_
  rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply'] at h
  have h' := (P73.capFace E).injective h
  by_cases h2 : k = 1
  · rw [h2] at h'; exact Sum.inl_ne_inr h'
  · obtain ⟨d, h3, h4⟩ := cap_iter E (k - 1 - 1) (by omega)
    rw [show k - 1 - 1 + 1 = k - 1 by omega, ← h'] at h4
    exact hx (k - 1) (by omega) (by omega) (h3.trans (congrArg some (Sum.inl.inj h4).symm))

end CriticalFK.P480
