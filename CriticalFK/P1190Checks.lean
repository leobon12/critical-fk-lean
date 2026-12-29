import CriticalFK.P1190Core
import CriticalFK.P1118Keys
import CriticalFK.P564LabelChecks

/-! P1190: checks of the zero-perimeter and inherited-label interfaces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1190
open I01 P564

theorem no_point_cap (D : S03.Disk 0) : joinedDisk D = none := by
  cases h : joinedDisk D with
  | none => rfl
  | some J => exact (Nat.not_lt_zero _ (P1118.joined_pos h)).elim

theorem point_entry_empty (D : S03.Disk 0) (P : ℝ) (u : Seeds) (m : EntryMode) :
    entryTree P ⟨0, D⟩ u m = S12.emptyPrimary := by
  simp [entryTree, no_point_cap]

variable {k : ℕ} {x : FiniteSample k}
  {d : FanCaller (ST1.representative x.1.1)}

theorem callerMode_fits : ModeFits x d (callerMode x d) := by
  cases h : d.fresh <;> simp [ModeFits, callerMode, h]

theorem inherited_signs_irrelevant (h : d.fresh = false) (s : Option (Bool × Bool)) :
    ModeFits x d (signedMode s (callerMode x d)) := by
  simp [ModeFits, signedMode, callerMode, h]

theorem targetAt_mem_rim {j t : ℕ} (h : d.targetAt x j = some t) : t ∈ d.originalRim := by
  unfold FanCaller.targetAt at h
  obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_getElem? hi

/-- No probability claim is needed after Visits has been established: every
occurrence of the old rim is read by some index of this very same tape. -/
theorem visits_rim (h : Visits x.2) {t : ℕ} (ht : t ∈ d.originalRim) :
    ∃ j, d.targetAt x j = some t := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
  obtain ⟨j, hj⟩ := h 2 d.poolKey d.originalRim.length
    ⟨i, (List.getElem?_eq_some_iff.mp hi).1⟩
  refine ⟨j, ?_⟩
  unfold FanCaller.targetAt targetSeed
  rw [hj]
  exact hi

/-- The first clause of InheritedClear is exactly the finite information the
canonical entry reconstructs from its transmitted labels. -/
theorem eligible_from_targets (hv : Visits x.2) (hc : InheritedClear d) (t : ℕ) :
    t ∈ d.eligible ↔ t ∈ d.disk.boundary ∧ ∃ j, d.targetAt x j = some t := by
  constructor
  · intro ht
    obtain ⟨hr, hb⟩ := (hc.1 t).1 ht
    exact ⟨hb, visits_rim hv hr⟩
  · rintro ⟨hb, j, hj⟩
    exact (hc.1 t).2 ⟨targetAt_mem_rim hj, hb⟩

/-- The dummy outside slot is p, including the singleton-rim case p = 1. -/
theorem outside_slot {p : ℕ} (hp : 0 < p) :
    cyclicSlot (p + 1) (labelSeed p (.inr 1)) = some ⟨p, Nat.lt_succ_self p⟩ := by
  have h : (p : ℝ) ≠ 0 := by positivity
  simpa only [div_self h] using (label_outside hp)

#print axioms no_point_cap
#print axioms point_entry_empty
#print axioms callerMode_fits
#print axioms inherited_signs_irrelevant
#print axioms visits_rim
#print axioms eligible_from_targets
#print axioms outside_slot
end CriticalFK.P1190
