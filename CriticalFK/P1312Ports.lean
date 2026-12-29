import CriticalFK.P1312Trace
import CriticalFK.I01DefsSlotChart

/-! P1312: entries of interfaces. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1312
open I01 S03 ST1 P872

variable {x : PalmSample}

theorem caller_of_state {n : S12.Address} {l : ℕ} (h : (mosaicState x n l).isSome) :
    ∃ c, mosaicCaller x n = some c := by
  cases hc : mosaicCaller x n with
  | none => simp [mosaicState, hc] at h
  | some c => exact ⟨c, rfl⟩

theorem interface_mem {n : ℕ+} {M : Decorated n} {r : RingPanel M} {lo hi : ℕ} {o : Bool} {a}
    (h : a ∈ r.interface lo hi o) :
    ∃ i, lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.label i = some a.1 := by
  have h1 := List.fst_mem_of_mem_zipIdx h
  obtain ⟨i, hi, hv⟩ := List.mem_filterMap.mp h1
  have h2 := of_decide_eq_true (List.mem_filter.mp hi).2
  exact ⟨i, h2.1, h2.2.1, hv⟩

theorem side_mem {b : S08.SlotFrame} {s : F14.Side} {a} (h : a ∈ sideLabels b s) :
    a.1 = b.active ∨ a.1 ∈ b.sideList s := by
  have h1 := List.fst_mem_of_mem_zipIdx h
  rcases List.mem_cons.mp h1 with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_reverse.mp h)

theorem fresh_mem {n : ℕ+} {M : Decorated n} {z : PeelState M} {old : List ℕ} {l a}
    (hl : l ∈ z.freshSides old) (ha : a ∈ l) : a.1 ∉ old ∧
      (a.1 = z.frame.active ∨ a.1 = z.frame.target ∨ ∃ s, a.1 ∈ z.frame.sideList s) := by
  obtain ⟨s, -, rfl⟩ := List.mem_map.mp hl
  obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
  refine ⟨of_decide_eq_true h2, ?_⟩
  rcases side_mem h1 with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨s, h⟩)

end CriticalFK.P1312
