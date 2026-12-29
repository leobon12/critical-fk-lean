import CriticalFK.S49Statements1

/-! The selector part of P606. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical

namespace CriticalFK.P606

/-- Existence of the whole-plane exhaustion already supplies a unit-disk
law, so the additional NestedDisk input is unnecessary for selection. -/
theorem nestP_spec_of (h : S43.WholePlane) :
    S43.IsNestedCLE4In (S43.disk 1) S49.nestP := by
  obtain ⟨ν, hν, _⟩ := h.1
  obtain ⟨νR, hνR, _⟩ := hν
  apply Classical.epsilon_spec
  exact ⟨νR 0, by simpa only [Nat.cast_zero, zero_add] using hνR 0⟩

theorem wholeP_spec_of (h : S43.WholePlane) :
    S43.IsWholePlaneNestedCLE4 S49.wholeP :=
  Classical.epsilon_spec h.1.exists

theorem LoopNames_core_of (h : S43.WholePlane) :
    S43.IsNestedCLE4In (S43.disk 1) S49.nestP ∧
      S43.IsWholePlaneNestedCLE4 S49.wholeP :=
  ⟨nestP_spec_of h, wholeP_spec_of h⟩

theorem wholeP_unique_of (h : S43.WholePlane)
    {ν : ProbabilityMeasure ST3.LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) : ν = S49.wholeP :=
  h.1.unique hν (wholeP_spec_of h)

/-- Exactly the outstanding part of the current statement: identification
of the field selectors with ST3's still-unswitched soup selectors. -/
theorem LoopNames_iff_of (h : S43.WholePlane) :
    S49.LoopNames ↔
      S49.nestP = ST3.nestedDiskLaw 1 zero_lt_one ∧
        S49.wholeP = ST3.cle4Law := by
  constructor
  · exact fun hn => hn.2.2
  · exact fun he => ⟨nestP_spec_of h, wholeP_spec_of h, he⟩

/-- These local definitions do not alter any existing ST3 definition. -/
def nestedDiskLaw (R : ℝ) (_hR : 0 < R) :
    ProbabilityMeasure ST3.LoopCollection :=
  Classical.epsilon (S43.IsNestedCLE4In (S43.disk R))

def cle4Law : ProbabilityMeasure ST3.LoopCollection :=
  Classical.epsilon S43.IsWholePlaneNestedCLE4

def LoopNamesCF29 : Prop :=
  S43.IsNestedCLE4In (S43.disk 1) S49.nestP ∧
    S43.IsWholePlaneNestedCLE4 S49.wholeP ∧
      S49.nestP = nestedDiskLaw 1 zero_lt_one ∧ S49.wholeP = cle4Law

/-- The repaired selector statement, with fewer than the listed inputs. -/
theorem LoopNames_repaired_of (h : S43.WholePlane) : LoopNamesCF29 :=
  ⟨nestP_spec_of h, wholeP_spec_of h, rfl, rfl⟩

#print axioms LoopNames_core_of
#print axioms wholeP_unique_of
#print axioms LoopNames_iff_of
#print axioms LoopNames_repaired_of

end CriticalFK.P606
