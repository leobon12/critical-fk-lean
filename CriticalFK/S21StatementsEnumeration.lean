import CriticalFK.S21DefsEnumeration

noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.S21

/-- The finite enumeration is exactly the supplied fixed-code specifications;
shared row labels use a single ordinary move. from: D11.2-Code, E11.5,
U11.2-Factorial. No mass or entropy estimate is a field of the enumeration. -/
def EnumerationFacts : Prop :=
  (∀ (R J d m A B H budget : ℕ) (q : ExactAssignment m H budget)
    (c : AddressCode R J (d + m) A B) (a : AddressLayout d m) (s : Scales)
    (U C L : ℝ), q.Valid c a s U →
      (q.graph c a s U C L).Valid s.J ∧
      (q.graph c a s U C L).bases.card = d ∧
      q.indices.card ≤ m ∧
      (∀ k ∈ q.indices, (q.group k).Nonempty) ∧
      (∀ k ∈ q.indices, ∀ l ∈ q.indices, k ≠ l → Disjoint (q.group k) (q.group l))) ∧
  (∀ (R J d m A B H budget : ℕ) (q : ExactAssignment m H budget)
    (c : AddressCode R J (d + m) A B) (a : AddressLayout d m) (s : Scales) (U : ℝ),
      q ∈ exactAssignments c a s U H budget ↔ q.Valid c a s U) ∧
  (∀ (n : ℕ) (F : Leaves n), (fullGaps F).length ≤ n ∧
    ∀ pair ∈ fullGaps F, pair.1 < pair.2 ∧
      ∀ e, ¬ (pair.1 < F.time e ∧ F.time e < pair.2))

end CriticalFK.S21
