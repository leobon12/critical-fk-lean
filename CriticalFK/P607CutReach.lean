import CriticalFK.P468TreeInfinite

/-! P607: the independent alternating tree reaches an old-side disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P607
open P25 P468

theorem leaf_is_standard {v : PrefixState} (hv : criticalPm.Leaf v.ty) :
    ∃ t, v = .standard t := by
  cases v with
  | root =>
    have h := lm4_pos
    simp only [PrefixState.ty, Pm.Leaf, criticalPm] at hv
    rcases hv.2 with h' | h' <;> linarith
  | bead s e => cases s <;> cases e <;> simp [PrefixState.ty, beadType, Pm.Leaf] at hv
  | standard t => exact ⟨t,rfl⟩

theorem standard_old_ancestor {ν : Nd} {ω : Om} {z : ℂ}
    (hs : ∃ t, cutState ν = .standard t) (hz : cuttingTree.on z ν ω) :
    ∃ (s : Side) (e : Bool) (k : ℕ) (ρ : Nd), cutState ρ = .bead s e ∧
      cuttingTree.on z ((s,k) :: ρ) ω := by
  induction ν with
  | nil => obtain ⟨t,ht⟩ := hs; cases ht
  | cons i ν ih =>
    rcases i with ⟨r,k⟩
    cases he : cutState ν with
    | root =>
      obtain ⟨t,ht⟩ := hs
      simp only [cutState, he, PrefixState.next] at ht
      cases ht
    | bead s e =>
      by_cases hr : r = s
      · subst r
        exact ⟨s,e,k,ν,he,hz⟩
      · obtain ⟨t,ht⟩ := hs
        simp only [cutState, he, PrefixState.next, hr, ite_false] at ht
        cases ht
    | standard t =>
      exact ih ⟨t,he⟩ (cuttingTree_ok.on_cons.1 hz).1

theorem cutting_reaches_old_side {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂cuttingTree.P, ∃ (s : Side) (e : Bool) (k : ℕ) (ρ : Nd),
      cutState ρ = .bead s e ∧ cuttingTree.on z ((s,k) :: ρ) ω := by
  filter_upwards [cuttingTree_reach 0 hz] with ω ⟨ν,_,hleaf,hon⟩
  exact standard_old_ancestor (leaf_is_standard hleaf) hon

end CriticalFK.P607
#print axioms CriticalFK.P607.cutting_reaches_old_side
