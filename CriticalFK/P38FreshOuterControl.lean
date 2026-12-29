import CriticalFK.P38FreshExtent

/-! Joint outer-size control after entering a conformal-radius scale.
The first child has a tight outer size; occupation bounds make the parent
at a fixed later generation small, and the next child has a tight size. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10

def OuterFailure (a C η : ℝ) (N : ℕ) (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  BranchOutside 1 (a * C) U c k ∨ BranchOutside (N + 1) (a * η) U c k

theorem measurable_outerFailure (hF : TwoValuedFamilySpec twoValuedFamily)
    (a C η : ℝ) (N : ℕ) : MeasurableLocalProperty (OuterFailure a C η N) := by
  intro W
  convert (measurable_branchOutside hF 1 (a * C) W).union
    (measurable_branchOutside hF (N + 1) (a * η) W) using 1
  ext p
  simp only [mem_union, mem_ofPred_eq, OuterFailure]
  tauto

theorem exists_fresh_outer_control (h : S43.U6_1a) {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ a : ℝ, 0 < a →
      ∀ U : Window, S43.BoundedDisk U → (0 : ℂ) ∈ points U →
      conformalRadius U 0 ≤ a → ∀ c : ℝ,
      (gffLaw U (fun _ => c)) {k | OuterFailure a C η N U c k} ≤ ENNReal.ofReal ε := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨C, hC, hbound⟩ := uniform_root_cell_extent h he
  let δ := min (η / (2 * C)) (1 / 2 : ℝ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hCδ : C * δ ≤ η := by
    have hh : δ ≤ η / (2 * C) := min_le_left _ _
    have hh' := (le_div_iff₀ (show 0 < 2 * C by positivity)).1 hh
    nlinarith
  obtain ⟨N, hshrink⟩ := uniform_pointRadius_shrink h he hδ hδ1
  refine ⟨C, hC, N, ?_⟩
  intro a ha U hU hz hroot c
  let μ := gffLaw U (fun _ => c)
  let A : Set (Fld U) := {k | BranchOutside 1 (a * C) U c k}
  let B : Set (Fld U) := {k | δ * a ≤ pointRadius U c 0 N k}
  let D : Set (Fld U) := {k | pointRadius U c 0 N k ≤ δ * a ∧
    BranchOutside (N + 1) (a * η) U c k}
  have hA : μ A ≤ ENNReal.ofReal (ε / 3) :=
    fresh_branch_extent_le h hC.le hbound hU hz (by nlinarith) hroot c
  have hB : μ B ≤ ENNReal.ofReal (ε / 3) := hshrink a ha U hU 0 hz hroot c
  have hD : μ D ≤ ENNReal.ofReal (ε / 3) := by
    apply point_small_parent_extent_le h (t := δ * a) _ hU hz c N
    intro V hV hzV hr d
    apply fresh_branch_extent_le h hC.le hbound hV hzV _ hr d
    calc
      C * (δ * a) = a * (C * δ) := by ring
      _ ≤ a * η := mul_le_mul_of_nonneg_left hCδ ha.le
  have hsub : {k | OuterFailure a C η N U c k} ⊆ A ∪ (B ∪ D) := by
    intro k hk
    rcases hk with hk | hk
    · exact Or.inl hk
    · by_cases hr : δ * a ≤ pointRadius U c 0 N k
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨(lt_of_not_ge hr).le, hk⟩)
  calc
    μ {k | OuterFailure a C η N U c k} ≤ μ (A ∪ (B ∪ D)) := measure_mono hsub
    _ ≤ μ A + (μ B + μ D) := (measure_union_le _ _).trans
      (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ ENNReal.ofReal (ε / 3) +
        (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) := add_le_add hA (add_le_add hB hD)
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add he.le he.le,
        ← ENNReal.ofReal_add he.le (add_nonneg he.le he.le)]
      congr 1
      ring

#print axioms exists_fresh_outer_control
end CriticalFK.P38
