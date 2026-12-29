import CriticalFK.P864Geometry
import Mathlib.Analysis.SpecificLimits.Basic

/-! A truth test for the compact-hit inference only. This is not a
counterexample satisfying the full primary-extraction contract. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P864

/-- The separated-buffer definition permits a singleton protection. -/
def testBuffers : S12.PrivateBuffers 1 ℝ where
  inner _ := ∅
  protection _ := {0}
  buffer _ := univ

theorem testBuffers_separated : testBuffers.Separated := by
  constructor
  · intro i
    exact ⟨isCompact_empty, isCompact_singleton, isOpen_univ,
      empty_subset _, subset_univ _⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))

theorem testBuffers_tangent :
    (({0} : Set ℝ) ∩ testBuffers.protection 0).Nonempty ∧
    ¬ (({0} : Set ℝ) ∩ interior (testBuffers.protection 0)).Nonempty := by
  simp [testBuffers]

def testPoint (j : ℕ) : ℝ := if j % 2 = 0 then 0 else 1 / ((j : ℝ) + 1)

theorem testPoint_tendsto : Tendsto testPoint atTop (𝓝 0) := by
  apply squeeze_zero (fun j => ?_) (fun j => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  · unfold testPoint
    split_ifs <;> positivity
  · unfold testPoint
    split_ifs
    · positivity
    · rfl

theorem testPoint_hits (j : ℕ) :
    (({testPoint j} : Set ℝ) ∩ {0}).Nonempty ↔ j % 2 = 0 := by
  have hn : (j : ℝ) + 1 ≠ 0 := by positivity
  by_cases hj : j % 2 = 0 <;> simp [testPoint, hj, hn]

/-- Both directed Hausdorff estimates hold, but the compact-hit Boolean
has no eventual value. Even and odd indices witness the failure. -/
theorem compact_hit_not_stable :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      (∀ x ∈ ({testPoint j} : Set ℝ), ∃ y ∈ ({0} : Set ℝ), dist x y < ε) ∧
      (∀ y ∈ ({0} : Set ℝ), ∃ x ∈ ({testPoint j} : Set ℝ), dist x y < ε)) ∧
    ¬ ∃ Q : Prop, ∀ᶠ j in atTop, (({testPoint j} : Set ℝ) ∩ {0}).Nonempty ↔ Q := by
  constructor
  · intro ε hε
    have hdist := (Metric.tendsto_nhds.mp testPoint_tendsto) ε hε
    filter_upwards [hdist] with j hj
    constructor
    · intro x hx
      have hx' : x = testPoint j := hx
      exact ⟨0, rfl, hx' ▸ hj⟩
    · intro y hy
      have hy' : y = 0 := hy
      exact ⟨testPoint j, rfl, hy' ▸ hj⟩
  · rintro ⟨Q, hQ⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hQ
    have he := (testPoint_hits (2 * N)).symm.trans (hN (2 * N) (by omega))
    have ho := (testPoint_hits (2 * N + 1)).symm.trans
      (hN (2 * N + 1) (by omega))
    have hQ' : Q := he.mp (by omega)
    have : (2 * N + 1) % 2 = 0 := ho.mpr hQ'
    omega

#print axioms compact_hit_not_stable
end CriticalFK.P864
