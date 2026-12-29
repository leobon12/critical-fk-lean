import CriticalFK.P923Chart

/-! P923: for constant heights a germ event has probability zero or one, and the value does not depend on the heights. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P923
open MoT.S03F1 MoT.S11ZG MoT.Anc S10 P555

variable {x : ℂ} {L : Set FieldPair}

theorem zero_one (hL : ∀ n, MeasurableSet[lo x n] L) (c d : ℝ) :
    two (psi x c d ⁻¹' L) = 0 ∨ two (psi x c d ⁻¹' L) = 1 := by
  refine two_germ _ (MeasurableSpace.measurableSet_iInf.2 fun n => ?_)
  obtain ⟨B, hB, rfl⟩ := hL n
  have hm := ((measurable_loc x n).comp ((measurable_add_fld (regular _ fun _ => c)).prodMap
    (measurable_add_fld (regular _ fun _ => d)))).comp (measurable_twoN n)
  have e : psi x c d ⁻¹' (pairRestriction x n ⁻¹' B) = (fun p : PlaneField × PlaneField =>
      loc x n (shift (near (1 / ((n : ℝ) + 1)) p.1) c, shift (near (1 / ((n : ℝ) + 1)) p.2) d)) ⁻¹' B := by
    ext p
    simp only [mem_preimage, pr_psi]
  rw [e]
  exact hm hB

/-- Near `x` the two heights can be put into the two fields. -/
theorem pr_cut (x : ℂ) {n : ℕ} (hr : 1 / ((n : ℝ) + 1) ≤ 1 / 4) (c d : ℝ) (p : PlaneField × PlaneField) :
    pairRestriction x n (psi x 0 0 (p.1 + regular ⊤ (cut c).1, p.2 + regular ⊤ (cut d).1)) =
      pairRestriction x n (psi x c d p) := by
  rw [pr_psi, pr_psi, near_cut hr, near_cut hr, Lib.N21_2Fin.shift_zero, Lib.N21_2Fin.shift_zero]

attribute [local irreducible] psi pairRestriction

/-- The heights do not matter. -/
theorem null_all (hL : ∀ n, MeasurableSet[lo x n] L) (h0 : two (psi x 0 0 ⁻¹' L) = 0) (c d : ℝ) :
    two (psi x c d ⁻¹' L) = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 / 4 by norm_num)
  have hLm : MeasurableSet L := lo_le x n _ (hL n)
  have m0 : Measurable (psi x 0 0) :=
    Measurable.comp (g := fun q : (PlaneField × PlaneField) × (ℝ × ℝ) => psi x q.2.1 q.2.2 q.1)
      (f := fun p => (p, ((0 : ℝ), (0 : ℝ)))) (measurable_psi x) (measurable_id.prodMk measurable_const)
  have mT : Measurable fun p : PlaneField × PlaneField =>
      (p.1 + regular ⊤ (cut c).1, p.2 + regular ⊤ (cut d).1) :=
    (measurable_add_fld _).prodMap (measurable_add_fld _)
  have h := two_shift c d h0
  rw [Measure.map_apply mT (m0 hLm)] at h
  obtain ⟨B, -, hB⟩ := hL n
  have e : psi x c d ⁻¹' L = (fun p : PlaneField × PlaneField =>
      (p.1 + regular ⊤ (cut c).1, p.2 + regular ⊤ (cut d).1)) ⁻¹' (psi x 0 0 ⁻¹' L) := by
    ext p
    rw [← hB]
    simp only [mem_preimage]
    rw [pr_cut x hn.le c d p]
  rw [e]
  exact h

end CriticalFK.P923
