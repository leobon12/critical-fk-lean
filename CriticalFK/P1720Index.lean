import CriticalFK.P1720Gen
import CriticalFK.P475Read

/-! P1720, part 5: the cut number of a label and its constant are, up to null sets, Borel functions with countably many values; the pieces of a sample in
terms of the cuts. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1720
open S05
open P475 (Data Cs)
open S44 (critLaw)
open S07 (cutIndex cutReadout CriticalBranch)

/-- An optional number as a number, 0 for none. -/
def num (o : Option ℕ) : ℕ := o.elim 0 (· + 1)

theorem num_succ {o : Option ℕ} {m : ℕ} : num o = m + 1 ↔ o = some m := by cases o <;> simp [num]
theorem num_zero {o : Option ℕ} : num o = 0 ↔ o = none := by cases o <;> simp [num]

theorem index_meas (H : S44.CritMap_exists) {ν : Measure MarkedD} [IsFiniteMeasure ν] (hν : ∀ᵐ d ∂ν, P112.Marks d) (k : ℕ) :
    ∃ f : Cs → ℕ, Measurable f ∧ ∀ᵐ p ∂ν.prod critLaw, num (cutIndex (cutReadout 2 p) k) = f p := by
  have h1 : ∀ n, NullMeasurableSet {p : Cs | num (cutIndex (cutReadout 2 p) k) = n} (ν.prod critLaw) := by
    have h2 : ∀ n, NullMeasurableSet {p : Cs | num (cutIndex (cutReadout 2 p) k) = n + 1} (ν.prod critLaw) := fun n => by
      simp only [num_succ]; exact P475.index_null H hν k n
    rintro (_ | n)
    · have e : {p : Cs | num (cutIndex (cutReadout 2 p) k) = 0} = (⋃ n, {p : Cs | num (cutIndex (cutReadout 2 p) k) = n + 1})ᶜ := by
        ext p
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists]
        exact ⟨fun h n => by omega, fun h => by
          by_contra h3
          exact h _ (Nat.succ_pred_eq_of_ne_zero h3).symm⟩
      rw [e]; exact (NullMeasurableSet.iUnion h2).compl
    · exact h2 n
  have h3 : NullMeasurable (fun p : Cs => num (cutIndex (cutReadout 2 p) k)) (ν.prod critLaw) := fun s _ => by
    have e : (fun p : Cs => num (cutIndex (cutReadout 2 p) k)) ⁻¹' s = ⋃ n ∈ s, {p : Cs | num (cutIndex (cutReadout 2 p) k) = n} := by
      ext p; simp
    rw [e]; exact NullMeasurableSet.biUnion s.to_countable fun n _ => h1 n
  have h4 := h3.aemeasurable
  exact ⟨h4.mk _, h4.measurable_mk, h4.ae_eq_mk⟩

/-- Different labels have different cuts. -/
theorem index_inj {b : CriticalBranch} {k k' n : ℕ} (h : cutIndex b k = some n) (h' : cutIndex b k' = some n) : k = k' := by
  obtain ⟨j, hj, ch, h1, h2, h3⟩ := P475.fit_iff.1 (P475.cutIndex_iff.1 h).1
  obtain ⟨j', hj', ch', h1', h2', h3'⟩ := P475.fit_iff.1 (P475.cutIndex_iff.1 h').1
  obtain rfl := Option.some.inj (h1.symm.trans h1')
  have e : j = j' := by
    refine Prod.ext (h2.symm.trans h2') ?_
    have e := h3.symm.trans h3'
    revert e
    cases j.2 <;> cases j'.2 <;> simp [S07.toBool]
  subst e
  exact (P142.isJumpEnumeration.2 _).2 _ _ _ hj hj'

/-- The three possible constants. -/
def lev (i : Fin 3) : ℝ := if i = 1 then 2 * S10.heightGap else if i = 2 then -(2 * S10.heightGap) else 0
def rd (x : ℝ) : Fin 3 := if x = 2 * S10.heightGap then 1 else if x = -(2 * S10.heightGap) then 2 else 0

theorem meas_rd : Measurable rd :=
  Measurable.ite (measurableSet_singleton _) measurable_const (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const)

theorem lev_rd (x : PinchDisk S05.D) : lev (rd (S44.cutConst 0 x)) = S44.cutConst 0 x := by
  have hg := P201.gap_pos
  have n1 : ¬ -(2 * S10.heightGap) = 2 * S10.heightGap := by intro h; linarith
  have n2 : ¬ (0 : ℝ) = 2 * S10.heightGap := by intro h; linarith
  have n3 : ¬ (0 : ℝ) = -(2 * S10.heightGap) := by intro h; linarith
  unfold S44.cutConst
  split_ifs
  · rw [zero_sub]; unfold rd; rw [ite_eq_right n1, ite_eq_left rfl]; simp [lev]
  · rw [zero_add]; unfold rd; rw [ite_eq_left rfl]; simp [lev]
  · unfold rd; rw [ite_eq_right n2, ite_eq_right n3]; simp [lev]

end CriticalFK.P1720
