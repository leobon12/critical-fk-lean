import CriticalFK.P76BranchNorm
import CriticalFK.P76PartitionReal

noncomputable section
open Real Set
open scoped BigOperators

namespace CriticalFK.P76
open S03

lemma exists_branch_parameter {x : ℝ} (hx : 0 < x) (hxX : x < X) :
    ∃ s ∈ Ioo (0:ℝ) 1, branchQ s = c x := by
  have hq := cStar_lt_c hx hxX
  have hq0 : 0 < c x := by unfold c; positivity
  have hq2 : 8 < c x^2 := by
    have hc2 : cStar^2 = 8 := sq_sqrt (by norm_num)
    have hc0 : 0 < cStar := by unfold cStar F03.cStar; positivity
    nlinarith
  have hδ : 1-8/c x^2 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · have hh := (div_lt_one (sq_pos_of_pos hq0)).mpr hq2
      linarith
    · have hh : 0 < 8/c x^2 := div_pos (by norm_num) (sq_pos_of_pos hq0)
      linarith
  obtain ⟨s, hs, he⟩ := exists_elliptic_parameter hδ
  refine ⟨s, hs, ?_⟩
  have hsq : branchQ s^2 = c x^2 := by
    rw [branchQ_square hs, he]
    field_simp
    ring
  nlinarith [branchQ_pos hs]

/-- The analytic moment law is identified with the actual disk partition by
the named Tutte recursion and the critical disk bound. -/
theorem branchCoeff_eq_partitionCoeff (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x s : ℝ} (hx : 0 < x) (hxX : x < X) (hs : s ∈ Ioo (0:ℝ) 1)
    (hq : branchQ s = c x) : branchCoeff s = partitionCoeff x := by
  have ht : 8/c x^2 < 1 := by
    rw [← hq, branch_parameter hs]
    linarith [(realDelta_mem_unit hs).1]
  apply real_fixed_unique (by positivity) ht
    (branchCoeff_summable_norm hs) (partitionCoeff_summable_norm h hr hxX.le)
    (branchNorm_lt_two hs).le (partitionCoeff_normMass_le_two h hr hxX.le)
    (branchCoeff_zero hs) (partitionCoeff_zero x)
  · intro p
    simpa only [hq] using branchCoeff_fixed hs p
  · exact partitionCoeff_fixed h hr hx hxX.le

theorem branch_disk_moments (h : S03.U3_criticalDisk) (hr : S03.E3_3)
    {x s : ℝ} (hx : 0 < x) (hxX : x < X) (hs : s ∈ Ioo (0:ℝ) 1)
    (hq : branchQ s = c x) (p : ℕ) :
    F p x = F03.diskMoment (branchA s) (branchB s) (c x) p := by
  have he := congrFun (branchCoeff_eq_partitionCoeff h hr hx hxX hs hq) p
  rw [partitionCoeff_eq hx, branchCoeff, candidateCoeff, hq] at he
  have hq0 : c x ≠ 0 := by unfold c; positivity
  have hh := congrArg (fun z : ℝ => z*c x^p) he
  simpa only [div_mul_cancel₀ _ (pow_ne_zero p hq0)] using hh.symm

/-- Full selected-cut theorem from the critical disk bound and named map recursion. -/
theorem resolvent_of_recursion (h : CriticalFK.S03.U3_criticalDisk)
    (hr : CriticalFK.S03.E3_3) : CriticalFK.S03.U3_resolvent := by
  intro x hx hxX
  obtain ⟨s, hs, hq⟩ := exists_branch_parameter hx hxX
  apply spectralCut_isResolvent_of_exists
  refine ⟨explicitCut (c x) (branchA s) (branchB s),
    explicitCut_isResolvent h hxX (branchA_pos hs) (branchA_lt_B hs) ?_ ?_⟩
  · exact (branch_endpoints hs).1.trans hq
  · exact branch_disk_moments h hr hx hxX hs hq

theorem U3_resolvent_of (hcrit : CriticalFK.S03.U3_criticalDisk)
    (hr : CriticalFK.S03.E3_3) : CriticalFK.S03.U3_resolvent :=
  resolvent_of_recursion hcrit hr

end CriticalFK.P76
