import CriticalFK.F14ActivityBranch
import CriticalFK.F03DiskMomentDerivatives

namespace CriticalFK.F14
open Real Set Filter
open scoped Topology

lemma exists_activity_parameter {q : ℝ} (hq : F03.cStar < q) :
    ∃ s ∈ Ioo (0 : ℝ) 1, P76.branchQ s = q := by
  have hc : 0 < F03.cStar := by unfold F03.cStar; positivity
  have hq0 := hc.trans hq
  have hc2 : F03.cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  have hq2 : 8 < q ^ 2 := by nlinarith
  have hδ : 1 - 8 / q ^ 2 ∈ Ioo (0 : ℝ) 1 := by
    constructor
    · linarith [(div_lt_one (sq_pos_of_pos hq0)).mpr hq2]
    · have : 0 < 8 / q ^ 2 := by positivity
      linarith
  obtain ⟨s, hs, he⟩ := P76.exists_elliptic_parameter hδ
  refine ⟨s, hs, ?_⟩
  have hsq : P76.branchQ s ^ 2 = q ^ 2 := by
    rw [P76.branchQ_square hs, he]
    field_simp
    ring
  nlinarith [P76.branchQ_pos hs]

noncomputable def activityParameter (q : ℝ) : ℝ :=
  if h : F03.cStar < q then Classical.choose (exists_activity_parameter h) else 1 / 2

lemma activityParameter_spec {q : ℝ} (hq : F03.cStar < q) :
    activityParameter q ∈ Ioo 0 1 ∧ P76.branchQ (activityParameter q) = q := by
  simpa only [activityParameter, dif_pos hq] using Classical.choose_spec (exists_activity_parameter hq)

noncomputable def activityA (q : ℝ) : ℝ := P76.branchA (activityParameter q)
noncomputable def activityB (q : ℝ) : ℝ := P76.branchB (activityParameter q)

lemma activity_endpoints {q : ℝ} (hq : F03.cStar < q) :
    0 < activityA q ∧ activityA q < activityB q ∧
    F03.moment (activityA q) (activityB q) 1 = q ∧
    q ^ 2 - activityA q * activityB q * F03.moment (activityA q) (activityB q) (-1) ^ 2 = 8 := by
  obtain ⟨hs, he⟩ := activityParameter_spec hq
  have hm := (P76.branch_endpoints hs).1.trans he
  refine ⟨P76.branchA_pos hs, P76.branchA_lt_B hs, hm, ?_⟩
  exact (F03.explicit_normalization_iff (P76.branchA_pos hs) (P76.branchA_lt_B hs) hm).mp
    (P76.branch_endpoints hs).2

lemma activityReal_moment {q : ℝ} (hq : F03.cStar < q) (p : ℕ) :
    activityReal (8 / q ^ 2) p = F03.diskMoment (activityA q) (activityB q) q p / q ^ p := by
  obtain ⟨hs, he⟩ := activityParameter_spec hq
  have h := congrFun (activityReal_eq_branch hs) p
  simpa only [he, P76.branchCoeff, P76.candidateCoeff, activityA, activityB] using h

lemma activityMoment_one_hasDerivAt {q : ℝ} (hq : F03.cStar < q) :
    HasDerivAt (fun c => F03.diskMoment (activityA c) (activityB c) c 1)
      (1 + (q / F03.moment (activityA q) (activityB q) (-1) -
        F03.moment (activityA q) (activityB q) 2) / 4) q := by
  exact (F03.disk_moment_derivatives (s := q + 1) (by linarith) ⟨hq, by linarith⟩
    (fun c hc => (activity_endpoints hc.1).1)
    (fun c hc => (activity_endpoints hc.1).2.1)
    (fun c hc => (activity_endpoints hc.1).2.2.1)
    (fun c hc => (activity_endpoints hc.1).2.2.2)).1

end CriticalFK.F14
