import CriticalFK.P76CandidateBounds

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76
open F03

lemma realDelta_strictMono_unit : StrictMonoOn realDelta (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) realDelta_continuousOn_unit
  simpa only [interior_Icc] using fun x hx => realDelta_deriv_pos hx

lemma realDelta_mem_unit {s : ℝ} (hs : s ∈ Ioo 0 1) : realDelta s ∈ Ioo 0 1 := by
  constructor
  · simpa only [realDelta_zero] using realDelta_strictMono_unit
      (show (0:ℝ) ∈ Icc 0 1 by norm_num) ⟨hs.1.le, hs.2.le⟩ hs.1
  · simpa only [realDelta_one] using realDelta_strictMono_unit
      ⟨hs.1.le, hs.2.le⟩ (show (1:ℝ) ∈ Icc 0 1 by norm_num) hs.2

def branchQ (s : ℝ) : ℝ := sqrt (8/(1-realDelta s))
def branchBeta (s : ℝ) : ℝ := branchQ s/Jplus s
def branchA (s : ℝ) : ℝ := s*(branchBeta s)^2
def branchB (s : ℝ) : ℝ := (branchBeta s)^2
def branchRadius (s : ℝ) : ℝ := 1-sqrt s/Jplus s
def branchCoeff (s : ℝ) (p : ℕ) : ℝ := candidateCoeff (branchA s) (branchB s) (branchQ s) p
def branchNorm (s : ℝ) : ℝ := ∑' p, ‖branchCoeff s p‖

lemma branchQ_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < branchQ s :=
  sqrt_pos.mpr (div_pos (by norm_num) (sub_pos.mpr (realDelta_mem_unit hs).2))

lemma branchBeta_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < branchBeta s :=
  div_pos (branchQ_pos hs) (Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩)

lemma branchA_pos {s : ℝ} (hs : s ∈ Ioo 0 1) : 0 < branchA s :=
  mul_pos hs.1 (sq_pos_of_pos (branchBeta_pos hs))

lemma branchA_lt_B {s : ℝ} (hs : s ∈ Ioo 0 1) : branchA s < branchB s := by
  exact mul_lt_of_lt_one_left (sq_pos_of_pos (branchBeta_pos hs)) hs.2

lemma branchQ_square {s : ℝ} (hs : s ∈ Ioo 0 1) :
    branchQ s^2 = 8/(1-realDelta s) :=
  sq_sqrt (div_nonneg (by norm_num) (sub_nonneg.mpr (realDelta_mem_unit hs).2.le))

lemma branch_parameter {s : ℝ} (hs : s ∈ Ioo 0 1) :
    8/branchQ s^2 = 1-realDelta s := by
  rw [branchQ_square hs]
  field_simp

theorem branch_endpoints {s : ℝ} (hs : s ∈ Ioo 0 1) :
    moment (branchA s) (branchB s) 1 = branchQ s ∧
    densityMass (branchA s) (branchB s) (inversionDensity (branchA s) (branchB s)) = 1 := by
  have hb := branchBeta_pos hs
  have hp := Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩
  have hsimp : branchA s/branchB s = s := by unfold branchA branchB; field_simp
  obtain ⟨hm, hi⟩ := scaled_moments (branchA_pos hs) (branchA_lt_B hs)
  rw [hsimp] at hm hi
  rw [branchB, sqrt_sq hb.le] at hm hi
  change moment (branchA s) (branchB s) 1 = branchBeta s*Jplus s at hm
  change moment (branchA s) (branchB s) (-1) = Jminus s/branchBeta s at hi
  have hmean : moment (branchA s) (branchB s) 1 = branchQ s := by
    rw [hm, branchBeta]
    exact div_mul_cancel₀ _ hp.ne'
  refine ⟨hmean, (explicit_normalization_iff (branchA_pos hs) (branchA_lt_B hs) hmean).mpr ?_⟩
  rw [hi]
  have he := branch_parameter hs
  unfold realDelta at he
  dsimp [branchA, branchB, branchBeta]
  field_simp [hb.ne', hp.ne', (branchQ_pos hs).ne'] at he ⊢
  nlinarith [he]

lemma branch_radius_eq {s : ℝ} (hs : s ∈ Ioo 0 1) :
    (branchQ s-sqrt (branchA s))/branchQ s = branchRadius s := by
  have hb := branchBeta_pos hs
  unfold branchA
  rw [sqrt_mul hs.1.le, sqrt_sq hb.le]
  unfold branchBeta branchRadius
  field_simp [(branchQ_pos hs).ne', (Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩).ne']

lemma branchRadius_mem {s : ℝ} (hs : s ∈ Ioo 0 1) : branchRadius s ∈ Ioo 0 1 := by
  have hg := cut_geometry_of_mean (branchA_pos hs) (branchA_lt_B hs) (branch_endpoints hs).1
  rw [← branch_radius_eq hs]
  exact ⟨div_pos hg.2.1 (branchQ_pos hs), (div_lt_one (branchQ_pos hs)).mpr hg.2.2.2⟩

lemma Jplus_le_one {s : ℝ} (hs : s ∈ Icc 0 1) : Jplus s ≤ 1 := by
  simpa only [moment, zpow_one, sqrt_one, Jplus] using mean_upper hs.1 hs.2

lemma branchRadius_le {s : ℝ} (hs : s ∈ Ioo 0 1) : branchRadius s ≤ 1-sqrt s := by
  unfold branchRadius
  have hp := Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩
  have hj := Jplus_le_one ⟨hs.1.le, hs.2.le⟩
  have hle : sqrt s ≤ sqrt s/Jplus s :=
    (le_div_iff₀ hp).mpr (mul_le_of_le_one_right (sqrt_nonneg s) hj)
  linarith

lemma branchCoeff_norm_le {s : ℝ} (hs : s ∈ Ioo 0 1) (p : ℕ) :
    ‖branchCoeff s p‖ ≤ branchRadius s^p := by
  simpa only [branchCoeff, branch_radius_eq hs] using candidateCoeff_norm_le
    (branchA_pos hs) (branchA_lt_B hs) (branchQ_pos hs)
    (branch_endpoints hs).1 (branch_endpoints hs).2 p

lemma branchCoeff_summable_norm {s : ℝ} (hs : s ∈ Ioo 0 1) :
    Summable (fun p => ‖branchCoeff s p‖) :=
  candidateCoeff_summable_norm (branchA_pos hs) (branchA_lt_B hs) (branchQ_pos hs)
    (branch_endpoints hs).1 (branch_endpoints hs).2

lemma branch_continuous : ContinuousOn branchA (Ioo 0 1) ∧
    ContinuousOn branchB (Ioo 0 1) ∧ ContinuousOn branchQ (Ioo 0 1) := by
  have hd := realDelta_continuousOn_unit.mono Ioo_subset_Icc_self
  have hq : ContinuousOn branchQ (Ioo 0 1) := by
    unfold branchQ
    exact (continuousOn_const.div (continuousOn_const.sub hd)
      (fun s hs => (sub_pos.mpr (realDelta_mem_unit hs).2).ne')).sqrt
  have hb : ContinuousOn branchBeta (Ioo 0 1) :=
    hq.div Jplus_continuous.continuousOn
      (fun s hs => (Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩).ne')
  exact ⟨continuousOn_id.mul (hb.pow 2), hb.pow 2, hq⟩

lemma branchCoeff_continuous (p : ℕ) : ContinuousOn (fun s => branchCoeff s p) (Ioo 0 1) :=
  candidateCoeff_continuousOn branch_continuous.1 branch_continuous.2.1 branch_continuous.2.2
    (fun s hs => branchA_pos hs) (fun s hs => branchA_lt_B hs)
    (fun s hs => (branchQ_pos hs).ne') p

end CriticalFK.P76
