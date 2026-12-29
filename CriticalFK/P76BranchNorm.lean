import CriticalFK.P76BranchEndpoints
import CriticalFK.P76SignedUniqueness

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators

namespace CriticalFK.P76
open F03

lemma branchCoeff_fixed {s : ℝ} (hs : s ∈ Ioo 0 1) (p : ℕ) :
    branchCoeff s (p+1) = (8/branchQ s^2)*realBilinear (branchCoeff s) (branchCoeff s) p := by
  have h := candidateCoeff_recursion (branchA_pos hs) (branchA_lt_B hs) (branchQ_pos hs)
    (branch_endpoints hs).1 (branch_endpoints hs).2 p
  change branchCoeff s (p+1) =
    (1/branchQ s^2)*(∑ i ∈ Finset.range p, branchCoeff s i*branchCoeff s (p-1-i))+
    (2/branchQ s^2)*(∑' k, ∑' l, (F10.nbKernel k l : ℝ)*
      branchCoeff s (p+k)*branchCoeff s l) at h
  rw [h]
  have he : (∑' k, ∑' l, (F10.nbKernel k l : ℝ)*branchCoeff s (p+k)*branchCoeff s l) =
      ∑' k, ∑' l, (F10.nbKernel k l : ℝ)*branchCoeff s l*branchCoeff s (p+k) := by
    apply tsum_congr
    intro k
    apply tsum_congr
    intro l
    ring
  rw [he]
  unfold realBilinear
  ring

lemma branchCoeff_zero {s : ℝ} (hs : s ∈ Ioo 0 1) : branchCoeff s 0 = 1 :=
  candidateCoeff_zero (branch_endpoints hs).2

lemma branchNorm_inequality {s : ℝ} (hs : s ∈ Ioo 0 1) :
    branchNorm s ≤ 1+((8/branchQ s^2)/4)*(branchNorm s*branchNorm s) :=
  real_fixed_normMass_le (by positivity) (branchCoeff_summable_norm hs)
    (branchCoeff_zero hs) (branchCoeff_fixed hs)

lemma branchNorm_continuousOn {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ContinuousOn branchNorm (Icc a b) := by
  by_cases hab : a ≤ b
  · have hs : Icc a b ⊆ Ioo (0:ℝ) 1 := fun x hx => ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have har : 0 ≤ 1-sqrt a := by
      have h : sqrt a ≤ 1 := (sqrt_le_one).mpr (hab.trans hb.le)
      linarith
    have har' : 1-sqrt a < 1 := by linarith [sqrt_pos.mpr ha]
    apply continuousOn_tsum (fun p => ((branchCoeff_continuous p).mono hs).norm)
      (summable_geometric_of_lt_one har har')
    intro p s hs'
    rw [norm_norm]
    apply (branchCoeff_norm_le (hs hs') p).trans
    apply pow_le_pow_left₀ (branchRadius_mem (hs hs')).1.le
    exact (branchRadius_le (hs hs')).trans (by linarith [sqrt_le_sqrt hs'.1])
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hab)]
    exact continuousOn_empty _

lemma branchNorm_le_geometric {s : ℝ} (hs : s ∈ Ioo 0 1) :
    branchNorm s ≤ 1/(1-branchRadius s) := by
  have hr := branchRadius_mem hs
  have hh := (hasSum_geometric_of_lt_one hr.1.le hr.2).tsum_eq
  rw [one_div, ← hh]
  exact (branchCoeff_summable_norm hs).tsum_le_tsum (branchCoeff_norm_le hs)
    (summable_geometric_of_lt_one hr.1.le hr.2)

lemma branchNorm_small {s : ℝ} (hs : s ∈ Ioo 0 1) (hs' : 1/4 < s) :
    branchNorm s < 2 := by
  have hr := branchRadius_mem hs
  have hsqrt : 1/2 < sqrt s := by nlinarith [sq_sqrt hs.1.le, sqrt_nonneg s]
  have hr2 : branchRadius s < 1/2 := by linarith [branchRadius_le hs]
  apply (branchNorm_le_geometric hs).trans_lt
  exact (div_lt_iff₀ (sub_pos.mpr hr.2)).mpr (by linarith)

/-- Continuation from small activity selects the norm-below-two branch. -/
theorem branchNorm_lt_two {s : ℝ} (hs : s ∈ Ioo 0 1) : branchNorm s < 2 := by
  let b := (s+1)/2
  have hb : b ∈ Ioo (0:ℝ) 1 := by dsimp [b]; constructor <;> linarith [hs.1, hs.2]
  have hsb : s ≤ b := by dsimp [b]; linarith [hs.2]
  have hbsmall : branchNorm b < 2 := branchNorm_small hb (by dsimp [b]; linarith [hs.1])
  by_contra h
  have hn : 2 ≤ branchNorm s := le_of_not_gt h
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hsb
    (branchNorm_continuousOn hs.1 hb.2) ⟨hbsmall.le, hn⟩
  have hzs : z ∈ Ioo (0:ℝ) 1 := ⟨hs.1.trans_le hz.1, hz.2.trans_lt hb.2⟩
  have ht : 8/branchQ z^2 < 1 := by
    rw [branch_parameter hzs]
    linarith [(realDelta_mem_unit hzs).1]
  exact norm_ne_two ht (branchNorm_inequality hzs) he

end CriticalFK.P76
