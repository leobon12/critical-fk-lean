import CriticalFK.P76Support

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P76
open S03

lemma cStar_lt_c {x : ℝ} (hx : 0 < x) (hxX : x < X) : cStar < c x := by
  have hs : sqrt 8 = 2*sqrt 2 := by
    have h₂ := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have h₈ := sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)
    nlinarith [sqrt_nonneg 2, sqrt_nonneg 8]
  have hX : 0 < X := by unfold X; positivity
  have hcX : c X = cStar := by
    unfold c X cStar F03.cStar
    rw [hs]
    field_simp
    norm_num
  rw [← hcX]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

lemma F_zero (x : ℝ) : F 0 x = 1 := by
  have h : diskPartition 0 x = 1 := by
    rw [diskPartition, tsum_eq_single pointDisk]
    · simp [diskWeight, pointDisk, diskVolume, diskLoops]
    · intro D hD
      cases D with
      | inl D =>
        have : (Sum.inl D : Disk 0) = pointDisk := by
          congr
        exact (hD this).elim
      | inr D => exact (Nat.not_lt_zero _ D.2.property.1).elim
  simp only [F, h, ENNReal.toReal_one]

/-- Critical exponential moment bounds force the support bound of any positive
continuous candidate that has the actual disk moments. -/
theorem cut_right_le_cStar_of_moments (h : CriticalFK.S03.U3_criticalDisk)
    {x : ℝ} (hxX : x ≤ X) {C : Cut} (hl : C.left ≤ 0)
    (hc : ContinuousOn C.rho (Icc C.left C.right))
    (hzero : C.rho C.left = 0 ∧ C.rho C.right = 0)
    (hpos : ∀ y ∈ Ioo C.left C.right, 0 < C.rho y)
    (hmom : ∀ p : ℕ, F p x = ∫ y in C.left..C.right, y^p*C.rho y) :
    C.right ≤ cStar := by
  obtain ⟨M, _, hM⟩ := subcritical_uniform_moment_bound h
  apply endpoint_le_of_even_moments_bound hl (by unfold cStar F03.cStar; positivity) hc
  · intro y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hy₁
    · exact hzero.1.ge
    rcases eq_or_lt_of_le hy.2 with rfl | hy₂
    · exact hzero.2.ge
    · exact (hpos y ⟨hy₁, hy₂⟩).le
  · exact hpos
  · intro n
    rw [← hmom]
    exact hM (2*n) x hxX

end CriticalFK.P76
