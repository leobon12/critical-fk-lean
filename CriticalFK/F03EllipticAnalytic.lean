import CriticalFK.F03ComplexEllipticLimit
import CriticalFK.F03ParameterIntegral
import CriticalFK.F03ResolventIntegral

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma ellipticRadicand_mem_slitPlane {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    ellipticRadicand σ θ ∈ Complex.slitPlane := by
  have hre : (ellipticRadicand σ θ).re = σ.re * cos θ ^ 2 + sin θ ^ 2 := by
    simp only [ellipticRadicand, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him : (ellipticRadicand σ θ).im = σ.im * cos θ ^ 2 := by
    simp only [ellipticRadicand, ← Complex.ofReal_pow, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, add_zero]
  rcases hσ with hσ | hσ
  · left
    rw [hre]
    simpa only [cutParam, one_mul] using cutParam_pos hσ zero_lt_one θ
  · by_cases hcos : cos θ = 0
    · left
      rw [hre, hcos]
      have hsin : sin θ ^ 2 = 1 := by simpa [hcos] using sin_sq_add_cos_sq θ
      simp [hsin]
    · right
      rw [him]
      exact mul_ne_zero hσ (pow_ne_zero _ hcos)

lemma ellipticRadicand_ne_zero {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    ellipticRadicand σ θ ≠ 0 := by
  have h := ellipticRadicand_mem_slitPlane hσ θ
  intro he
  rw [he] at h
  simpa using h

lemma ellipticRoot_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    HasDerivAt (fun w => Complex.sqrt (ellipticRadicand w θ))
      ((cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ))) σ := by
  have h := (complexSqrt_hasDerivAt (ellipticRadicand_mem_slitPlane hσ θ)).comp σ
    (((hasDerivAt_id σ).mul_const ((cos θ : ℂ) ^ 2)).add_const ((sin θ : ℂ) ^ 2))
  convert! h using 1 <;> simp only [id_eq, one_mul] <;> ring

lemma ellipticInvRoot_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) (θ : ℝ) :
    HasDerivAt (fun w => 1 / Complex.sqrt (ellipticRadicand w θ))
      (-((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) σ := by
  have hn := complexSqrt_ne_zero (ellipticRadicand_ne_zero hσ θ)
  have h := (ellipticRoot_hasDerivAt hσ θ).inv hn
  convert! h using 1
  · funext w; simp only [one_div, Pi.inv_apply]
  · field_simp <;> ring

lemma ellipticRoot_joint_continuousOn :
    ContinuousOn (fun p : ℂ × ℝ => Complex.sqrt (ellipticRadicand p.1 p.2))
      (Complex.slitPlane ×ˢ (Set.univ : Set ℝ)) := by
  apply Complex.continuousOn_sqrt.comp
  · unfold ellipticRadicand
    fun_prop
  · intro p hp
    exact ellipticRadicand_mem_slitPlane hp.1 p.2

lemma complexJplus_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    HasDerivAt complexJplus
      ((2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
        (cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand σ θ))) σ := by
  have hc := ellipticRoot_joint_continuousOn.mono
    (Set.prod_mono Subset.rfl (subset_univ (Icc 0 (π / 2))))
  have hd : ContinuousOn
      (fun p : ℂ × ℝ => (cos p.2 : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand p.1 p.2)))
      (Complex.slitPlane ×ˢ Icc 0 (π / 2)) := by
    apply ContinuousOn.div
    · fun_prop
    · exact hc.const_mul 2
    · intro p hp
      exact mul_ne_zero (by norm_num) (complexSqrt_ne_zero (ellipticRadicand_ne_zero hp.1 p.2))
  have h := hasDerivAt_intervalIntegral_on_open
    (F := fun w θ => Complex.sqrt (ellipticRadicand w θ))
    (D := fun w θ => (cos θ : ℂ) ^ 2 / (2 * Complex.sqrt (ellipticRadicand w θ)))
    (a := 0) (b := π / 2) Complex.isOpen_slitPlane hσ (by positivity)
    hc hd (fun w hw θ _ => ellipticRoot_hasDerivAt hw θ)
  exact h.const_mul (2 / (π : ℂ))

lemma complexJminus_hasDerivAt {σ : ℂ} (hσ : σ ∈ Complex.slitPlane) :
    HasDerivAt complexJminus
      ((2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
        -((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand σ θ) ^ 3)) σ := by
  have hc := ellipticRoot_joint_continuousOn.mono
    (Set.prod_mono Subset.rfl (subset_univ (Icc 0 (π / 2))))
  have hn (p : ℂ × ℝ) (hp : p ∈ Complex.slitPlane ×ˢ Icc 0 (π / 2)) :=
    complexSqrt_ne_zero (ellipticRadicand_ne_zero hp.1 p.2)
  have hci : ContinuousOn (fun p : ℂ × ℝ => 1 / Complex.sqrt (ellipticRadicand p.1 p.2))
      (Complex.slitPlane ×ˢ Icc 0 (π / 2)) := continuousOn_const.div hc hn
  have hd : ContinuousOn
      (fun p : ℂ × ℝ => -((cos p.2 : ℂ) ^ 2) /
        (2 * Complex.sqrt (ellipticRadicand p.1 p.2) ^ 3))
      (Complex.slitPlane ×ˢ Icc 0 (π / 2)) := by
    apply ContinuousOn.div
    · fun_prop
    · exact (hc.pow 3).const_mul 2
    · intro p hp
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ (hn p hp))
  have h := hasDerivAt_intervalIntegral_on_open
    (F := fun w θ => 1 / Complex.sqrt (ellipticRadicand w θ))
    (D := fun w θ => -((cos θ : ℂ) ^ 2) / (2 * Complex.sqrt (ellipticRadicand w θ) ^ 3))
    (a := 0) (b := π / 2) Complex.isOpen_slitPlane hσ (by positivity)
    hci hd (fun w hw θ _ => ellipticInvRoot_hasDerivAt hw θ)
  exact h.const_mul (2 / (π : ℂ))

end CriticalFK.F03
