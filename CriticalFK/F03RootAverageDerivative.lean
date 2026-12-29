import CriticalFK.F03ParameterFIntegral
import CriticalFK.F03RealElliptic

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def cutLinear (θ : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  cos θ ^ 2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
    sin θ ^ 2 • ContinuousLinearMap.snd ℝ ℝ ℝ

lemma cutLinear_apply (θ : ℝ) (p : ℝ × ℝ) :
    cutLinear θ p = p.1 * cos θ ^ 2 + p.2 * sin θ ^ 2 := by
  change cos θ ^ 2 * p.1 + sin θ ^ 2 * p.2 = _
  ring

lemma cutLinear_continuous : Continuous cutLinear := by unfold cutLinear; fun_prop

lemma arcSqrt_pair_positive {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) (θ : ℝ) :
    0 < arcSqrt p.1 p.2 θ := sqrt_pos.mpr (cutParam_pos hp.1 hp.2 θ)

lemma arcSqrt_pair_hasFDerivAt {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioi 0) (θ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => arcSqrt p.1 p.2 θ)
      ((1 / (2 * arcSqrt p.1 p.2 θ)) • cutLinear θ) p := by
  have hn : cutLinear θ p ≠ 0 := by
    rw [cutLinear_apply]
    exact (cutParam_pos hp.1 hp.2 θ).ne'
  have h := (Real.hasDerivAt_sqrt hn).comp_hasFDerivAt p (cutLinear θ).hasFDerivAt
  simpa only [Function.comp_def, cutLinear_apply, arcSqrt] using h

def rootAverage (G : ℝ → ℝ) (A B : ℝ) : ℝ := angleAverage (fun θ => G (arcSqrt A B θ))

/-- Differentiation of any smooth function of the arcsine square root along a differentiable cut. -/
lemma rootAverage_hasDerivAt {G G' : ℝ → ℝ}
    (hG : ContinuousOn G (Ioi 0)) (hG' : ContinuousOn G' (Ioi 0))
    (hder : ∀ x, 0 < x → HasDerivAt G (G' x) x)
    {A B : ℝ → ℝ} {c a b : ℝ} (hA : 0 < A c) (hB : 0 < B c)
    (ha : HasDerivAt A a c) (hb : HasDerivAt B b c) :
    HasDerivAt (fun q => rootAverage G (A q) (B q))
      (angleAverage (fun θ => G' (arcSqrt (A c) (B c) θ) *
        (a * cos θ ^ 2 + b * sin θ ^ 2) / (2 * arcSqrt (A c) (B c) θ))) c := by
  let U : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  let D := fun (p : ℝ × ℝ) θ =>
    (G' (arcSqrt p.1 p.2 θ) / (2 * arcSqrt p.1 p.2 θ)) • cutLinear θ
  have hroot : Continuous (fun p : (ℝ × ℝ) × ℝ => arcSqrt p.1.1 p.1.2 p.2) := by
    unfold arcSqrt
    fun_prop
  have hpos (p : (ℝ × ℝ) × ℝ) (hp : p ∈ U ×ˢ Icc 0 (π / 2)) :
      arcSqrt p.1.1 p.1.2 p.2 ∈ Ioi 0 := arcSqrt_pair_positive hp.1 p.2
  have hFc : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => G (arcSqrt p.1.1 p.1.2 p.2))
      (U ×ˢ Icc 0 (π / 2)) := hG.comp hroot.continuousOn hpos
  have hDc : ContinuousOn (Function.uncurry D) (U ×ˢ Icc 0 (π / 2)) := by
    exact ((hG'.comp hroot.continuousOn hpos).div (hroot.const_mul 2).continuousOn
      (fun p hp => mul_ne_zero (by norm_num) (hpos p hp).ne')).smul
      (cutLinear_continuous.comp continuous_snd).continuousOn
  have hfd := hasFDerivAt_intervalIntegral_on_open
    (F := fun (p : ℝ × ℝ) θ => G (arcSqrt p.1 p.2 θ)) (D := D)
    (isOpen_Ioi.prod isOpen_Ioi) (show (A c, B c) ∈ U from ⟨hA, hB⟩)
    (by positivity : (0 : ℝ) ≤ π / 2) hFc hDc (fun p hp θ _ => by
      have h := (hder _ (arcSqrt_pair_positive hp θ)).comp_hasFDerivAt p
        (arcSqrt_pair_hasFDerivAt hp θ)
      convert! h using 1
      dsimp [D]
      rw [smul_smul]
      congr 1
      ring)
  have hDc' : Continuous (D (A c, B c)) := by
    exact ((hG'.comp_continuous (arcSqrt_continuous _ _)
      (fun θ => arcSqrt_pair_positive (p := (A c, B c)) ⟨hA, hB⟩ θ)).div
      ((arcSqrt_continuous _ _).const_mul 2)
      (fun θ => mul_ne_zero (by norm_num) (arcSqrt_pair_positive (p := (A c, B c)) ⟨hA, hB⟩ θ).ne')).smul
      cutLinear_continuous
  have hd := (hfd.comp_hasDerivAt c (ha.prodMk hb)).const_mul (2 / π)
  rw [ContinuousLinearMap.intervalIntegral_apply (hDc'.intervalIntegrable _ _)] at hd
  convert! hd using 1
  unfold angleAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp [D]
  rw [ContinuousLinearMap.smul_apply, cutLinear_apply, smul_eq_mul]
  ring

end CriticalFK.F03
