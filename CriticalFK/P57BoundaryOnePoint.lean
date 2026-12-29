import CriticalFK.P57BoundaryInitialMoment
import CriticalFK.P57BoundaryHarmonicBounds

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

lemma cond_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {X : Ω → ℝ} (mX : Measurable X) {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnT : n ≤ T) {k : Option ℝ} (hk : KindOK k) :
    Integrable (fun ω => cond b n k T (X ω)) P := by
  have hi := raw_integrable hb hT hnT hk (P.prod brownLaw)
    (((mX.comp measurable_fst).prodMk measurable_snd).aemeasurable)
  apply hi.integral_prod_left.congr
  exact Filter.Eventually.of_forall fun ω => raw_integral hnT b k (X ω)

lemma density_moment (hA : S31.A2_BrownianSplitting)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {x : ℝ} (hx : x ∈ K) :
    (∫ h, density b n k T h x ∂S01.diskLaw z r) =
      ∫ h, cond b n k T (circle h x n) ∂S01.diskLaw z r := by
  simpa only [one_mul] using conditional_kind hA ha hb hn hT hk hx
    (F := fun _ => 1) measurable_const (by intro; norm_num)

def momentConstant (b r : ℝ) : ℝ :=
  (4 + 4 * Real.sqrt (2 / Real.pi)) * Real.exp (b + 2 + 4 * r)

lemma momentConstant_pos (b r : ℝ) : 0 < momentConstant b r := by
  unfold momentConstant
  positivity

lemma conditional_moment (hG : S31.A1_ExactCovariance) (hA : S31.A2_BrownianSplitting)
    (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic) (hS : S31.B4_Survival)
    {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ : ℝ} (ha : Admissible z r K t₀)
    {b n T : ℝ} (hb : 0 ≤ b) (hn : t₀ ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) {x : ℝ} (hx : x ∈ K) :
    (∫ h, cond b n k T (circle h x n) ∂S01.diskLaw z r) ≤
      momentConstant b r * Real.sqrt n := by
  haveI := probability_of_splitting hA ha hx
  have hn1 : 1 ≤ n := ha.2.2.2.1.trans hn
  have hnpos : 0 < n := by linarith
  have hi := cond_integrable (S01.diskLaw z r) (measurable_circle x n) hb
    (hnpos.le.trans hT) hT hk
  have hepos := Real.exp_pos (b + 2 + 4 * r)
  have hs := Real.sqrt_nonneg (2 / Real.pi)
  have hsn := Real.sqrt_nonneg n
  cases k with
  | some δ =>
    have hδ := hk δ rfl
    have hm := initialWeight_moment hG ha hb hn hδ hx
    have hh := integral_mono hi hm.1 (fun h => (phi_harmonic_bound hM hH hnpos hT hδ _).2)
    exact hh.trans (hm.2.trans (mul_le_mul_of_nonneg_right
      (by dsimp [momentConstant]; nlinarith) hsn))
  | none =>
    by_cases hlong : 2 * n ≤ T
    · have hm := initialWeight_moment hG ha hb hn (show (0 : ℝ) ∈ Icc 0 gapMax by constructor <;> positivity) hx
      have hh := integral_mono hi (hm.1.const_mul (Real.sqrt (2 / Real.pi)))
        (fun h => by
          change phiSH b n T (circle h x n) ≤ _
          simpa only [initialWeight, sub_zero] using
            phiSH_harmonic_bound hS (b := b) hnpos hlong (circle h x n))
      rw [integral_const_mul] at hh
      have hh' := mul_le_mul_of_nonneg_left hm.2 hs
      dsimp [momentConstant]
      nlinarith [mul_nonneg hsn hepos.le, mul_nonneg hsn (mul_nonneg hs hepos.le)]
    · have hm := circle_exp_shift hG ha hn hx criticalExponent (criticalExponent ^ 2 * n / 2)
      have hh := integral_mono hi (hm.1.const_mul (Real.sqrt T))
        (fun h => phiSH_short_bound (circle h x n))
      rw [integral_const_mul, hm.2] at hh
      have hr : Real.sqrt T ≤ 2 * Real.sqrt n := by
        have hh := Real.sqrt_le_sqrt (show T ≤ 4 * n by linarith)
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
        norm_num at hh
        exact hh
      have hg := regular_upper ha hx
      have he : Real.exp (criticalExponent ^ 2 * (n + diskRegular z r x x) / 2 - criticalExponent ^ 2 * n / 2) ≤
          Real.exp (b + 2 + 4 * r) := Real.exp_le_exp.mpr (by rw [criticalExponent_sq]; nlinarith [ha.1])
      have hbound := mul_le_mul hr he (Real.exp_pos _).le (by positivity)
      dsimp [momentConstant]
      nlinarith [mul_nonneg hsn hepos.le, mul_nonneg hsn (mul_nonneg hs hepos.le)]

theorem C2_OnePoint_of (hG : CriticalFK.S31.A1_ExactCovariance)
    (hA : CriticalFK.S31.A2_BrownianSplitting) (hM : CriticalFK.S31.B0_Measurability)
    (hH : CriticalFK.S31.B1_Harmonic) (hS : CriticalFK.S31.B4_Survival) :
    CriticalFK.S32.C2_OnePoint := by
  intro z r K t₀ ha b hb
  let C := 12 * Real.exp (criticalExponent * b) + momentConstant b r
  have hC : 12 * Real.exp (criticalExponent * b) ≤ C := by dsimp [C]; linarith [momentConstant_pos b r]
  have hCM : momentConstant b r ≤ C := by dsimp [C]; linarith [Real.exp_pos (criticalExponent * b)]
  refine ⟨C, by dsimp [C]; linarith [momentConstant_pos b r, Real.exp_pos (criticalExponent * b)], ?_⟩
  intro n hn T hT δ hδ x hx
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  have hnT : n ≤ T := by linarith
  have hT0 : 0 ≤ T := hn0.trans hnT
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hw := goodDensity_bounds hb.le hT0 hnT hδ h x
    have hs := goodSHDensity_bounds hb.le hT0 hnT h x
    refine ⟨hw.1, hw.2.trans ?_, hs.1, hs.2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le
    · gcongr
  · rw [show goodDensity b n δ T = density b n (some δ) T from rfl,
      density_moment hA ha hb.le hn hnT (fun d hd => by cases hd; exact hδ) hx]
    exact (conditional_moment hG hA hM hH hS ha hb.le hn hnT
      (fun d hd => by cases hd; exact hδ) hx).trans
        (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _))
  · rw [show goodSHDensity b n T = density b n none T from rfl,
      density_moment hA ha hb.le hn hnT (fun d hd => by cases hd) hx]
    exact (conditional_moment hG hA hM hH hS ha hb.le hn hnT (fun d hd => by cases hd) hx).trans
      (mul_le_mul_of_nonneg_right hCM (Real.sqrt_nonneg _))

end CriticalFK.P57.Boundary
