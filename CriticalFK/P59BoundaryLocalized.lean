import CriticalFK.P59BoundaryAdditive
import CriticalFK.P59Approximation
import CriticalFK.P59Completeness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P59.Boundary
open S32

lemma weight_nonneg {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) : 0 ≤ weight δ R := by
  unfold S32.weight S31.weight
  split_ifs with he
  · positivity
  · apply div_nonneg _ hδ
    have hh : Real.exp (-2 * δ * R) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith

lemma badMass_nonneg {U : Window} {K : Set ℝ} {f : C(ℝ, ℝ)}
    (hf : NonnegTest K f) (b t₀ n δ T : ℝ) (hT : t₀ ≤ T) (hδ : 0 ≤ δ)
    (h : Fld U) : 0 ≤ mass f (badDensity b t₀ n δ T) h := by
  apply integral_nonneg
  intro x
  dsimp only [S32.badDensity, S32.Kernel.badDensity]
  split_ifs with hh
  · have hd := hh.1 T ⟨hT, le_rfl⟩
    exact mul_nonneg (hf.2 x) (mul_nonneg (Real.exp_pos _).le (weight_nonneg hδ hd.le))
  · simp

lemma rpow_error_tendsto (C : ℝ) :
    Tendsto (fun n : ℝ => C * n ^ (-1 / 8 : ℝ)) atTop (𝓝 0) := by
  simpa only [neg_div, zero_mul, mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).const_mul C

lemma abs_difference_decomposed {x y g g' b b' : ℝ}
    (hx : x = g + b) (hy : y = g' + b') (hb : 0 ≤ b) (hb' : 0 ≤ b') :
    |x - y| ≤ |g - g'| + (b + b') := by
  have he : x - y = (g - g') + (b - b') := by rw [hx, hy]; ring
  have hbb : |b - b'| ≤ b + b' := abs_le.2 ⟨by linarith, by linarith⟩
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add_right hbb _)

/-- On a fixed ceiling, the weighted masses are Cauchy along the full joint
filter. The bad part is sent to zero by increasing n with b fixed. -/
lemma localized_joint_cauchy (hA : S32.C0_Masses) (hC : S32.C4_L2Cauchy)
    (hD : S32.D2_BadMass) {z : ℝ} {r : ℝ} {K : Set ℝ} {t₀ b : ℝ}
    (ha : Admissible z r K t₀) (hb : 0 < b) (f : C(ℝ, ℝ)) (hf : NonnegTest K f) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (ceiling K t₀ b).indicator
        (fun h => yMass b p.1.1 p.1.2 f h - yMass b p.2.1 p.2.2 f h))
      (criticalFilter ×ˢ criticalFilter) (fun _ => 0) := by
  letI := diskLaw_probability z r
  obtain ⟨M, hM, hfM⟩ := test_bound ha.2.1 hf
  obtain ⟨ε, hε, hgood⟩ := hC z r K t₀ ha b hb
  obtain ⟨C, hCpos, hbad⟩ := hD z r K t₀ ha b hb
  apply inMeasure_of_L2_L1_approx (2 * t₀ + 2)
    (a := fun n => 2 * C * M * n ^ (-1 / 8 : ℝ))
    (b := fun n => 4 * M ^ 2 * ε n) (rpow_error_tendsto _)
    (by simpa using hε.const_mul (4 * M ^ 2))
  intro n hn
  have hnt : t₀ ≤ n := by linarith [ha.2.2.2.1]
  have hn0 : 0 ≤ n := by linarith [ha.2.2.2.1]
  let G := fun p : (ℝ × ℝ) × (ℝ × ℝ) => fun h : Fld (S01.diskWindow z r) =>
    mass (U := S01.diskWindow z r) f (goodDensity b n p.1.1 p.1.2) h - mass (U := S01.diskWindow z r) f (goodDensity b n p.2.1 p.2.2) h
  let Z := fun p : (ℝ × ℝ) × (ℝ × ℝ) => fun h : Fld (S01.diskWindow z r) =>
    mass (U := S01.diskWindow z r) f (badDensity b t₀ n p.1.1 p.1.2) h + mass (U := S01.diskWindow z r) f (badDensity b t₀ n p.2.1 p.2.2) h
  refine ⟨G, Z, ?_, (hgood n hn).2 f hf M hM hfM |>.2.1⟩
  filter_upwards [(critical_eventually (2 * n)).prod_mk (critical_eventually (2 * n))] with p hp
  have ht1 : t₀ ≤ p.1.2 := hnt.trans (by linarith [hp.1.2])
  have ht2 : t₀ ≤ p.2.2 := hnt.trans (by linarith [hp.2.2])
  have hn1 : n ≤ p.1.2 := by linarith [hp.1.2]
  have hn2 : n ≤ p.2.2 := by linarith [hp.2.2]
  have hnn1 := badMass_nonneg (U := S01.diskWindow z r) hf b t₀ n p.1.1 p.1.2 ht1 hp.1.1.1
  have hnn2 := badMass_nonneg (U := S01.diskWindow z r) hf b t₀ n p.2.1 p.2.2 ht2 hp.2.1.1
  have hi1 := (((hA z r K t₀ ha b hb).2 n hnt p.1.2 hn1 p.1.1 hp.1.1).2 f hf
    (badDensity b t₀ n p.1.1 p.1.2) (by simp)).2.2
  have hi2 := (((hA z r K t₀ ha b hb).2 n hnt p.2.2 hn2 p.2.1 hp.2.1).2 f hf
    (badDensity b t₀ n p.2.1 p.2.2) (by simp)).2.2
  have hg1 := ((hgood n hn).2 f hf M hM hfM).1 (some p.1.1)
    (by intro δ he; cases he; exact hp.1.1) p.1.2 hp.1.2
  have hg2 := ((hgood n hn).2 f hf M hM hfM).1 (some p.2.1)
    (by intro δ he; cases he; exact hp.2.1) p.2.2 hp.2.2
  have hb1 := hbad n hn p.1.2 hp.1.2 p.1.1 hp.1.1 f hf M hM hfM
  have hb2 := hbad n hn p.2.2 hp.2.2 p.2.1 hp.2.1 f hf M hM hfM
  refine ⟨ae_of_all _ fun h => add_nonneg (hnn1 h) (hnn2 h), hi1.add hi2,
    (hg1.sub hg2).integrable_sq, ?_, ?_⟩
  · filter_upwards [hb1.1, hb2.1] with h hh1 hh2
    by_cases hh : h ∈ ceiling K t₀ b
    · rw [indicator_of_mem hh]
      exact abs_difference_decomposed (hh1 hh).1 (hh2 hh).1 (hnn1 h) (hnn2 h)
    · rw [indicator_of_notMem hh, abs_zero]
      exact add_nonneg (abs_nonneg _) (add_nonneg (hnn1 h) (hnn2 h))
  · dsimp only [Z]
    rw [integral_add hi1 hi2]
    linarith [hb1.2.2.1, hb2.2.2.1]

end CriticalFK.P59.Boundary
