import CriticalFK.P209Length
import CriticalFK.P209Ball
import IGBlueprint.QuotientField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! P209: a countable family of tests of mass one, sums of small bumps with rational data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal
namespace CriticalFK.P209

/-- The bump at `w` of outer radius `ρ` (zero for `ρ ≤ 0`). -/
def bt (w : ℂ) (ρ : ℝ) : PlaneTest :=
  if h : 0 < ρ then
    let f : ContDiffBump w := ⟨ρ / 2, ρ, by positivity, by linarith⟩
    ⟨f, f.contDiff, f.hasCompactSupport, subset_univ _⟩
  else 0

theorem bt_eq {w : ℂ} {ρ : ℝ} (h : 0 < ρ) :
    (bt w ρ : ℂ → ℝ) = (⟨ρ / 2, ρ, by positivity, by linarith⟩ : ContDiffBump w) := by
  unfold bt; rw [dif_pos h]; rfl

theorem bt_nonneg (w : ℂ) (ρ : ℝ) (z : ℂ) : 0 ≤ bt w ρ z := by
  by_cases h : 0 < ρ
  · rw [bt_eq h]; exact ContDiffBump.nonneg _
  · unfold bt; rw [dif_neg h]; exact le_rfl

theorem bt_le {w : ℂ} {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : bt w ρ z ≤ (ball w ρ).indicator 1 z := by
  by_cases hz : z ∈ ball w ρ
  · rw [indicator_of_mem hz, bt_eq h]; exact ContDiffBump.le_one _
  · rw [indicator_of_notMem hz, bt_eq h, ContDiffBump.zero_of_le_dist]
    simpa [mem_ball] using hz

theorem tsupport_bt {w : ℂ} {ρ : ℝ} (h : 0 < ρ) : tsupport (bt w ρ : ℂ → ℝ) = closedBall w ρ := by
  rw [bt_eq h]; exact ContDiffBump.tsupport_eq _

theorem test_integrable (φ : PlaneTest) : Integrable fun z => φ z :=
  φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport

theorem mass_bt {w : ℂ} {ρ : ℝ} (h : 0 < ρ) : ρ ^ 2 / 2 ≤ mass (bt w ρ) := by
  have h1 : ∫ z, (closedBall w (ρ / 2)).indicator (1 : ℂ → ℝ) z ≤ ∫ z, bt w ρ z := by
    refine integral_mono ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (test_integrable _) fun z => ?_
    by_cases hz : z ∈ closedBall w (ρ / 2)
    · rw [indicator_of_mem hz, bt_eq h, ContDiffBump.one_of_mem_closedBall _ hz]; exact le_rfl
    · rw [indicator_of_notMem hz]; exact bt_nonneg _ _ _
  refine le_trans ?_ h1
  rw [integral_indicator_one measurableSet_closedBall, Measure.real, Complex.volume_closedBall]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, NNReal.coe_real_pi]
  rw [ENNReal.toReal_ofReal (by positivity)]
  nlinarith [Real.pi_gt_three, sq_nonneg ρ]

/-- Rational data of a bump: centre, radius, height. -/
abbrev BumpData := (ℚ × ℚ) × ℚ × ℚ
def BumpData.w (p : BumpData) : ℂ := ⟨p.1.1, p.1.2⟩
def BumpData.ρ (p : BumpData) : ℝ := p.2.1
def BumpData.c (p : BumpData) : ℝ := p.2.2

def rawSum (l : List BumpData) : PlaneTest := (l.map fun p => p.c • bt p.w p.ρ).sum

/-- The countable family. -/
def fam (l : List BumpData) : PlaneTest := (mass (rawSum l))⁻¹ • rawSum l

theorem smul_coe (c : ℝ) (φ : PlaneTest) (z : ℂ) : (c • φ) z = c * φ z := rfl
theorem add_coe (φ ψ : PlaneTest) (z : ℂ) : (φ + ψ) z = φ z + ψ z := rfl

theorem mass_smul (c : ℝ) (φ : PlaneTest) : mass (c • φ) = c * mass φ := by
  unfold mass; simp only [smul_coe]; exact integral_const_mul _ _

theorem mass_add (φ ψ : PlaneTest) : mass (φ + ψ) = mass φ + mass ψ := by
  unfold mass; simp only [add_coe]; exact integral_add (test_integrable _) (test_integrable _)

theorem mass_fam {l : List BumpData} (h : 0 < mass (rawSum l)) : mass (fam l) = 1 := by
  rw [fam, mass_smul, inv_mul_cancel₀ h.ne']

theorem rawSum_toList {ι : Type} (F : Finset ι) (g : ι → BumpData) :
    rawSum (F.toList.map g) = ∑ i ∈ F, (g i).c • bt (g i).w (g i).ρ := by
  unfold rawSum
  rw [List.map_map]
  exact Finset.sum_map_toList F _

theorem sum_toList_apply {ι : Type} (F : Finset ι) (g : ι → BumpData) (z : ℂ) :
    rawSum (F.toList.map g) z = ∑ i ∈ F, (g i).c * bt (g i).w (g i).ρ z := by
  classical
  rw [rawSum_toList]
  induction F using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_coe, smul_coe, ih]

theorem mass_sum {ι : Type} (F : Finset ι) (g : ι → BumpData) :
    mass (rawSum (F.toList.map g)) = ∑ i ∈ F, (g i).c * mass (bt (g i).w (g i).ρ) := by
  unfold mass
  simp only [sum_toList_apply]
  rw [integral_finset_sum _ fun i _ => (test_integrable _).const_mul _]
  simp only [integral_const_mul]

theorem exists_rat_near (w : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ × ℚ, ‖(⟨q.1, q.2⟩ : ℂ) - w‖ < ε := by
  obtain ⟨x, hx1, hx2⟩ := exists_rat_btwn (show w.re < w.re + ε / 2 by linarith)
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show w.im < w.im + ε / 2 by linarith)
  refine ⟨(x, y), (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_⟩
  rw [Complex.sub_re, Complex.sub_im, abs_of_pos (by simpa using hx1), abs_of_pos (by simpa using hy1)]
  show (x : ℝ) - w.re + ((y : ℝ) - w.im) < ε
  linarith

end CriticalFK.P209
