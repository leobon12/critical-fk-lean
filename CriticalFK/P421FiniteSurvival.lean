import CriticalFK.P421PathLaw
import CriticalFK.P421CauchyVector

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421
open S08

/-- Uniform in the macroscopic time after a threshold depending on the fixed
survival allowance. The threshold comes after that allowance is fixed. -/
theorem scaledPathLaw_survival {q : ℤ → ℝ} (hq : P33.LogTail q)
    {l θ U : ℝ} {S : ℝ≥0} (hl : 0 < l) (hl1 : l < 1/2)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hU : 0 < U) (hS : 0 < S) (t : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b : Finset (Fin 2)) (σ u : ℝ),
      (σ = 1 ∨ σ = -1) → 0 < u → u ≤ U →
      ∃ T₀ : ℝ, clockThreshold ≤ T₀ ∧ ∀ T, T₀ ≤ T →
        (∫⁻ x, survivalWeight b σ S t u θ 0 x ∂scaledPathLaw q T) ≤
          ENNReal.ofReal (C*u^(l*b.card)) := by
  let α := (θ+1)/2
  have hα : θ < α := by dsimp [α]; linarith
  have hα0 : 0 < α := hθ.trans hα
  have hα1 : α < 1 := by dsimp [α]; linarith
  obtain ⟨M,hM,B,hB,HM⟩ := scaledPathLaw_moment hq hα0 hα1 t
  obtain ⟨K,hK,HK⟩ := cauchy_vector_moment hl hl1 hθ hθ1
    (show 0 < 2*U by positivity) (show 0 < S/2 by positivity) (t+1)
  let C := K*(2:ℝ)^(2*l)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun b σ u hσ hu huU => ?_⟩
  by_contra! hbad
  have hex (n : ℕ) := hbad (max B (n:ℝ)) (hB.trans (le_max_left _ _))
  choose T hT hfail using hex
  have hTB n : B ≤ T n := (le_max_left _ _).trans (hT n)
  have hTc n : clockThreshold ≤ T n := hB.trans (hTB n)
  have hlim : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right B (n:ℝ)).trans (hT n)) tendsto_natCast_atTop_atTop
  letI := P162.rawLimit_probability (0 : ℝ × ℝ)
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hweight := weak_survivalWeight_upper (fun n => scaledPathLaw_probability hq (T n))
    (scaledPathLaw_weak hq hTc hlim) (show S/2 < S by exact half_lt_self hS)
    hu hθ.le hα hM (fun n => HM (T n) (hTB n)) b hσabs
    (show 0 < u^(l*b.card) by positivity)
  obtain ⟨n,hn⟩ := hweight.exists
  have hk := HK (2*u) (by positivity) (by linarith) b σ hσ
  have hcard : (b.card : ℝ) ≤ 2 := by
    exact_mod_cast (show b.card ≤ 2 from (Finset.card_le_card (Finset.subset_univ b)).trans (by decide))
  have hp : (2:ℝ)^(l*b.card) ≤ (2:ℝ)^(2*l) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hupper : (∫⁻ x, survivalWeight b σ S t u θ 0 x ∂scaledPathLaw q (T n)) ≤
      ENNReal.ofReal (C*u^(l*b.card)) := by
    refine hn.trans ((add_le_add hk le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hu.le]
    have hm := mul_le_mul_of_nonneg_left hp hK.le
    have hm' := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hu.le (l*b.card))
    dsimp [C]
    nlinarith
  exact not_le.mpr (hfail n) hupper

end CriticalFK.P421
