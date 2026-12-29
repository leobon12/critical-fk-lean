import CriticalFK.P170Clock
import CriticalFK.P170Chart
import MoT.Pf.S02_Dynkin

/-! P170: the image of planar Brownian motion under a conformal map, up to the exit from a
relatively compact open set, is a time changed planar Brownian motion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P170

/-- Integration by parts for the exponential clock. -/
theorem clock_parts {f g q : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hq : Continuous q) {s : ℝ}
    (hs : 0 ≤ s) (h : ∀ r ∈ Icc 0 s, g r = q r * f r) :
    Real.exp (-∫ r in (0 : ℝ)..s, q r) * (f s - ∫ r in (0 : ℝ)..s, g r) +
      ∫ r in (0 : ℝ)..s, q r * Real.exp (-∫ x in (0 : ℝ)..r, q x) * (f r - ∫ x in (0 : ℝ)..r, g x) =
      Real.exp (-∫ r in (0 : ℝ)..s, q r) * f s := by
  have hI (r : ℝ) : HasDerivAt (fun y => ∫ x in (0 : ℝ)..y, g x) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hV (r : ℝ) : HasDerivAt (fun y => Real.exp (-∫ x in (0 : ℝ)..y, q x))
      (Real.exp (-∫ x in (0 : ℝ)..r, q x) * -q r) r :=
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).neg.exp
  have cI : Continuous fun y => ∫ x in (0 : ℝ)..y, g x :=
    intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0
  have cV : Continuous fun y => Real.exp (-∫ x in (0 : ℝ)..y, q x) :=
    Real.continuous_exp.comp (intervalIntegral.continuous_primitive (fun _ _ => hq.intervalIntegrable _ _) 0).neg
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
    (fun r _ => (hV r).mul (hI r))
    ((((cV.mul hq.neg).mul cI).add (cV.mul hg)).intervalIntegrable _ _)
  simp only [Pi.mul_apply, intervalIntegral.integral_same, mul_zero, sub_zero] at h1
  have h2 : ∫ r in (0 : ℝ)..s, q r * Real.exp (-∫ x in (0 : ℝ)..r, q x) * (f r - ∫ x in (0 : ℝ)..r, g x) =
      ∫ r in (0 : ℝ)..s, (Real.exp (-∫ x in (0 : ℝ)..r, q x) * -q r * (∫ x in (0 : ℝ)..r, g x) +
        Real.exp (-∫ x in (0 : ℝ)..r, q x) * g r) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hs] at hr
    rw [h r hr]; ring
  rw [h2, h1]; ring

theorem along_le {e : ℂ} (he : ‖e‖ = 1) (w : ℂ) : |along e w| ≤ ‖w‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, he, one_mul]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {B : ℝ≥0 → Ω → ℂ} {z : ℂ} {V D : Set ℂ} {φ Φ : ℂ → ℂ} {ρ : ℂ → ℝ} {c C : ℝ}

/-- The exit time, cut at `T`. -/
def exitCut (V : Set ℂ) (B : ℝ≥0 → Ω → ℂ) (T : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  (min (exitTime V (B · ω)) (T : ℝ≥0∞)).toNNReal

theorem coe_exitCut (T : ℝ≥0) (ω : Ω) :
    ((exitCut V B T ω : ℝ≥0) : ℝ≥0∞) = min (exitTime V (B · ω)) (T : ℝ≥0∞) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))

theorem exitCut_le (T : ℝ≥0) (ω : Ω) : exitCut V B T ω ≤ T := by
  rw [← ENNReal.coe_le_coe, coe_exitCut]; exact min_le_right _ _

theorem exitCut_stop (hB : IsPlanarBrownian 𝓕 B P) (hV : IsOpen V) (T : ℝ≥0) :
    IsStoppingTime 𝓕 fun ω => (exitCut V B T ω : WithTop ℝ≥0) := by
  have h : (fun ω => (exitCut V B T ω : WithTop ℝ≥0)) = fun ω => min (exitTime V (B · ω)) (T : ℝ≥0∞) :=
    funext fun ω => coe_exitCut T ω
  rw [h]
  exact (isStoppingTime_exitTime hB.measurable hB.continuous hV).min_const T

theorem exitCut_mem (hB : IsPlanarBrownian 𝓕 B P) (hV : IsOpen V) (hz : ∀ ω, B 0 ω = z) (hzV : z ∈ V)
    {T : ℝ≥0} {ω : Ω} {r : ℝ≥0} (hr : r ≤ exitCut V B T ω) : B r ω ∈ closure V := by
  refine mem_closure_of_le_exitTime hV (hB.continuous ω) (by rw [hz ω]; exact hzV) ?_
  refine (ENNReal.coe_le_coe.2 hr).trans ?_
  rw [coe_exitCut]; exact min_le_left _ _

/-- A continuous adapted process, stopped, is adapted. -/
theorem stop_adapted {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : ℝ≥0 → Ω → E} (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hc : ∀ ω, Continuous (X · ω)) {S : Ω → ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0))
    (u : ℝ≥0) : Measurable[𝓕 u] fun ω => X (min u (S ω)) ω := by
  have h1 : StronglyAdapted 𝓕 X := fun t => (hX t).stronglyMeasurable
  have h2 := (h1.stoppedProcess hc hS u).measurable
  have h3 : stoppedProcess X (fun ω => (S ω : WithTop ℝ≥0)) u = fun ω => X (min u (S ω)) ω := by
    funext ω
    simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  rwa [h3] at h2

/-- The area clock `∫_0^t ρ(B)`. -/
def areaClock (ρ : ℂ → ℝ) (B : ℝ≥0 → Ω → ℂ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ r in (0 : ℝ)..t, ρ (B r.toNNReal ω)

theorem continuous_areaClock (hB : IsPlanarBrownian 𝓕 B P) (hρ : Continuous ρ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => areaClock ρ B t ω :=
  (intervalIntegral.continuous_primitive (fun _ _ => (hρ.comp ((hB.continuous ω).comp
    continuous_real_toNNReal)).intervalIntegrable _ _) 0).comp NNReal.continuous_coe

theorem measurable_areaClock (hB : IsPlanarBrownian 𝓕 B P) (hρ : Continuous ρ) (t : ℝ≥0) :
    Measurable[𝓕 t] (areaClock ρ B t) :=
  MoT.S04B1.measurable_integral_path (ρ := fun r ω => ρ (B r ω))
    (fun r hr => (hρ.measurable.comp (hB.measurable r)).mono (𝓕.mono hr) le_rfl)
    (fun ω => hρ.comp (hB.continuous ω)) 0 zero_le

/-- **The stopped exponential martingale.** -/
theorem martingale_expForm (hB : IsPlanarBrownian 𝓕 B P) (hz : ∀ ω, B 0 ω = z) (hV : IsOpen V)
    (hVb : Bornology.IsBounded V) (hzV : z ∈ V) (hD : IsOpen D) (hVD : closure V ⊆ D)
    (hφ : DifferentiableOn ℂ φ D) (hρ : Continuous ρ) (hρc : ∀ w, 0 ≤ ρ w ∧ ρ w ≤ C)
    (hρφ : ∀ w ∈ closure V, ρ w = ‖deriv φ w‖ ^ 2) {e : ℂ} (he : ‖e‖ = 1) (ν : ℝ) (T : ℝ≥0) :
    Martingale (fun t ω => Real.exp (-(ν ^ 2 / 2 * areaClock ρ B (min t (exitCut V B T ω)) ω)) *
      expForm φ e ν (B (min t (exitCut V B T ω)) ω)) 𝓕 P := by
  have := hB.isProbabilityMeasure
  obtain ⟨F, hF, hFc, hF1, hF2⟩ := exists_test hD hφ hVb hVD he ν
  obtain ⟨K, Bd, hD3, hFb⟩ := exists_bounds_of_hasCompactSupport hF hFc
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hD3 0).1
  have hgc := PlanarBM.continuous_planarGen hF
  have hgb : ∀ y, |planarGen F y| ≤ K := fun y => (PlanarBM.abs_planarGen_le F y).trans (hD3 y).2.1
  have hM := hB.martingale_dynkin hF hD3 (Integrable.of_bound (hF.continuous.measurable.comp
    (hB.measurable' 0)).aestronglyMeasurable Bd (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]; exact hFb _))
  have hpath (ω : Ω) : Continuous fun r : ℝ => B r.toNNReal ω :=
    (hB.continuous ω).comp continuous_real_toNNReal
  let q : ℝ≥0 → Ω → ℝ := fun r ω => ν ^ 2 / 2 * ρ (B r ω)
  have hqc (ω : Ω) : Continuous (q · ω) := continuous_const.mul (hρ.comp (hB.continuous ω))
  have hMc (ω : Ω) : Continuous fun t : ℝ≥0 =>
      F (B t ω) - ∫ r in (0 : ℝ)..(t : ℝ), planarGen F (B r.toNNReal ω) :=
    (hF.continuous.comp (hB.continuous ω)).sub ((intervalIntegral.continuous_primitive
      (fun _ _ => (hgc.comp (hpath ω)).intervalIntegrable _ _) 0).comp NNReal.continuous_coe)
  have hN := martingale_clock (q := q) (L := ν ^ 2 / 2 * C) hM hMc (fun T => ⟨Bd + K * T, fun t ht ω => by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := (t : ℝ)) (C := K)
        (f := fun r => planarGen F (B r.toNNReal ω)) (fun r _ => by rw [Real.norm_eq_abs]; exact hgb _)
      rw [sub_zero, abs_of_nonneg t.coe_nonneg, Real.norm_eq_abs] at h1
      have h2 : K * t ≤ K * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 ht) hK0
      exact (abs_sub _ _).trans (add_le_add (hFb _) (h1.trans h2))⟩) hqc
    (fun t => measurable_const.mul (hρ.measurable.comp (hB.measurable t)))
    (fun t ω => mul_nonneg (by positivity) (hρc _).1)
    (fun t ω => mul_le_mul_of_nonneg_left (hρc _).2 (by positivity))
  have hNc (ω : Ω) : Continuous fun t : ℝ≥0 => clockV q t ω *
      (F (B t ω) - ∫ r in (0 : ℝ)..(t : ℝ), planarGen F (B r.toNNReal ω)) +
      ∫ r in (0 : ℝ)..t, q r.toNNReal ω * clockV q r.toNNReal ω * (F (B r.toNNReal ω) -
        ∫ x in (0 : ℝ)..(r.toNNReal : ℝ), planarGen F (B x.toNNReal ω)) := by
    refine ((continuous_clockV hqc ω).mul (hMc ω)).add ((intervalIntegral.continuous_primitive
      (fun _ _ => Continuous.intervalIntegrable ?_ _ _) 0).comp NNReal.continuous_coe)
    exact (((hqc ω).mul (continuous_clockV hqc ω)).mul (hMc ω)).comp continuous_real_toNNReal
  have hst := InteractingSLE.Martingale.stoppedProcess_of_rightContinuous hN (fun ω t => (hNc ω).continuousWithinAt)
    (exitCut_stop hB hV T)
  convert hst using 1
  funext t ω
  simp only [stoppedProcess, ← WithTop.coe_min, WithTop.untopA, WithTop.untopD_coe]
  set m := min t (exitCut V B T ω) with hm
  have hmem (r : ℝ) (hr : r ∈ Icc (0 : ℝ) m) : B r.toNNReal ω ∈ closure V :=
    exitCut_mem hB hV hz hzV ((Real.toNNReal_le_iff_le_coe.2 hr.2).trans (min_le_right _ _))
  have key := clock_parts (f := fun r => F (B r.toNNReal ω)) (g := fun r => planarGen F (B r.toNNReal ω))
    (q := fun r => q r.toNNReal ω) (hF.continuous.comp (hpath ω)) (hgc.comp (hpath ω))
    ((hqc ω).comp continuous_real_toNNReal) m.coe_nonneg (fun r hr => by
      dsimp only [q]
      rw [hF2 _ (hmem r hr), hρφ _ (hmem r hr)])
  simp only [Real.toNNReal_coe] at key
  have e1 : ∫ r in (0 : ℝ)..m, q r.toNNReal ω = ν ^ 2 / 2 * areaClock ρ B m ω := by
    rw [areaClock, ← intervalIntegral.integral_const_mul]
  have e2 : ∫ r in (0 : ℝ)..m, q r.toNNReal ω * clockV q r.toNNReal ω * (F (B r.toNNReal ω) -
        ∫ x in (0 : ℝ)..(r.toNNReal : ℝ), planarGen F (B x.toNNReal ω)) =
      ∫ r in (0 : ℝ)..m, q r.toNNReal ω * Real.exp (-∫ x in (0 : ℝ)..r, q x.toNNReal ω) *
        (F (B r.toNNReal ω) - ∫ x in (0 : ℝ)..r, planarGen F (B x.toNNReal ω)) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le m.coe_nonneg] at hr
    simp only [clockV, Real.coe_toNNReal _ hr.1]
  have h3 : F (B m ω) = expForm φ e ν (B m ω) := by
    have := hmem m ⟨m.coe_nonneg, le_rfl⟩
    rw [Real.toNNReal_coe] at this
    exact hF1 _ this
  rw [e2, ← h3, ← e1]
  exact key.symm

end CriticalFK.P170
