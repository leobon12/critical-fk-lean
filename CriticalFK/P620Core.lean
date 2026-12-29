import CriticalFK.S49Statements1
import CriticalFK.S49Statements3
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Quantities used to split the three E4 calculations into independent steps. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P620

def cutMoment (J : Measure (S49.Rec deletedPlane)) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in {r | (S49.mass 2 r.1.1.1).toReal ∈ Icc 1 (Real.exp 1)},
    ENNReal.ofReal (((S49.perim 2 r.core.1).toReal /
      Real.sqrt (S49.mass 2 r.1.1.1).toReal) ^ p) ∂J

def radialMoment (upper : Bool) (p T : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (Real.exp
    (-p * S08.radialExtreme upper 2 (T / p ^ 2) x.2.2.1 x.1))
    ∂S08.palmShapeInput S49.whole

def amplitude (t : ℝ) (x : S01.ShapeSample × S08.ChainShape) : ℝ :=
  S49.lateralLen t x * S08.totalCylinderArea 2 x.1 ^ (-(1 / 2 : ℝ))

def powerError (p T : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal |amplitude (T / p ^ 2) x ^ p - 1|
    ∂S08.palmShapeInput S49.whole

/-- The height/shape Campbell integral before removing the height variable. -/
def heightMoment (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in {z | (S49.mass 2 (S49.twoEndedAt z)).toReal ∈ Icc 1 (Real.exp 1)},
    ∫⁻ b : ℝ × S08.ChainShape,
      ENNReal.ofReal (((S49.perim 2 (chg 2 S49.pWin
        (S49.seamChart b.1 b.2) (S49.twoEndedAt z))).toReal /
        Real.sqrt (S49.mass 2 (S49.twoEndedAt z)).toReal) ^ p)
      ∂S08.chainCampbell S49.whole ∂S49.heightLaw

/-- The explicit triple integral furnished by the two marked area laws. -/
def densityMoment (C p : ℝ) : ℝ≥0∞ :=
  ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-5 : ℝ)) *
    ∫⁻ u in Ioi (0 : ℝ), ∫⁻ v in Ioi (0 : ℝ),
      (Icc (1 : ℝ) (Real.exp 1)).indicator
        (fun A => ENNReal.ofReal ((l / Real.sqrt A) ^ p)) (u + v) *
        (ENNReal.ofReal u * S04.areaDensity 1 l u) *
        (ENNReal.ofReal v * S04.areaDensity 1 l v)

def gammaMoment (C p : ℝ) : ℝ :=
  C / 2 * Real.Gamma (p / 2) ^ 3 / Real.Gamma p

theorem gamma_rescale (C : ℝ) {p : ℝ} (hp : 0 < p) :
    p ^ 2 * gammaMoment C p =
      4 * C * Real.Gamma (p / 2 + 1) ^ 3 / Real.Gamma (p + 1) := by
  rw [Real.Gamma_add_one (ne_of_gt (half_pos hp)), Real.Gamma_add_one hp.ne']
  unfold gammaMoment
  field_simp
  ring

theorem gamma_asymptotic (C : ℝ) :
    Tendsto (fun p => p ^ 2 * gammaMoment C p) (𝓝[>] 0) (𝓝 (4 * C)) := by
  have hG : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma (fun m => by have := Nat.cast_nonneg (α := ℝ) m; linarith)).continuousAt
  have hhalf : Tendsto (fun p : ℝ => p / 2 + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_id.div_const 2).add continuous_const).continuousAt.tendsto :
      Tendsto (fun p : ℝ => p / 2 + 1) (𝓝[>] 0) (𝓝 (0 / 2 + 1)))
  have hone : Tendsto (fun p : ℝ => p + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuous_id.add continuous_const).continuousAt.tendsto :
      Tendsto (fun p : ℝ => p + 1) (𝓝[>] 0) (𝓝 (0 + 1)))
  have h := ((tendsto_const_nhds (x := 4 * C)).mul ((hG.tendsto.comp hhalf).pow 3)).div
    (hG.tendsto.comp hone) (by simp : Real.Gamma 1 ≠ 0)
  have ht : Tendsto (fun p => 4 * C * Real.Gamma (p / 2 + 1) ^ 3 /
      Real.Gamma (p + 1)) (𝓝[>] 0) (𝓝 (4 * C)) := by
    simpa only [Function.comp_def, Pi.div_def, Real.Gamma_one, one_pow,
      mul_one, div_one] using h
  exact ht.congr' (eventually_mem_nhdsWithin.mono fun p hp => (gamma_rescale C hp).symm)

theorem gamma_asymptotic_ennreal (C : ℝ) :
    Tendsto (fun p => ENNReal.ofReal (p ^ 2) * ENNReal.ofReal (gammaMoment C p))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (4 * C))) := by
  simpa only [Function.comp_def, ENNReal.ofReal_mul (sq_nonneg _)] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (gamma_asymptotic C)

end CriticalFK.P620
