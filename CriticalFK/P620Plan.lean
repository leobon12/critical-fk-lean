import CriticalFK.P620Integration

/-! Independent analytic and geometric tasks for E4, with a checked assembly. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P620

/-- Scale each of the six Wiener coordinates by `p` and time by `p⁻²`.
The interval then has width `p² * span`, so continuity gives its two extrema
the same limit; exponentials are bounded by one. Use the definition of
`shapeLaw`, `P44.radial_continuous` (P44CouplingPaths.lean), and Wiener scaling.
The random span needs only finiteness and nonnegativity from `E4_chain`. -/
def Gap1 : Prop := S49.E4_chain → ∀ upper : Bool, ∀ T : ℝ, T ≠ 0 →
  Tendsto (fun p => radialMoment upper p T) (𝓝[>] 0)
    (𝓝 (ENNReal.ofReal (S08.greenIntegrand T)))

/-- Stationarity of the positive lateral length and its small moment give
`B_t^p → 1` in L² uniformly in `t`; negative area moments give the same
control for `A^(-p/2)`. Cauchy–Schwarz yields vanishing `powerError`.
Raise the two bounds in `E4_length` to `p` and use `exp(-p R) ≤ 1`
to obtain the displayed integral sandwich. See `P620.amplitude` and
`P619.condPos_norm` (P619Rad.lean) for nonnegativity. -/
def Gap2 : Prop := S49.E4_length → S49.E4_chain →
  (∀ T : ℝ, T ≠ 0 → Tendsto (fun p => powerError p T) (𝓝[>] 0) (𝓝 0)) ∧
  ∀ p : ℝ, 0 < p → ∀ T : ℝ,
    radialMoment true p T - powerError p T ≤ S49.seamMoment p (T / p ^ 2) ∧
    S49.seamMoment p (T / p ^ 2) ≤ radialMoment false p T + powerError p T

/-- Each half of `radialDeficit 0` is the norm of three independent
standard Brownian coordinates. Integrate their Gaussian density in time
to get the Green kernel `1/(2π|x|)`; polar integration of `exp(-|x|)`
gives two on each half-line. Use `MoT.S04L1.map_eval`,
`P619.condPos_norm` (P619Rad.lean), and Mathlib Gaussian/Gamma integrals. -/
def Gap3 : Prop := ∫⁻ T : ℝ, ENNReal.ofReal (S08.greenIntegrand T) = 4

/-- Push the cut law through its `base` marginal, and replace each inside
chart by the Riemann map fixing zero. Their transition is a rotation,
so perimeter is preserved; the root disappears from this test.
Use `LoopHole.inner`, `P601Chart`, and the measurable Campbell kernel
from `P170Chain`/`P170Maps`. Lift `twoEnded` to `heightLaw` last. -/
def Gap4 : Prop := S49.E1_twoEnded → S49.LoopNames →
  ∀ J, S49.SphereCut J → ∀ p : ℝ, 0 < p →
    cutMoment J p = heightMoment p

/-- Insert `E4_chain` in `heightMoment` and use Tonelli.
For each shape the area is `exp(2m) A`; the normalized perimeter is
independent of `m`. The permitted height interval has length `1/2`,
which cancels the factor two in `heightLaw`. The remaining field is
`criticalCylinderField`, giving `seamMoment`. Use constant-shift area
and length covariance. -/
def Gap5 : Prop := S49.E4_chain → S49.E1_twoEnded → ∀ p : ℝ, 0 < p →
  heightMoment p = ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, S49.seamMoment p t

/-- Apply `PairLaw` to the measurable test using the sum of the two areas.
`E3_area` identifies that sum with sphere area; `E1_marks` fixes the
perimeter and pushes each disk area to `v * areaDensity 1 l v`.
The nested loop laws have total mass one. Use the measurable mass API
in `P601Basic` and `lintegral_map'`, twice. This is only the probabilistic reduction, without any integration. -/
def Gap6 : Prop := S49.E3_area → S49.E1_marks →
  ∀ (J : Measure (S49.Rec deletedPlane)) (C : ℝ),
    S49.SphereCut J → 0 < C → S49.PairLaw C J →
    ∀ p : ℝ, 0 < p → cutMoment J p = densityMoment C p

/-- Change variables from `(l,u,v)` to `(s,A,w)`, with
`l=s√A`, `u=Aw`, `v=A(1-w)` and Jacobian `A√A`.
`S49.constant_test` identifies the density with `dA/A` times
`S08.separatedParameterLaw 1 (C/2)`; the area window integrates to one.
Finish with `P170.U5_9_moments_of` (or its radial and beta integrals). -/
def Gap7 : Prop := ∀ C p : ℝ, 0 < C → 0 < p →
  densityMoment C p = ENNReal.ofReal (gammaMoment C p)

/-- Establish joint a.e. measurability of the corrected seam length,
then integrate the shape variables. Use `MoT.S05M6.aemeasurable_chg`,
`P47.measurable_criticalCylinderField`, `P601.measurable_circleLen`,
and `P170.measurable_normalizedMap`. The normalized Campbell slice
is finite even without assuming `E4_chain`; handle zero/junk maps.
`P620.integrated_limit` (P620Integration.lean) already
supplies the time substitution and dominated-convergence argument. -/
def Gap8 : Prop := ∀ p : ℝ, 0 < p → AEMeasurable (S49.seamMoment p) volume

theorem E4_limit_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3)
    (hLength : S49.E4_length) (hChain : S49.E4_chain) : S49.E4_limit := by
  refine ⟨?_, h3⟩
  intro T hT
  obtain ⟨herr, hs⟩ := h2 hLength hChain
  have hlo := ENNReal.Tendsto.sub (h1 hChain true T hT) (herr T hT)
    (Or.inl ENNReal.ofReal_ne_top)
  have hhi := (h1 hChain false T hT).add (herr T hT)
  simp only [tsub_zero] at hlo
  simp only [add_zero] at hhi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_mem_nhdsWithin.mono fun p hp => (hs p hp T).1)
    (eventually_mem_nhdsWithin.mono fun p hp => (hs p hp T).2)

theorem E4_count_plan (h4 : Gap4) (h5 : Gap5)
    (hChain : S49.E4_chain) (hTwo : S49.E1_twoEnded)
    (hNames : S49.LoopNames) : S49.E4_count := by
  intro J hJ p hp
  exact (h4 hTwo hNames J hJ p hp).trans (h5 hChain hTwo p hp)

theorem E4_constant_plan (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hArea : S49.E3_area) (hMarks : S49.E1_marks) (hCount : S49.E4_count)
    (hBound : S49.E4_bound) (hLimit : S49.E4_limit) : S49.E4_constant := by
  intro J C hJ hC hPair
  have heq : ∀ p : ℝ, 0 < p →
      ENNReal.ofReal (gammaMoment C p) =
        ENNReal.ofReal (1 / Real.pi ^ 2) * ∫⁻ t : ℝ, S49.seamMoment p t := by
    intro p hp
    rw [← h7 C p hC hp, ← h6 hArea hMarks J C hJ hC hPair p hp]
    exact hCount J hJ p hp
  have hright := ENNReal.Tendsto.const_mul (integrated_limit h8 hBound hLimit)
    (a := ENNReal.ofReal (1 / Real.pi ^ 2)) (Or.inr ENNReal.ofReal_ne_top)
  have hleft := gamma_asymptotic_ennreal C
  have hc : Tendsto (fun p => ENNReal.ofReal (p ^ 2) * ENNReal.ofReal (gammaMoment C p))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / Real.pi ^ 2) * 4)) := by
    apply hright.congr'
    filter_upwards [eventually_mem_nhdsWithin] with p hp
    rw [heq p hp]
    ring
  have hh := tendsto_nhds_unique hleft hc
  have hh' := congrArg ENNReal.toReal hh
  have hpi : 0 < (1 : ℝ) / Real.pi ^ 2 := by positivity
  simp only [ENNReal.toReal_ofReal (show 0 ≤ 4 * C by positivity),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpi.le, ENNReal.toReal_ofNat] at hh'
  nlinarith

end CriticalFK.P620
