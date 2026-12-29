import CriticalFK.P31Definitions

/-! # P31: one space for the critical and near-critical processes -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

/-- All requested stochastic assertions are outputs of one construction.
The common jump transport gives matching at the same times, and the joint
path limit is taken in vector J1, with one time change for both coordinates. -/
structure Coupling {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (c : ℝ)
    (N : Fin 2 → Ω → Measure JumpSpace)
    (Y : Bool → Index → Fin 2 → Ω → Path)
    (V : Bool → Index → Ω → GMCTilings.CadlagPath 2)
    (𝓕 : Fin 2 → Filtration ℝ≥0 mΩ) : Prop where
  probability : IsProbabilityMeasure P
  realizations : ∀ skew r i,
    Realization P c r skew (Y skew r i)
      (fun ω => transportAtoms r skew (N i ω)) (𝓕 i)
  base_measurable : ∀ i, Measurable (N i)
  base_poisson : ∀ i, MoT.Lev.IsPoisson (N i) (intensity c 1 false) P
  independent_sides : iIndepFun
    (fun i ω => (N i ω, fun skew r => Y skew r i ω)) P
  critical_agreement : ∀ i, ∀ᵐ ω ∂P,
    Y true criticalIndex i ω = Y false criticalIndex i ω
  characteristic : ∀ i (t : ℝ≥0) (ξ : ℝ),
    (∫ ω, Complex.exp (Complex.I * (ξ : ℂ) *
      (eval (Y false criticalIndex i ω) t : ℂ)) ∂P) =
      Complex.exp (-(Real.pi * c * (t : ℝ) * |ξ| : ℝ) : ℂ)
  no_simultaneous_jumps : ∀ skew r, ∀ᵐ ω ∂P, ∀ t,
    MoT.Lev.jump (eval (Y skew r 0 ω)) t = 0 ∨
      MoT.Lev.jump (eval (Y skew r 1 ω)) t = 0
  vector_measurable : ∀ skew r, Measurable (V skew r)
  vector_coordinates : ∀ skew r, ∀ᵐ ω ∂P, ∀ t i,
    V skew r ω t i = eval (Y skew r i ω) t
  uniform_limit : ∀ skew (r : ℕ → Index),
    Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) →
    ∀ T : ℝ≥0, ∀ u : ℝ, 0 < u →
    Tendsto (fun n => P {ω | ∃ i : Fin 2, ∃ t ≤ T,
      u < |eval (Y skew (r n) i ω) t - eval (Y false criticalIndex i ω) t|})
      atTop (𝓝 0)
  j1_limit : ∀ skew (r : ℕ → Index),
    Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) →
    TendstoInMeasure P (fun n => V skew (r n)) atTop (V false criticalIndex)
  weak_limit : ∀ skew (r : ℕ → Index),
    Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) →
    ∀ F : GMCTilings.CadlagPath 2 → ℝ, Continuous F →
    Bornology.IsBounded (range F) →
    Tendsto (fun n => ∫ ω, F (V skew (r n) ω) ∂P)
      atTop (𝓝 (∫ ω, F (V false criticalIndex ω) ∂P))
  matched_jumps : ∀ skew (r : ℕ → Index),
    Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1) →
    ∀ᵐ ω ∂P, ∀ i t,
      MoT.Lev.jump (eval (Y false criticalIndex i ω)) t ≠ 0 →
      (∀ n, MoT.Lev.jump (eval (Y skew (r n) i ω)) t =
        transportSize (r n) skew (MoT.Lev.jump (eval (Y false criticalIndex i ω)) t)) ∧
      Tendsto (fun n => MoT.Lev.jump (eval (Y skew (r n) i ω)) t) atTop
        (𝓝 (MoT.Lev.jump (eval (Y false criticalIndex i ω)) t))

end CriticalFK.P31
