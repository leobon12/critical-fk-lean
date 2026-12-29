import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.DiracProba

/-! Multiplying convergent real laws by convergent constants. No coupling is used:
the product with a point mass is continuous in the two laws. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P82

lemma tendsto_map_mul {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    {r : ℕ → ℝ} {c : ℝ} (hμ : Tendsto μ atTop (𝓝 ν)) (hr : Tendsto r atTop (𝓝 c)) :
    Tendsto (fun n => (μ n).map (fun x => x*r n)) atTop (𝓝 (ν.map (fun x => x*c))) := by
  have h1 : Tendsto (fun n => (μ n).prod (diracProba (r n))) atTop
      (𝓝 (ν.prod (diracProba c))) :=
    ((ProbabilityMeasure.continuous_prod (α := ℝ) (β := ℝ)).tendsto (ν, diracProba c)).comp
      (hμ.prodMk_nhds ((continuous_diracProba.tendsto c).comp hr))
  have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h1
    (f := fun p : ℝ × ℝ => p.1*p.2) (by fun_prop)
  have key : ∀ (ρ : ProbabilityMeasure ℝ) (x : ℝ),
      (ρ.prod (diracProba x)).map (fun p : ℝ × ℝ => p.1*p.2) = ρ.map (fun y => y*x) := by
    intro ρ x
    apply Subtype.ext
    change (ρ.toMeasure.prod (Measure.dirac x)).map (fun p : ℝ × ℝ => p.1*p.2) =
      ρ.toMeasure.map (fun y => y*x)
    rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simpa only [key] using h2

/-- The same in the form of `S03.WeakLimit`; the scaling is needed only eventually. -/
lemma weakLimit_mul {μ η : ℕ → Measure ℝ} {ν : Measure ℝ} {r : ℕ → ℝ} {c : ℝ}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (hη : ∀ n, IsFiniteMeasure (η n)) (hlim : S03.WeakLimit μ ν)
    (hr : Tendsto r atTop (𝓝 c)) (he : ∀ᶠ n in atTop, η n = (μ n).map (fun x => x*r n)) :
    S03.WeakLimit η (ν.map (fun x => x*c)) := by
  let μ' : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, hμ n⟩
  let ν' : ProbabilityMeasure ℝ := ⟨ν, hν⟩
  have h1 : Tendsto μ' atTop (𝓝 ν') :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hlim.2.2
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_map_mul h1 hr)
  refine ⟨hη, inferInstance, fun φ => (h2 φ).congr' ?_⟩
  filter_upwards [he] with n hn
  rw [hn]
  rfl

end CriticalFK.P82
