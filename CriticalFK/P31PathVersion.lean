import CriticalFK.P31Definitions

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def scalarPath (f : ℝ≥0 → ℝ) (hf : IsCadlag f) : Path where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 => f t)
  cadlag := hf.continuous_comp (PiLp.continuous_toLp 2 _ |>.comp
    (continuous_pi fun _ => continuous_id))

@[simp] lemma eval_scalarPath (f : ℝ≥0 → ℝ) (hf : IsCadlag f) :
    eval (scalarPath f hf) = f := rfl

/-- A measurable real process with almost surely cadlag paths has a measurable
version valued in the actual J1 path space, equal at all times off one null set. -/
theorem exists_path_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0 → ℝ} (hm : ∀ t, Measurable fun ω => X ω t)
    (hc : ∀ᵐ ω ∂P, IsCadlag (X ω)) :
    ∃ Y : Ω → Path, Measurable Y ∧ ∀ᵐ ω ∂P, eval (Y ω) = X ω := by
  classical
  obtain ⟨B, hB, hBm, hBP⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hcB : ∀ ω ∉ B, IsCadlag (X ω) := by
    intro ω hω
    by_contra hn
    exact hω (hB hn)
  let Y : Ω → Path := fun ω => if hω : ω ∈ B then
    scalarPath (fun _ => 0) continuous_const.isCadlag else scalarPath (X ω) (hcB ω hω)
  refine ⟨Y, GMCTilings.CadlagPath.measurable_of_forall_eval fun t => ?_, ?_⟩
  · have h : (fun ω => Y ω t) = fun ω =>
        if ω ∈ B then WithLp.toLp 2 (fun _ : Fin 1 => (0 : ℝ))
          else WithLp.toLp 2 (fun _ : Fin 1 => X ω t) := by
      funext ω
      by_cases hω : ω ∈ B <;> simp [Y, hω, scalarPath]
    rw [h]
    exact Measurable.ite hBm measurable_const
      ((WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun _ => hm t))
  · have hgood : ∀ᵐ ω ∂P, ω ∉ B := by simpa only [ae_iff, not_not, setOf_mem_eq] using hBP
    filter_upwards [hgood] with ω hω
    simp [Y, hω]

end CriticalFK.P31
