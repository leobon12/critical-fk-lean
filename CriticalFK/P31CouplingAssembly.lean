import CriticalFK.P31CouplingDefinitions
import CriticalFK.P31IndependentConstruction
import CriticalFK.P31DisjointJumps
import CriticalFK.P31JointLimit
import CriticalFK.P31CauchyCharacteristic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

@[simp] lemma transportAtoms_critical (skew : Bool) (ν : Measure JumpSpace) :
    transportAtoms 1 skew ν = ν := by
  unfold transportAtoms
  simp only [transportSize_critical]
  exact Measure.map_id

lemma path_eq_of_eval_eq {v w : Path} (h : eval v = eval w) : v = w := by
  apply GMCTilings.CadlagPath.ext
  funext t
  apply PiLp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact congrFun h t

lemma critical_versions_agree {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure JumpSpace} {Y Z : Ω → Path} {c : ℝ}
    (hY : ∀ᵐ ω ∂P, eval (Y ω) = signedLimit c 1 true (transportAtoms 1 true (N ω)))
    (hZ : ∀ᵐ ω ∂P, eval (Z ω) = signedLimit c 1 false (transportAtoms 1 false (N ω))) :
    Y =ᵐ[P] Z := by
  filter_upwards [hY, hZ] with ω hY hZ
  apply path_eq_of_eval_eq
  rw [hY, hZ]
  funext t
  simp only [transportAtoms_critical, signedLimit, positiveWeight_one,
    cutoffDrift_critical]

theorem coupling_of_realizations {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c)
    {N : Fin 2 → Ω → Measure JumpSpace} {Y : Bool → Index → Fin 2 → Ω → Path}
    (hm : ∀ i, Measurable (N i))
    (hN : ∀ i, MoT.Lev.IsPoisson (N i) (intensity c 1 false) P)
    (hi : iIndepFun (fun i ω => (N i ω, fun skew r => Y skew r i ω)) P)
    (he : ∀ skew r i, ∀ᵐ ω ∂P,
      eval (Y skew r i ω) = signedLimit c r skew (transportAtoms r skew (N i ω)))
    (hR : ∀ skew r i, Realization P c r skew (Y skew r i)
      (fun ω => transportAtoms r skew (N i ω)) (poissonFiltration (N i) P)) :
    Coupling P c N Y (fun skew r ω => vectorPath (fun i => Y skew r i ω))
      (fun i => poissonFiltration (N i) P) := by
  have ha0 (i : Fin 2) : ∀ᵐ ω ∂P, N i ω = jumpMeasure (Y false criticalIndex i ω) := by
    simpa only [criticalIndex, transportAtoms_critical] using (hR false criticalIndex i).atoms
  have hmax0 (i : Fin 2) : ExponentialMaximal P c 1 false (Y false criticalIndex i) (N i) := by
    simpa only [criticalIndex, transportAtoms_critical] using (hR false criticalIndex i).maximal
  have hu (skew : Bool) (r : ℕ → Index) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1))
      (T : ℝ≥0) (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n => P {ω | ∃ i : Fin 2, ∃ t ≤ T,
        u < |eval (Y skew (r n) i ω) t - eval (Y false criticalIndex i ω) t|})
        atTop (𝓝 0) := by
    apply two_coordinate_uniform_limit T u
    intro i
    exact scalar_uniform_limit hc (hN i) (hm i) skew r hr
      (fun n => (hR skew (r n) i).maximal) (hmax0 i) T hu
  have hj (skew : Bool) (r : ℕ → Index) (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1)) :
      TendstoInMeasure P (fun n ω => vectorPath (fun i => Y skew (r n) i ω)) atTop
        (fun ω => vectorPath (fun i => Y false criticalIndex i ω)) := by
    apply j1_limit_of_uniform
    intro T u hu'
    simpa only [vectorPath_apply] using hu skew r hr T u hu'
  refine ⟨inferInstance, hR, hm, hN, hi, ?_, ?_, ?_, ?_, ?_, hu, hj, ?_, ?_⟩
  · intro i
    exact critical_versions_agree (he true criticalIndex i) (he false criticalIndex i)
  · intro i t ξ
    apply path_cauchy_characteristic hc.le (hN i) (hm i)
    simpa only [criticalIndex, transportAtoms_critical] using he false criticalIndex i
  · intro skew r
    have hiN : IndepFun (N 0) (N 1) P :=
      (hi.indepFun (i := 0) (j := 1) (by decide)).comp measurable_fst measurable_fst
    exact independent_no_simultaneous_jumps hc r skew (hR skew r 0).poisson
      (hR skew r 1).poisson (hR skew r 0).measurable_atoms (hR skew r 1).measurable_atoms
      (hiN.comp (measurable_transportAtoms r skew) (measurable_transportAtoms r skew))
      (hR skew r 0).atoms (hR skew r 1).atoms
  · intro skew r
    exact measurable_vectorPath (fun i => (hR skew r i).measurable_path)
  · intro skew r
    exact Eventually.of_forall fun ω t i => vectorPath_apply _ t i
  · intro skew r hr F hF hb
    exact weak_limit_of_inMeasure
      (fun n => measurable_vectorPath (fun i => (hR skew (r n) i).measurable_path))
      (hj skew r hr) hF hb
  · intro skew r hr
    apply ae_all_iff.mpr
    intro i
    exact matched_jumps_from_atoms skew r hr (ha0 i) (fun n => (hR skew (r n) i).atoms)

end CriticalFK.P31
