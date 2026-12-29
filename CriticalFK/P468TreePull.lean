import CriticalFK.P468TreeLocal
import IGBlueprint.Lib.N29_2ChartPullback

/-! Pulling the stopped-tree field into an occupied node. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr
open SupercriticalConformalCovariance (confPushTest)

def chartTest {f : SphereMap} (hf : Gd f) (θ : HTest) : HTest :=
  ⟨confPushTest hf.conf θ, (confPushTest hf.conf θ).contDiff,
    (confPushTest hf.conf θ).hasCompactSupport,
    (confPushTest hf.conf θ).tsupport_subset.trans hf.V_sub⟩

theorem pull_chart_apply {f : SphereMap} (hf : Gd f) (u : HField) (θ : HTest) :
    pullAdd hWin (localCoord f) 0 u θ = u (chartTest hf θ) := by
  obtain ⟨P, hP, -, hr⟩ := Lib.PlaneTurn.pullAdd_formula_with_testValues
    (U := hWin) (V := hWin) (f := localCoord f)
    hf.diff hf.injOn (fun z hz => (hf.coe hz).1)
  have he : P θ = chartTest hf θ := by
    ext z
    exact hP θ z
  rw [hr 0 continuousOn_const u θ, he]
  simp

def nodeField (T : Tr) (ν : Nd) (ω : Om) (u : HField) : HField :=
  pullAdd hWin (localCoord (T.ch ν ω)) 0 u

theorem measurable_nodeField {T : Tr} {B : ℝ} (h : T.Ok B) (ν : Nd) :
    Measurable fun q : Om × HField => nodeField T ν q.1 q.2 := by
  have hm := Lib.N29_2.measurable_pullAdd_chartFamily
    (U := hWin) (V := hWin)
    (fun ω => localCoord (T.ch ν ω)) (fun _ => (0 : ℂ → ℝ))
    (fun ω => (h.gd ν ω).diff) (fun ω => (h.gd ν ω).injOn)
    (fun ω z hz => ((h.gd ν ω).coe hz).1)
    (fun z hz => Lib.N34_4.OfChordMeas.measurable_value.comp (h.mch ν z hz))
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  exact hm.comp measurable_swap

/-- The conditional character of the field in a node's own chart. -/
theorem nodeField_char {T : Tr} {B : ℝ} (h : T.Ok B) {ω : Om} {ν : Nd}
    (hν : ω ∈ T.ex ν)
    (hv : ∀ i, ω ν ∈ (T.S ν).ok i → ∀ z ∈ H,
      (T.S ν).M (ω ν) (localCoord ((T.S ν).kid i (ω ν)) z) =
        two ((T.S ν).lr i).1 ((T.S ν).lr i).2 z)
    (K : Kernel Om HField) [IsMarkovKernel K]
    (hK : ∀ ω (Φ : HTest), ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂K ω =
      Complex.exp (∑' μ, T.term Φ {κ | κ.length ≤ ν.length} ω μ)) (θ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u θ : ℂ)) ∂(K ω).map (nodeField T ν ω) =
      gc ((T.S ν).reg (ω ν)) ((T.S ν).M (ω ν)) θ := by
  have hm : Measurable (nodeField T ν ω) :=
    (measurable_nodeField h ν).comp measurable_prodMk_left
  have hc : Measurable fun u : HField => Complex.exp (Complex.I * (u θ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply θ)))
  rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [nodeField, pull_chart_apply (h.gd ν ω)]
  rw [hK]
  exact depth_char_push h hν hv θ (chartTest (h.gd ν ω) θ) (fun _ => rfl)

end CriticalFK.P468

#print axioms CriticalFK.P468.nodeField_char
