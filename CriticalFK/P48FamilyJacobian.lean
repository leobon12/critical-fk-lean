import CriticalFK.P48FamilyJets

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem family_sphere_continuous_of_charts {A E : Type*} [TopologicalSpace A] [TopologicalSpace E]
    {u : A → Sphere → E}
    (hu : ∀ i : Bool, Continuous (fun p : A × ℂ => u p.1 (chartPoint i p.2))) :
    Continuous (fun p : A × Sphere => u p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, x⟩
  let i := chartIndex x
  have hx : x ≠ chartPole i := ne_chartPole_chartIndex x
  have hc : ContinuousAt (fun p : A × Sphere => (p.1, chartCoordinate i p.2)) (a, x) := by
    apply continuousAt_fst.prodMk
    exact (chartCoordinate_continuousAt i (x := x) hx).comp
      (continuousAt_snd : ContinuousAt (Prod.snd : A × Sphere → Sphere) (a, x))
  apply ((hu i).continuousAt.comp hc).congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.tendsto (isOpen_compl_singleton.mem_nhds hx)] with p hp
  exact congrArg (u p.1) (chartPoint_coordinate i hp).symm

theorem SmoothMapFamily.chartJacobian_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool)
    {p : A × ℂ} (hp : p.2 ∈ chartDomain (f p.1) i j) :
    ContinuousAt (fun q : A × ℂ => chartJacobian (f q.1) i j q.2) p :=
  ((ground_continuous.continuousAt.comp (hf.chart_continuousAt i j hp)).div
    (ground_continuous.continuousAt.comp continuousAt_snd) (ne_of_gt (ground_pos p.2))).mul
    (ContinuousLinearMap.continuous_det.continuousAt.comp (hf.chart_fderiv_continuousAt i j hp))

theorem SmoothMapFamily.jacobian_continuous {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) :
    Continuous (fun p : A × Sphere => roundJacobian (f p.1) p.2) := by
  apply family_sphere_continuous_of_charts (u := fun a x => roundJacobian (f a) x)
  intro i
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, z⟩
  let j := chartIndex (f a (chartPoint i z))
  have hz : z ∈ chartDomain (f a) i j := ne_chartPole_chartIndex _
  apply (hf.chartJacobian_continuousAt i j hz).congr_of_eventuallyEq
  filter_upwards [(hf.chart_domain_open i j).mem_nhds hz] with q hq
  exact roundJacobian_chart (hf.smooth q.1) i j hq

theorem roundJacobian_chart_fderiv {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : z ∈ chartDomain f i j) :
    fderiv ℝ (fun w => roundJacobian f (chartPoint i w)) z =
      fderiv ℝ (chartJacobian f i j) z := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(chartDomain_isOpen hf.1 i j).mem_nhds hz] with w hw
  exact roundJacobian_chart hf i j hw

theorem SmoothMapFamily.jacobian_chart_fderiv_continuous {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i : Bool) :
    Continuous (fun p : A × ℂ => fderiv ℝ (fun w => roundJacobian (f p.1) (chartPoint i w)) p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, z⟩
  let j := chartIndex (f a (chartPoint i z))
  have hz : z ∈ chartDomain (f a) i j := ne_chartPole_chartIndex _
  apply (hf.chartJacobian_fderiv_continuousAt i j hz).congr_of_eventuallyEq
  filter_upwards [(hf.chart_domain_open i j).mem_nhds hz] with q hq
  exact roundJacobian_chart_fderiv (hf.smooth q.1) i j hq

theorem SmoothMapFamily.stretch_continuous {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) :
    Continuous (fun p : A × Sphere => roundStretch (f p.1) p.2) := by
  apply family_sphere_continuous_of_charts (u := fun a x => roundStretch (f a) x)
  intro i
  apply continuous_iff_continuousAt.mpr
  rintro ⟨a, z⟩
  let j := chartIndex (f a (chartPoint i z))
  have hz : z ∈ chartDomain (f a) i j := ne_chartPole_chartIndex _
  have h0 := hf.chart_continuousAt i j (p := (a, z)) hz
  have h1 := hf.chart_fderiv_continuousAt i j (p := (a, z)) hz
  have hnum : ContinuousAt (fun q : A × ℂ => ground (chartRead (f q.1) i j q.2)) (a, z) :=
    ground_continuous.continuousAt.comp h0
  have hden : ContinuousAt (fun q : A × ℂ => ground q.2) (a, z) :=
    (ground_continuous.comp continuous_snd).continuousAt
  have hc : ContinuousAt (fun q : A × ℂ => chartStretch (f q.1) i j q.2) (a, z) :=
    (hnum.div hden (ne_of_gt (ground_pos z))).mul (h1.norm.pow 2)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(hf.chart_domain_open i j).mem_nhds hz] with q hq
  exact roundStretch_chart (hf.smooth q.1) i j hq

end CriticalFK.P48
