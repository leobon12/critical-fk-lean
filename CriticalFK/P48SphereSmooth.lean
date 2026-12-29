import CriticalFK.P48ChartJacobian

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem sphere_continuous_of_charts {E : Type*} [TopologicalSpace E] {g : Sphere → E}
    (hg : ∀ i, Continuous (fun z => g (chartPoint i z))) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let i := chartIndex x
  have hx := ne_chartPole_chartIndex x
  have he : g =ᶠ[𝓝 x] fun y => g (chartPoint i (chartCoordinate i y)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [chartPoint_coordinate i hy]
  exact ((hg i).continuousAt.comp (chartCoordinate_continuousAt i hx)).congr_of_eventuallyEq he

theorem smoothSphereFunction_of_charts {g : Sphere → ℝ}
    (hg : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => g (chartPoint i z))) : SmoothSphereFunction g :=
  ⟨sphere_continuous_of_charts (fun i => (hg i).continuous), hg⟩

theorem smoothSphereFunction_const (c : ℝ) : SmoothSphereFunction (fun _ => c) :=
  ⟨continuous_const, fun _ => contDiff_const⟩

theorem smoothSphereFunction_add {g h : Sphere → ℝ}
    (hg : SmoothSphereFunction g) (hh : SmoothSphereFunction h) : SmoothSphereFunction (g + h) :=
  ⟨hg.1.add hh.1, fun i => (hg.2 i).add (hh.2 i)⟩

theorem smoothSphereFunction_smul (c : ℝ) {g : Sphere → ℝ}
    (hg : SmoothSphereFunction g) : SmoothSphereFunction (c • g) :=
  ⟨continuous_const.smul hg.1, fun i => contDiff_const.smul (hg.2 i)⟩

theorem smoothSphereFunction_mul {g h : Sphere → ℝ}
    (hg : SmoothSphereFunction g) (hh : SmoothSphereFunction h) : SmoothSphereFunction (g * h) :=
  ⟨hg.1.mul hh.1, fun i => (hg.2 i).mul (hh.2 i)⟩

theorem smoothSphereFunction_comp {g : Sphere → ℝ} {f : Sphere → Sphere}
    (hg : SmoothSphereFunction g) (hf : SmoothSphereMap f) : SmoothSphereFunction (g ∘ f) := by
  refine ⟨hg.1.comp hf.1, fun i => contDiff_iff_contDiffAt.mpr fun z => ?_⟩
  let j := chartIndex (f (chartPoint i z))
  have hz := ne_chartPole_chartIndex (f (chartPoint i z))
  have he : (fun w => (g ∘ f) (chartPoint i w)) =ᶠ[𝓝 z]
      fun w => g (chartPoint j (chartRead f i j w)) := by
    filter_upwards [(chartDomain_isOpen hf.1 i j).mem_nhds hz] with w hw
    dsimp [Function.comp_def, chartRead]
    rw [chartPoint_coordinate j hw]
  exact ((hg.2 j).contDiffAt.comp z (smoothMap_chartAt hf i j hz)).congr_of_eventuallyEq he

theorem roundJacobian_smooth {f : Sphere → Sphere} (hf : SmoothSphereMap f) :
    SmoothSphereFunction (roundJacobian f) := by
  apply smoothSphereFunction_of_charts
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let j := chartIndex (f (chartPoint i z))
  have hz := ne_chartPole_chartIndex (f (chartPoint i z))
  have he : (fun w => roundJacobian f (chartPoint i w)) =ᶠ[𝓝 z] chartJacobian f i j := by
    filter_upwards [(chartDomain_isOpen hf.1 i j).mem_nhds hz] with w hw
    exact roundJacobian_chart hf i j hw
  exact (chartJacobian_smoothAt hf i j hz).congr_of_eventuallyEq he

theorem smoothSphereFunction_log {g : Sphere → ℝ}
    (hg : SmoothSphereFunction g) (hpos : ∀ x, 0 < g x) :
    SmoothSphereFunction (fun x => Real.log (g x)) :=
  ⟨hg.1.log (fun x => ne_of_gt (hpos x)),
    fun i => (hg.2 i).log (fun z => ne_of_gt (hpos (chartPoint i z)))⟩

theorem smooth_test_transport (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f)
    {g : Sphere → ℝ} (hg : SmoothSphereFunction g) :
    SmoothSphereFunction (fun x => g (f.symm x) * roundJacobian f.symm x) :=
  smoothSphereFunction_mul (smoothSphereFunction_comp hg hf.2.1) (roundJacobian_smooth hf.2.1)

end CriticalFK.P48
