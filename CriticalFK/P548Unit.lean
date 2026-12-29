import CriticalFK.P548Meas
import CriticalFK.P548Transfer
import CriticalFK.P548Ends

/-! P548: the readings of rigidity pass from the map with a central loop to the map of area one, and constants added to
the field are taken into the factor. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P548
open I01

theorem Reads.congr {O : Window} {C : ℝ≥0} {d : P02.Distance O} {v v' : Prof} (h : ∀ n, Inside O n → v n = v' n)
    (hr : Reads O C d v) : Reads O C d v' :=
  ⟨fun n hn hpl γ h1 h2 h3 => h n hn ▸ hr.1 n hn hpl γ h1 h2 h3, fun n hn h1 k => h n hn ▸ hr.2 n hn h1 k⟩

/-- Restricting to the tests in K changes no reading in a chart inside K. -/
theorem reads_readK {O : Window} {K : Set ℂ} (hOK : (O : Set ℂ) ⊆ K) {C : ℝ≥0} {d : P02.Distance O} (p : PassageProfiles) :
    Reads O C d (P545.readK K p) ↔ Reads O C d fun n => (p.1 n,p.2 n) := by
  have h : ∀ n, Inside O n → P545.readK K p n = (p.1 n,p.2 n) := fun n hn => by
    unfold P545.readK
    rw [supportCoordinate_exact K n (hn.support.trans hOK)]
  exact ⟨Reads.congr h, Reads.congr fun n hn => (h n hn).symm⟩

/-- The factor of an added constant. -/
def expo (ξ : Ioi (0 : ℝ)) (c : ℝ) : ℝ≥0 := ⟨Real.exp ((ξ : ℝ) * c), (Real.exp_pos _).le⟩

theorem expo_pos (ξ : Ioi (0 : ℝ)) (c : ℝ) : 0 < expo ξ c := Real.exp_pos _

theorem reads_shift {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {O : Window} {h : Fld O} {c : ℝ}
    {a : ℝ≥0} {v : Prof} (hr : Reads O a (S02.localMetric ξ D O (shift h c)) v) :
    Reads O (a * expo ξ c) (S02.localMetric ξ D O h) v := by
  have hp := expo_pos ξ c
  refine Reads.scale (a := (expo ξ c)⁻¹) (inv_pos.2 hp) (d := S02.localMetric ξ D O (shift h c)) (fun x y => ?_) ?_
  · rw [(P02.L2_10_of.2 ξ D hD).1.homogeneous O h c x y, ← mul_assoc]
    have e : ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) = expo ξ c := by
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.exp_pos _).le]; rfl
    rw [e, ← ENNReal.coe_mul, inv_mul_cancel₀ hp.ne', ENNReal.coe_one, one_mul]
  · rwa [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]

theorem ae_map_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {f : X → Y}
    (hf : AEMeasurable f μ) {S : Set Y} (hS : NullMeasurableSet S (μ.map f)) :
    (∀ᵐ y ∂μ.map f, y ∈ S) ↔ ∀ᵐ x ∂μ, f x ∈ S := by
  change μ.map f Sᶜ = 0 ↔ μ (f ⁻¹' Sᶜ) = 0
  rw [Measure.map_apply₀ hf hS.compl]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The normalized field and the cost profiles of tests in K, read from sphere sample and profiles. -/
def sampleRead (O : Window) (K : Set ℂ) (r : S09.SphereSample × (ReadChart → SurfaceProfiles)) : Fld O × Prof :=
  (restrictField O (ST2.localField 2 (gaugeTarget .marks r.1).1.1),P545.costOf (restrictProfiles K (r.2 .finite)))

theorem sampleRead_measurable (O : Window) (K : Set ℂ) : Measurable (sampleRead O K) := by
  have h1 : Measurable fun r : S09.SphereSample × (ReadChart → SurfaceProfiles) => (gaugeTarget .marks r.1).1.1 :=
    continuous_fst.measurable.comp ((P589.gaugeTarget_measurable .marks).comp measurable_fst).fst
  exact ((Lib.N2_3R.measurable_restrictField le_top).comp ((P11.measurable_localField 2).comp h1)).prodMk
    (P545.costOf_measurable.comp ((P704.restrictProfiles_measurable K).comp
      ((measurable_pi_apply ReadChart.finite).comp measurable_snd)))

theorem spatial_prof (x : SpatialData Ω) (ω : Ω) :
    (fun n => (spatialProfiles .finite x b ω 0 n).1) = prof (spatialStages x ω) (b ∘ x.index) := by
  funext n
  have h : spatialMap .finite x ω = fun _ => ContinuousMap.id _ := funext fun _ => stageMap_finite _ _
  unfold spatialProfiles profilesOf
  rw [h]
  rfl

/-- From the map with a central loop to the map of area one: the laws of sphere and profiles have the same null sets. -/
theorem spatial_of_unit (hP : I01.P8_5_surface) {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) {x : SpatialData Ω} (hx : IsCommonExtraction x) {Ω' : Type}
    [MeasurableSpace Ω'] {y : RawSurfaceData Ω'} (hy : IsUnitChartExtraction x.index y)
    (hl : HasSurfaceLimits y (sizeUnits b x.index)) 
    (hlaw : (x.law.map fun ω => (x.limit ω,fun g => spatialProfiles g x b ω)) ≪
      y.primary.law.map fun ω => ((y.sphere ω).1,fun g => surfaceProfiles g y (sizeUnits b x.index) ω))
    (hmx : Measurable fun ω => (x.limit ω,fun g => spatialProfiles g x b ω))
    {O : Window} {K : Set ℂ} (hOK : (O : Set ℂ) ⊆ K) {c : ℝ≥0}
    (h : ∀ᵐ ω ∂y.primary.law, Reads O c (S02.localMetric ξ D O (restrictField O
      (ST2.localField 2 (gaugeTarget .marks (y.sphere ω).1).1.1))) (surfaceProf K y (sizeUnits b x.index) ω)) :
    ∀ᵐ ω ∂x.law, Reads O c (S02.localMetric ξ D O (restrictField O (ST2.localField 2 (x.state ω).1)))
      (prof (spatialStages x ω) (b ∘ x.index)) := by
  have hT : (sizeUnits b x.index).Positive := fun _ j => ⟨b_pos _, one_pos⟩
  have : IsProbabilityMeasure y.primary.law := (P589.surface_core (.unit x.index) y hy).1
  have : IsProbabilityMeasure x.law := hx.1.2.1
  have hmy : Measurable fun ω => ((y.sphere ω).1,fun g => surfaceProfiles g y (sizeUnits b x.index) ω) :=
    (measurable_fst.comp hy.2.2.1).prodMk (Measurable.of_eval fun g => (hl g).2.1)
  have hr := sampleRead_measurable O K
  have h1 : ∀ᵐ ω ∂y.primary.law, sampleRead O K ((y.sphere ω).1,fun g => surfaceProfiles g y (sizeUnits b x.index) ω) ∈
      rigidSet ξ D O c := by
    filter_upwards [h, (hP (.unit x.index) Ω' y _ hy trivial hT hl).1] with ω a e
    change Reads O c _ (P545.costOf (restrictProfiles K (surfaceProfiles .finite y _ ω)))
    rw [e]; exact a
  have h2 := (ae_map_null (hr.comp hmy).aemeasurable (rigidSet_null hD O c _)).2 h1
  rw [← Measure.map_map hr hmy] at h2
  have h4 := hlaw.map hr
  have h5 := h4.ae_le h2
  rw [Measure.map_map hr hmx] at h5
  have h6 := (ae_map_null (hr.comp hmx).aemeasurable (rigidSet_null hD O c _)).1 h5
  filter_upwards [h6] with ω a
  have a' : Reads O c (S02.localMetric ξ D O (restrictField O (ST2.localField 2 (x.state ω).1)))
      (P545.readK K (P545.passOf (spatialProfiles .finite x b ω))) := a
  rw [reads_readK hOK] at a'
  rw [← spatial_prof]
  exact a'

end CriticalFK.P548
