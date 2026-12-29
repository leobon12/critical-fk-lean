import CriticalFK.P474RegionCharts
import InteractingSLE.Foundations.Topology.SimplyConnected

/-! Normalized component charts, including the zero fallback on components
which are not simply connected. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P474
open S05

structure ComponentSamples (X : Type) [MeasurableSpace X] where
  region : X → Window
  meas : Measurable region
  sub : ∀ x, points (region x) ⊆ IGBlueprint.D
  conn : ∀ x, IsConnected (points (region x))
  closed : ∀ x f, IsComponentChart (points (region x)) f →
    ContinuousOn (S05.radialExtension f) (Metric.closedBall 0 1) ∧
      S05.radialExtension f '' Metric.closedBall 0 1 = closure (points (region x))

namespace ComponentSamples
variable {X : Type} [MeasurableSpace X] (V : ComponentSamples X)

def probe (x : X) : ℂ := rationalPoint (firstProbe (points (V.region x)))

theorem probe_mem (x : X) : V.probe x ∈ points (V.region x) := by
  have he := P112.exists_probe (V.region x).isOpen (V.conn x).nonempty
  change ∃ n, rationalPoint n ∈ points (V.region x) at he
  change rationalPoint (firstProbe (points (V.region x))) ∈ _
  rw [firstProbe, dite_eq_left he]
  exact Nat.find_spec he

theorem probe_meas : Measurable V.probe := by
  have he (x : X) := P112.exists_probe (V.region x).isOpen (V.conn x).nonempty
  have hm (n : ℕ) : MeasurableSet {x | rationalPoint n ∈ points (V.region x)} :=
    (V.meas.prodMk measurable_const) MoT.S05M2.meas_mem
  have hf : Measurable fun x => firstProbe (points (V.region x)) := by
    convert measurable_find he hm using 1
    funext x
    exact dite_eq_left (he x)
  exact (measurable_of_countable rationalPoint).comp hf

theorem cpt_eq (x : X) : points (MoT.S05M2.cpt (V.region x) (V.probe x)) =
    points (V.region x) :=
  Subset.antisymm (connectedComponentIn_subset _ _)
    ((V.conn x).isPreconnected.subset_connectedComponentIn (V.probe_mem x) Subset.rfl)

def regular (x : X) : Prop := MoT.S05M2.Disky (V.region x) (V.probe x)

theorem regular_meas : MeasurableSet {x | V.regular x} :=
  (V.meas.prodMk V.probe_meas) MoT.S05M2.measurableSet_disky

theorem regular_iff (x : X) : V.regular x ↔ IsSimplyConnected (points (V.region x)) := by
  change (_ ∧ _ ∧ _) ↔ _
  rw [V.cpt_eq]
  refine ⟨fun h => h.2.1, fun h => ⟨V.probe_mem x, h, ?_⟩⟩
  intro he
  have h1 := V.sub x (he ▸ mem_univ (1 : ℂ))
  simp [IGBlueprint.D] at h1

theorem normalized_exists {x : X} (hx : V.regular x) :
    ∃ f : ℂ → ℂ, IsComponentChart (points (V.region x)) f ∧
      f 0 = V.probe x ∧ (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
  have hf := MoT.S05M2.rmap_isNorm hx
  unfold MoT.S05M2.IsNorm at hf
  rw [V.cpt_eq] at hf
  exact ⟨_, hf.1, hf.2.1, (Complex.pos_iff.1 hf.2.2).2.symm,
    (Complex.pos_iff.1 hf.2.2).1⟩

theorem chart {x : X} (hx : V.regular x) :
    P112.Cht (points (V.region x)) (componentChart (points (V.region x))) := by
  have he := V.normalized_exists hx
  have hc : componentChart (points (V.region x)) = S05.radialExtension he.choose :=
    dite_eq_left he
  rw [hc]
  exact P112.cht_of he.choose_spec.1 (V.closed x _ he.choose_spec.1).1
    (V.closed x _ he.choose_spec.1).2

theorem chart_zero {x : X} (hx : ¬ V.regular x) :
    componentChart (points (V.region x)) = fun _ => 0 := by
  apply dite_eq_right
  rintro ⟨f, hf, -⟩
  apply hx
  apply (V.regular_iff x).2
  exact InteractingSLE.isSimplyConnected_of_isConformalBijection Metric.isOpen_ball hf
    (InteractingSLE.isSimplyConnected_ball 0 one_pos)

def regularRegions : RegionSamples {x | V.regular x} where
  region x := V.region x
  meas := V.meas.comp measurable_subtype_coe
  sub x := V.sub x
  conn x := V.conn x
  simply x := (V.regular_iff x).1 x.property
  chart x := V.chart x.property

theorem chart_meas {Z : X → ℂ} (hZ : Measurable Z) (hz : ∀ x, ‖Z x‖ ≤ 1) :
    Measurable fun x => componentChart (points (V.region x)) (Z x) := by
  have hp := V.regularRegions.chart_meas (hZ.comp measurable_subtype_coe)
    (fun x => hz x)
  have hn : Measurable fun x : {x | ¬ V.regular x} =>
      componentChart (points (V.region x)) (Z x) := by
    convert (measurable_const (a := (0 : ℂ))) using 1
    funext x
    rw [V.chart_zero x.property]
  exact measurable_of_restrict_of_restrict_compl V.regular_meas hp hn

theorem prime_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => primePreimage (componentChart (points (V.region x))) (Z x) := by
  have hp := V.regularRegions.prime_meas (hZ.comp measurable_subtype_coe)
  have hn : Measurable fun x : {x | ¬ V.regular x} =>
      primePreimage (componentChart (points (V.region x))) (Z x) := by
    have hc : ∀ x : {x | ¬ V.regular x}, componentChart (points (V.region x)) = fun _ => 0 :=
      fun x => V.chart_zero x.property
    simp only [hc]
    exact P106.circleFrom_cont.measurable.comp (P106.first_meas
      (fun _ => continuous_const.continuousOn) (fun _ _ => measurable_const)
      (hZ.comp measurable_subtype_coe))
  exact measurable_of_restrict_of_restrict_compl V.regular_meas hp hn

theorem chart_cont (x : X) :
    ContinuousOn (componentChart (points (V.region x))) (Metric.closedBall 0 1) := by
  by_cases hx : V.regular x
  · exact (V.chart hx).cont
  · rw [V.chart_zero hx]
    exact continuous_const.continuousOn

end ComponentSamples
end CriticalFK.P474
