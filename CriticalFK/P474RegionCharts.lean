import CriticalFK.P474SamplePost
import CriticalFK.P106Zero

/-! Normalized charts of measurable simply connected regions. Values on the
closed disk depend only on the region, including at random evaluation points. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical ComplexOrder
namespace CriticalFK.P474
open S05

structure RegionSamples (X : Type) [MeasurableSpace X] where
  region : X → Window
  meas : Measurable region
  sub : ∀ x, points (region x) ⊆ IGBlueprint.D
  conn : ∀ x, IsConnected (points (region x))
  simply : ∀ x, IsSimplyConnected (points (region x))
  chart : ∀ x, P112.Cht (points (region x)) (componentChart (points (region x)))

namespace RegionSamples
variable {X : Type} [MeasurableSpace X] (V : RegionSamples X)

def probe (x : X) : ℂ := rationalPoint (firstProbe (points (V.region x)))

theorem probe_mem (x : X) : V.probe x ∈ points (V.region x) := by
  have he : ∃ n, rationalPoint n ∈ points (V.region x) :=
    P112.exists_probe (V.region x).isOpen (V.conn x).nonempty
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
    points (V.region x) := by
  apply Subset.antisymm (connectedComponentIn_subset _ _)
  exact (V.conn x).isPreconnected.subset_connectedComponentIn (V.probe_mem x) Subset.rfl

theorem disky (x : X) : MoT.S05M2.Disky (V.region x) (V.probe x) := by
  refine ⟨V.probe_mem x, ?_, ?_⟩
  · rw [V.cpt_eq]; exact V.simply x
  · rw [V.cpt_eq]
    intro he
    have h := V.sub x (he ▸ mem_univ (1 : ℂ))
    simp [IGBlueprint.D] at h

theorem chart_eq (x : X) : EqOn (componentChart (points (V.region x)))
    (MoT.S05M2.rmap (V.region x) (V.probe x)) IGBlueprint.D := by
  have hC := V.chart x
  refine MoT.S05M2.rmap_unique (V.disky x) ⟨⟨hC.diff, ?_⟩, ?_⟩
  · rw [V.cpt_eq]; exact hC.bij
  · have hx : ∃ f : ℂ → ℂ, IsComponentChart (points (V.region x)) f ∧
        f 0 = V.probe x ∧ (deriv f 0).im = 0 ∧ 0 < (deriv f 0).re := by
      by_contra hn
      have h0 : componentChart (points (V.region x)) = fun _ => 0 := dite_eq_right hn
      have hi := hC.bij.injOn
      rw [h0] at hi
      have he := hi (Metric.mem_ball_self one_pos) (show (1 / 2 : ℂ) ∈ IGBlueprint.D by
        change (1 / 2 : ℂ) ∈ Metric.ball 0 1
        rw [mem_ball_zero_iff]; norm_num) rfl
      norm_num at he
    have hext : componentChart (points (V.region x)) = radialExtension hx.choose := dite_eq_left hx
    obtain ⟨-, h2, h3, h4⟩ := hx.choose_spec
    have hE := P112.radial_ball hx.choose
    change (componentChart (points (V.region x))) 0 = _ ∧ _
    rw [hext]
    constructor
    · rw [hE (Metric.mem_ball_self one_pos), h2]
    · have he : radialExtension hx.choose =ᶠ[𝓝 0] hx.choose :=
        hE.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos)
      rw [he.deriv_eq]
      exact Complex.pos_iff.2 ⟨h4, h3.symm⟩

def closedChart (x : X) (z : ℂ) : ℂ := limUnder atTop fun k : ℕ =>
  MoT.S05M2.rmap (V.region x) (V.probe x)
    (((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z)

theorem closedChart_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => V.closedChart x (Z x) := by
  refine measurable_limUnder fun k => ?_
  exact MoT.S05M2.measurable_rmap.comp (V.meas.prodMk
    (V.probe_meas.prodMk (measurable_const.mul hZ)))

theorem closedChart_eq (x : X) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    componentChart (points (V.region x)) z = V.closedChart x z := by
  have ht : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 1) : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_sub 1
  have h1 (k : ℕ) : ‖((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z‖ < 1 := by
    have ha : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have hb : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc _ ≤ (1 - 1 / ((k : ℝ) + 1)) * 1 := mul_le_mul_of_nonneg_left hz (by linarith)
      _ < 1 := by linarith
  have h2 : Tendsto (fun k : ℕ => ((1 - 1 / ((k : ℝ) + 1) : ℝ) : ℂ) * z)
      atTop (𝓝[Metric.closedBall 0 1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · simpa using ((Complex.continuous_ofReal.tendsto 1).comp ht).mul_const z
    · exact mem_closedBall_zero_iff.2 (h1 k).le
  have h3 := ((V.chart x).cont z (mem_closedBall_zero_iff.2 hz)).tendsto.comp h2
  exact (h3.congr fun k => V.chart_eq x (mem_ball_zero_iff.2 (h1 k))).limUnder_eq.symm

theorem chart_meas {Z : X → ℂ} (hZ : Measurable Z) (hz : ∀ x, ‖Z x‖ ≤ 1) :
    Measurable fun x => componentChart (points (V.region x)) (Z x) := by
  simpa only [V.closedChart_eq _ (hz _)] using V.closedChart_meas hZ

theorem inverse_eq (x : X) {z : ℂ} (hz : z ∈ points (V.region x)) :
    inverseChart (componentChart (points (V.region x))) z =
      MoT.S05M2.rinv (V.region x) (V.probe x) z := by
  have h := MoT.S05M2.rinv_spec (V.disky x)
  have hz' : z ∈ points (MoT.S05M2.cpt (V.region x) (V.probe x)) := V.cpt_eq x ▸ hz
  have h1 := P112.inv_spec (P114.isChart (V.chart x)) hz
  apply (V.chart x).bij.injOn h1.1 (h.1.2.mapsTo hz')
  rw [h1.2, V.chart_eq x (h.1.2.mapsTo hz'), h.2.2 z hz']

theorem inverse_meas {Z : X → ℂ} (hZ : Measurable Z)
    (hz : ∀ x, Z x ∈ points (V.region x)) :
    Measurable fun x => inverseChart (componentChart (points (V.region x))) (Z x) := by
  have he : (fun x => inverseChart (componentChart (points (V.region x))) (Z x)) =
      fun x => MoT.S05M2.rinv (V.region x) (V.probe x) (Z x) :=
    funext fun x => V.inverse_eq x (hz x)
  rw [he]
  exact MoT.S05M2.measurable_rinv.comp (V.meas.prodMk (V.probe_meas.prodMk hZ))

theorem prime_meas {Z : X → ℂ} (hZ : Measurable Z) :
    Measurable fun x => primePreimage (componentChart (points (V.region x))) (Z x) := by
  have hn (a : ℝ) : ‖S04.circleFrom 1 a‖ = 1 := by
    unfold S04.circleFrom; rw [one_mul, Complex.norm_exp_ofReal_mul_I]
  exact P106.circleFrom_cont.measurable.comp (P106.first_meas
    (fun x => (V.chart x).cont.comp P106.circleFrom_cont.continuousOn
      (fun a _ => mem_closedBall_zero_iff.2 (hn a).le))
    (fun a _ => V.chart_meas measurable_const (fun _ => (hn a).le)) hZ)

end RegionSamples
end CriticalFK.P474
