import CriticalFK.P1493Mesh
import CriticalFK.P1493Walk
import CriticalFK.P579Plan
import CriticalFK.P548Index
import CriticalFK.P524Final
import CriticalFK.P1416
import CriticalFK.P1437
import CriticalFK.P546Chart
import CriticalFK.P372Paths

/-! P1493: `P579.GapPorts`, open ports and small mesh for one ordinary sphere. If the ports were closed
with cost `n A` along bad sizes, take an ordinary extraction of these sizes in the units `A`. Its upper
factor is finite, a curve of finite length joins the ports in the region, and the upper comparison gives
walks of cost `O(A)` for almost every sample, against the measurable bad events. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1493
open I01 P579

/-- A finite upper factor and a curve of finite length give walks of cost `O(A)` between the ports. -/
theorem crossing_eventually {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    (hC : (z.val.comparison ξ D).C 0 < ∞) {A B V : Set prototypeChart.1}
    (hA : IsOpen A) (hAn : A.Nonempty) (hAV : A ⊆ V) (hB : IsOpen B) (hBn : B.Nonempty) (hBV : B ⊆ V)
    (hV : IsOpen V) (hVc : IsPreconnected V) (hAB : Disjoint A B) :
    ∀ᵐ ω ∂z.val.law, ∃ K : ℝ, ∀ᶠ n in atTop, Crossing A B V (K * z.val.unit n) (z.val.finite 0 n ω) := by
  rw [ordinary_upperOptimum] at hC
  obtain ⟨_, ⟨C, rfl, hup⟩, -⟩ := sInf_lt_iff.1 hC
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  filter_upwards [hup, P546.length_metric P1437.sphere_area_input z.property.1 hD] with ω h1 h2
  obtain ⟨γ, h0, h1', hγ, hl⟩ := P372.exists_finite_curve h2 hV hVc (hAV ha) (hBV hb)
  have hne : ∃ s t, γ s ≠ γ t := ⟨0, 1, by
    rw [h0, h1']; rintro rfl; exact Set.disjoint_left.1 hAB ha hb⟩
  have hfol := P372.strictlyFollows_oneTube hA hB hV (p := γ) (h0 ▸ ha) (h1' ▸ hb) hγ
  have hM : (C : ℝ≥0∞) * P02.curveLength (z.val.metric ξ D ω) γ + (1 : ℝ≥0) < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hl, ENNReal.coe_lt_top⟩
  refine ⟨((C : ℝ≥0∞) * P02.curveLength (z.val.metric ξ D ω) γ + (1 : ℝ≥0)).toReal, ?_⟩
  filter_upwards [h1 γ hne hl _ hfol 1 one_pos] with n hn
  obtain ⟨w, hw, hf, hc⟩ := hn
  obtain ⟨f0, f1, f2⟩ := P372.follows_oneTube hf
  refine ⟨w, hw, f0, f1, range_subset_iff.2 f2, ?_⟩
  have hu : 0 < z.val.unit n := z.property.1.2.2.1 n
  have hc' : ENNReal.ofReal ((w.steps.length : ℝ) / (z.val.unit n * S18.weight ξ.val 0)) ≤ _ := hc
  rw [S18.weight_zero, mul_one] at hc'
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hM.ne).1 hc'
  exact (div_le_iff₀ hu).1 h3

theorem ports_tight (hex : OrdinaryExtractionExists) (hs : OrdinaryShortcutInput)
    (hl : QuantileLevelChange) (h98 : L9_8) (u : PortRegion) (hu : u.Valid) (η : ℝ≥0) (hη : 0 < η) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ j : ℕ in atTop, ordinaryLaw ((2:ℝ)^j) {z | ¬ Port z u (b * I01.A j)} ≤ η := by
  obtain ⟨A, B, V, hA, hAn, hAV, hB, hBn, hBV, hV, hVc, hAB, mA, mB, mV⟩ := chart_ports hu
  obtain ⟨ξ, D, hD⟩ := P01.exists_critical_metric
  have hv : WindingQuantiles := P520.WindingQuantiles_of P502.PrimalReaders_of hex
  have hb := P524.U9_6b_of h98 hex hs
  have hc := P524.U9_6c_of hs hv hl h98 hex hb
  by_contra hcon
  push Not at hcon
  obtain ⟨j, hj, hbad⟩ := extraction_forall_of_frequently (P := fun n j =>
      (η : ℝ≥0∞) < ordinaryLaw ((2:ℝ)^j) {z | ¬ Port z u (n * I01.A j)}) fun n => by
    simpa only [Filter.Frequently, not_not, not_lt] using hcon n (Nat.cast_nonneg n)
  obtain ⟨Ω, _, x, r, hr, hidx, hunit, hx, ht⟩ := hex j (I01.A ∘ j) hj fun n => S18.A_pos ..
  let z : OrdinaryExtractions Ω := ⟨x, hx, ht⟩
  have hden : (z.val.passage ξ.val 0).denominator =
      fun k => quantileSequence fixedLevels (z.val.index k) := by
    funext k
    change x.unit k * S18.weight ξ.val 0 = I01.A (x.index k)
    simp only [hunit, hidx, Function.comp_apply, S18.weight_zero, mul_one]
  have hdiv : (z.val.passage ξ.val 0).DivergingUnits := by
    rw [S17.PassageData.DivergingUnits, hden]
    exact (P1416.Gap3_of hex fixedLevels fixedLevels_positive).comp hx.1.tendsto_atTop
  have hC := P1423.Gap3_of hs hv hl fixedLevels fixedLevels_positive ξ D hD Ω z hdiv hden
    (P548.boundedBackward hb hc fixedLevels_positive hD hx.1.tendsto_atTop)
  obtain ⟨n, hn⟩ := tends_of_extraction
    (F := fun n => {y | ¬ Crossing A B V (n * I01.A (j n)) y})
    (fun n => (crossing_measurable hA hB hV _).compl) hη x hx hidx (by
      filter_upwards [crossing_eventually z hD hC hA hAn hAV hB hBn hBV hV hVc hAB] with ω ⟨K, hK⟩
      filter_upwards [hK, (tendsto_natCast_atTop_atTop.comp hr.tendsto_atTop).eventually
        (eventually_ge_atTop K)] with n ⟨w, h1, h2, h3, h4, h5⟩ hKn
      refine not_not.2 ⟨w, h1, h2, h3, h4, h5.trans ?_⟩
      have h6 : z.val.unit n = I01.A (j (r n)) := congrFun hunit n
      rw [h6]
      exact mul_le_mul_of_nonneg_right hKn (S18.A_pos ..).le)
  have hsub : {y : PalmSample | ¬ Port y u ((r n : ℕ) * I01.A (j (r n)))} ⊆
      {y | ¬ Crossing A B V ((r n : ℕ) * I01.A (j (r n))) y} :=
    fun y hy hcr => hy (port_of_crossing hAB mA mB mV hcr)
  exact absurd ((hbad (r n)).trans_le (measure_mono hsub)) (not_lt.2 hn.le)

/-- `P579.GapPorts` from four named earlier statements. -/
theorem GapPorts_of (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hs : CriticalFK.I01.OrdinaryShortcutInput) (hl : CriticalFK.I01.QuantileLevelChange)
    (h98 : CriticalFK.I01.L9_8) : CriticalFK.P579.GapPorts :=
  ⟨fun u hu η hη => ports_tight hex hs hl h98 u hu η hη, fun ε hε η hη => mesh_tight hex ε hε η hη⟩

end CriticalFK.P1493
#print axioms CriticalFK.P1493.GapPorts_of
