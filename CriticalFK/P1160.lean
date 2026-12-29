import CriticalFK.P1160Hole
import CriticalFK.P1160Quiet
import CriticalFK.P1115

/-! P1160: holes exist below every finite set of addresses, in the map with exactly n edges. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1160
open S07 S08 I01 P1153 P1374 P594

/-- The deterministic conditions hold at almost every sample of the exact extraction. -/
theorem exact_base (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ}
    {p : PrimaryData Ω} (hp : IsUnitPrimaryExtraction n p) :
    ∀ᵐ ω ∂p.law, Base p ω ∧ ∀ A, Good (val (p.limit ω) A) := by
  have hgood := exact_good h1 h3 hp
  obtain ⟨hn, hscale, -, -, -, -, -, -, hlab, hmesh, -, hreq, -⟩ := hp
  have hB : Tendsto (fun n : ℕ => unitScale n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (P70.B_tendsto.comp (tendsto_add_atTop_nat 1))
  have hP : Tendsto p.scale atTop atTop := by rw [hscale]; exact hB.comp hn
  filter_upwards [hgood, hlab, hmesh, hreq] with ω hG q1 q2 q3
  have node := fun a => (q1 a).2.2.2
  obtain ⟨v, hv⟩ := present_all hG []
  refine ⟨⟨hP, node, q2.2.2.2.1, fun a v hv => (node_good hG hv).life_top, (hG []).root,
    P1153.blue_limit hP hv (node []), fun a i => P1153.requested node q3 a i, fun a v hv => (node_good hG hv).free⟩, hG⟩

/-- **Strong holes** at almost every sample. -/
theorem strong_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {n : ℕ → ℕ}
    {p : PrimaryData Ω} (hp : IsUnitPrimaryExtraction n p) (c : FiniteChartCode) (hr : HasReservoir c) :
    ∀ᵐ z ∂allChartMeasure p c, (∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2) ∧ ∀ E : Finset S12.Address,
      ∃ l, (∀ e ∈ E, ¬ l <+: e) ∧ 0 < (p.limit z.1).perimeter l ∧
        ∀ᶠ j in atTop, Strong c (p.scale j) l (p.finite j z.1, z.2) := by
  have hb := exact_base h1 h3 hp
  have pp : IsProbabilityMeasure p.law := hp.2.2.2.1.1
  have hq := quiet_ae hp.2.2.2.1.2.1 (hb.mono fun ω h => h.2)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hs : ∀ᵐ z ∂limitChartMeasure p c bound, z ∈ stableChartEvent p c bound := by
    refine ae_restrict_mem ?_
    have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
      ext z; simp [stableChartEvent, eventually_atTop]
    rw [this]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (hp.2.2.1 j).1
  filter_upwards [hs, ae_restrict_of_ae hq, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hb)] with z z1 z2 z3
  have hre : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := z1.mono fun j hj => hj.2
  exact ⟨hre, fun E => strong_exists z3.1 z3.2 z2 (hre.mono fun j hj => hj.1.2.1) hr E⟩

/-- **Gap4 of P594.** -/
theorem Gap4_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P594.Gap4 := by
  intro n Ω _ x T F L hx c _ _ hr
  filter_upwards [strong_ae h1 h3 hx.1.1 c hr] with z ⟨z1, z2⟩ E
  obtain ⟨l, q1, q2, q3⟩ := z2 E
  exact ⟨l, q1, q2, (q3.and z1).mono fun j hj => hj.1.hole hj.2⟩

end CriticalFK.P1160
#print axioms CriticalFK.P1160.Gap4_of
