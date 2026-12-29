import CriticalFK.P1627Move
import CriticalFK.P1604Core
import CriticalFK.P54EndArea
import CriticalFK.P54Consequences

/-! P1627: `disk_move` for the critical sphere with a Gaussian height, on windows without marks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open S01 MoT.S03S2

abbrev stateLaw : Measure (ST2.State × ℝ) := (ST2.Pcrit : Measure ST2.State).prod (gaussianReal 0 1)

/-- The field with its height. -/
def fld (p : ST2.State × ℝ) : PlaneField := shift (ST2.localField 2 p.1.1) p.2

theorem fld_meas : Measurable fld := P1604.measurable_realMap

/-- The critical area as a measure on the plane. -/
def ar (s : ST2.State) : Measure ℂ := criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))

theorem ar_meas : Measurable ar := (P52.criticalChaos_measurable l22 _).comp (P54.measurable_stateField _)

theorem ar_local (s : ST2.State) : LocalMeasure sampledPlaneWindow (ar s) := P52.criticalChaos_local _

theorem hloc : LocalAC sampledPlaneWindow sampledPlaneLaw :=
  P54.sampledPlane_localAC_of P266.limit_law.1 P1433.ends l22 P1604.l28

theorem ar_eq : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), (ar s).map pt = (s.2 : Measure ST2.Sphere) :=
  P54.puncturedArea_equals_nu P266.limit_law.1 P1433.ends l22 P1433.derivative

theorem ar_prob : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), IsProbabilityMeasure (ar s) := by
  filter_upwards [ar_eq] with s h
  have : IsProbabilityMeasure ((ar s).map pt) := by rw [h]; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff P49.measurable_pt.aemeasurable).1 this

/-- In a window without marks: the area read from the field with its height has the null sets of `ar`. -/
theorem area_null {W : Window} (hW : W ≤ sampledPlaneWindow) : ∀ᵐ p ∂stateLaw, ∀ N : Set ℂ, MeasurableSet N → N ⊆ points W →
    (criticalChaos (restrictField W (fld p)) N = 0 ↔ ar p.1 N = 0) := by
  have h := (Measure.quasiMeasurePreserving_fst (μ := (ST2.Pcrit : Measure ST2.State)) (ν := gaussianReal 0 1)).ae
    (P54.sampled_restriction l22 hloc W hW)
  filter_upwards [h] with p hp N hN hNW
  rw [fld, P02.restrictField_shift_general le_top, P52.criticalChaos_shift_null, hp, Measure.restrict_apply hN,
    inter_eq_left.2 hNW]
  rfl

theorem class_iff {W : Window} (hW : IsCompact (closure (points W))) (hWs : closure (points W) ⊆ points sampledPlaneWindow)
    (hne : (points W).Nonempty) {r : ℝ} (hr : 0 < r) (hWr : closure (points W) ⊆ Metric.ball 0 r) {A : Set (Fld W)} (hA : MeasurableSet A) :
    (∀ᵐ p ∂stateLaw, restrictField W (fld p) ∈ A) ↔ ∀ᵐ h ∂diskLaw 0 r, restrictField W h ∈ A := by
  have hρ : (∫ w, unitTest W w) = 1 := Lib.N25_2Pin.mass_unitTest hne
  have h1 := P1604.real_ac (unitTest W) hW hWs hne hρ
  have h2 := P1604.ac_real (unitTest W) hW hWs hne hρ
  have h3 := P348.height_class hr hW hWr hne (unitTest W) hρ
  have hWr' : W ≤ diskWindow 0 r := subset_closure.trans hWr
  have mR : Measurable (restrictField (U := ⊤) W) := Lib.N2_3R.measurable_restrictField le_top
  have mD : Measurable (restrictField (U := diskWindow 0 r) W) := Lib.N2_3R.measurable_restrictField hWr'
  have e1 : (∀ᵐ k ∂P1604.real.map (restrictField W), k ∈ A) ↔ ∀ᵐ p ∂stateLaw, restrictField W (fld p) ∈ A := by
    refine (ae_map_iff (p := fun k => k ∈ A) mR.aemeasurable hA).trans ?_
    rw [P1604.real]
    exact ae_map_iff (p := fun h => restrictField W h ∈ A) P1604.measurable_realMap.aemeasurable (mR hA)
  rw [← e1, ← ae_map_iff (μ := diskLaw 0 r) (p := fun k => k ∈ A) mD.aemeasurable hA]
  exact ⟨fun h => h3.2.ae_le (h2.ae_le h), fun h => h1.ae_le (h3.1.ae_le h)⟩

/-- **Replacing one area point of the sphere.** -/
theorem sphere_move {V W : Window} (hW : IsCompact (closure (points W))) (hWs : closure (points W) ⊆ points sampledPlaneWindow)
    (hVW : V ≤ W) {x₀ : ℂ} {δ : ℝ} (hδ : 0 < δ) (hB : Metric.closedBall x₀ δ ⊆ (W : Set ℂ))
    (hd : Disjoint (V : Set ℂ) (Metric.closedBall x₀ δ)) {E : Set (Fld V × ℂ)} (hE : MeasurableSet E) :
    (∀ᵐ p ∂stateLaw, ar p.1 (cut E (Metric.ball x₀ δ) (restrictField V (fld p))) = 0) ↔
      ∀ᵐ p ∂stateLaw, volume (cut E (Metric.ball x₀ δ) (restrictField V (fld p))) = 0 := by
  obtain ⟨r, hr, hWr⟩ : ∃ r : ℝ, 0 < r ∧ closure (points W) ⊆ Metric.ball 0 r := by
    obtain ⟨s, h⟩ := hW.isBounded.subset_ball 0
    exact ⟨max s 1, lt_max_of_lt_right one_pos, h.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  have hBW : Metric.ball x₀ δ ⊆ (W : Set ℂ) := Metric.ball_subset_closedBall.trans hB
  have hne : (points W).Nonempty := ⟨x₀, hBW (Metric.mem_ball_self hδ)⟩
  have hWr' : W ≤ diskWindow 0 r := subset_closure.trans hWr
  have mV : Measurable (restrictField (U := W) V) := Lib.N2_3R.measurable_restrictField hVW
  have mB : MeasurableSet (Metric.ball x₀ δ) := measurableSet_ball
  have mc : ∀ k : Fld V, MeasurableSet (cut E (Metric.ball x₀ δ) k) := fun k => measurable_prodMk_left (cut_meas hE mB)
  have m1 : MeasurableSet {k : Fld W | criticalChaos k (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0} := by
    have h1 : MeasurableSet {p : Fld V × Fld W | criticalChaos p.2 (cut E (Metric.ball x₀ δ) p.1) = 0} :=
      P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 W) P52.criticalChaos_local (cut_meas hE mB)
    exact (mV.prodMk measurable_id) h1
  have m2 : MeasurableSet {k : Fld W | volume (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0} :=
    (measurable_measure_prodMk_left ((mV.prodMap measurable_id) (cut_meas hE mB))) (measurableSet_singleton 0)
  have c1 := class_iff hW hWs hne hr hWr m1
  have c2 := class_iff hW hWs hne hr hWr m2
  have key := disk_move hr hδ (hBW.trans hWr') (hVW.trans hWr') hd hE
  have e3 : (∀ᵐ p ∂stateLaw, ar p.1 (cut E (Metric.ball x₀ δ) (restrictField V (fld p))) = 0) ↔
      ∀ᵐ p ∂stateLaw, restrictField W (fld p) ∈ {k : Fld W | criticalChaos k (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0} := by
    refine eventually_congr ?_
    filter_upwards [area_null (subset_closure.trans hWs)] with p hp
    rw [rest_rest hVW le_top]
    exact (hp _ (mc _) (inter_subset_right.trans hBW)).symm
  have e4 : (∀ᵐ h ∂diskLaw 0 r, restrictField W h ∈ {k : Fld W | criticalChaos k (cut E (Metric.ball x₀ δ) (restrictField V k)) = 0}) ↔
      ∀ᵐ h ∂diskLaw 0 r, criticalChaos h (cut E (Metric.ball x₀ δ) (restrictField V h)) = 0 := by
    refine eventually_congr ?_
    filter_upwards [((l22 _ _ (P52.disk_probability 0 hr) (P52.disk_localAC 0 hr)).2.1 W hWr').2] with h hh
    rw [rest_rest hVW hWr', hh, Measure.restrict_apply (mc _),
      inter_eq_left.2 (show cut E (Metric.ball x₀ δ) (restrictField V h) ⊆ points W from inter_subset_right.trans hBW)]
  rw [e3, c1, e4, key]
  refine Iff.trans (eventually_congr (ae_of_all _ fun h => ?_)) (c2.symm.trans (eventually_congr (ae_of_all _ fun p => ?_)))
  · change _ ↔ volume (cut E _ (restrictField V (restrictField W h))) = 0
    rw [rest_rest hVW hWr']
  · change volume (cut E _ (restrictField V (restrictField W (fld p)))) = 0 ↔ _
    rw [rest_rest hVW le_top]

end CriticalFK.P1627
#print axioms CriticalFK.P1627.sphere_move
