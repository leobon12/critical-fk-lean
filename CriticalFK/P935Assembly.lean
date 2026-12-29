import CriticalFK.P935End

/-! P935 (7): `Step → Coupling`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616
open ST3 (LoopCollection)

local instance : PolishSpace LoopCollection := ST3.collection_polish
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

theorem core_std : StandardBorelSpace Core := inferInstance
theorem ball_sigma (ht : E1_twoEnded) : SigmaFinite ballLaw := by
  have := twoEnded_sigma ht
  unfold ballLaw; infer_instance

theorem core_mass_meas : Measurable fun x : Core => S49.mass 2 x.1 := P601.measurable_mass.comp measurable_fst
theorem ball_mass_meas : Measurable fun y : Ball => S49.mass 2 y.1 := P602.measurable_mass.comp measurable_fst
theorem ball_pos (ht : E1_twoEnded) : ∀ᵐ y ∂ballLaw, 0 < S49.mass 2 y.1 ∧ S49.mass 2 y.1 < ⊤ := by
  have := (twoEnded_sigma ht)
  exact Measure.quasiMeasurePreserving_fst.ae ht.2.2.2.1

theorem coupling_of_step (hS : Step) (ht : E1_twoEnded) : Coupling := by
  have hB := ball_sigma ht
  have hstd := core_std
  choose K hK l₀ hl₀ H using fun j : ℕ => hS (j + 1) (err j) (err j) (err j) (by positivity) ⟨err_pos j, err_lt j⟩ (err_pos j) (err_pos j)
  let l : ℕ → ℝ := fun j => min (l₀ j / 2) (1 / ((j : ℝ) + 1))
  have hl : ∀ j, l j ∈ Ioo 0 (l₀ j) := fun j => ⟨lt_min (half_pos (hl₀ j)) (by positivity), (min_le_left _ _).trans_lt (half_lt_self (hl₀ j))⟩
  choose P hfin h1 h2 h3 h4 using fun j => H j (l j) (hl j)
  let c : ℝ≥0∞ := S49.mass 2 (0 : PField)
  have hN : MeasurableSet {x : Core | S49.mass 2 x.1 = c} := core_mass_meas (measurableSet_singleton _)
  have hNP : ∀ j, P j (Prod.snd ⁻¹' {x : Core | S49.mass 2 x.1 = c}) = 0 := fun j => by
    rw [← Measure.map_apply measurable_snd hN]
    exact le_antisymm ((h2 j _).trans (disk_atom (hl j).1 c).le) zero_le
  have hne : Nonempty Core := ⟨(0, ST3.emptyCollection)⟩
  obtain ⟨κ, S, a0, a1, a2, a3, a4, a5, a6⟩ := sequence ballLaw P h1 ball_mass_meas hN ((0 : PField), ST3.emptyCollection) rfl hNP h3 (ball_pos ht) h4
  refine ⟨l, K, κ, S, a0, fun j => (hl j).1, ?_, ?_, a1, fun j => ?_, ?_, fun a ha => ?_⟩
  · exact squeeze_zero (fun j => (hl j).1.le) (fun j => min_le_right _ _) tendsto_one_div_add_atTop_nhds_zero_nat
  · refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    have := hK j; linarith
  · rw [a2 j]; exact h2 j
  · filter_upwards [a3, a5, a4] with ω b1 b2 b3
    exact ⟨fun j hj => (b1 j hj).1, b2, area_tendsto b3.2 (b2.mono fun j hj => (b1 j hj).2)⟩
  · have hgap : 0 < a⁻¹ - a := sub_pos.2 (ha.2.trans ((one_lt_inv₀ ha.1).2 ha.2))
    have hbd : ∀ᶠ j in atTop, (ENNReal.ofReal (l j ^ (-2 : ℝ)) • coreLaw (l j)) {x | S49.mass 2 x.1 ∈ areaWin a} -
        (ballLaw ⊗ₘ κ) {ω | ω ∈ S j ∧ S49.mass 2 (ω.2 j).1 ∈ areaWin a} ≤ ENNReal.ofReal ((2 * a⁻¹ + 1) * err j) := by
      filter_upwards [err_tendsto.eventually (gt_mem_nhds ha.1), err_tendsto.eventually (gt_mem_nhds hgap)] with j hj hj2
      have q0 : MeasurableSet {p : Ball × Core | S49.mass 2 p.2.1 ∈ areaWin a} := (core_mass_meas.comp measurable_snd) measurableSet_Icc
      have q1 : (ballLaw ⊗ₘ κ) {ω | ω ∈ S j ∧ S49.mass 2 (ω.2 j).1 ∈ areaWin a} = P j {p | S49.mass 2 p.2.1 ∈ areaWin a} := a6 j _ q0
      rw [tsub_le_iff_right, q1]
      refine (disk_area (hl j).1 ha.1).trans ?_
      exact loss (v := fun x : Core => S49.mass 2 x.1) ball_mass_meas (fun I hI => ball_area ht hI) ha.1 (err_pos j) hj (by linarith)
        ((h3 j).mono fun p hp => hp.2) (h4 j)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ (Eventually.of_forall fun _ => zero_le) hbd
    have := ENNReal.tendsto_ofReal (err_tendsto.const_mul (2 * a⁻¹ + 1))
    simpa using this

end CriticalFK.P935
