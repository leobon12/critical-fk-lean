import CriticalFK.P266Remark
import CriticalFK.P46PlanarCharts
import CriticalFK.P49ResamplingAlgebra
import CriticalFK.P54EndArea

/-! P1433: the marks at 0 and 1 can be exchanged, and the field is determined off 0. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P1433
open S01 ST2 MoT.S03S2

def swapIdx : Fin 3 → Fin 3 := ![1, 0, 2]
def swapMarks : Fin 3 → Sphere := fun i => standardMarks (swapIdx i)

theorem swapIdx_inj : Function.Injective swapIdx := by decide
theorem standard_distinct : DistinctMarks standardMarks := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [standardMarks, pt, pole]
theorem swap_distinct : DistinctMarks swapMarks := standard_distinct.comp swapIdx_inj

/-- The chart z ↦ 1 - z. -/
theorem swap_pt (z : ℂ) : normalizingMap swapMarks (pt z) = pt (1 - z) := by
  rw [P48.normalizingMap_eq_fractional swap_distinct (-1) 1 0 1 (by norm_num)
    (by intro i; fin_cases i <;> simp [fractional, swapMarks, swapIdx, standardMarks, pt, pole])]
  simp [fractional, pt, sub_eq_neg_add]

theorem swap_conf : MoT.Conf (fun z : ℂ => 1 - z) ⊤ ⊤ :=
  ⟨by fun_prop, fun a _ b _ h => by simpa using h, fun _ _ => trivial⟩

def swapField (h : PlaneField) : PlaneField := MoT.S03F1.comp ⊤ (fun z : ℂ => 1 - z) h

theorem swap_localField (H : HMinusOne) :
    localField 2 (recoordinate 2 H (normalizingMap swapMarks)) = swapField (localField 2 H) := by
  have ht := recoordinate_spec 2 H (normalizingMap swapMarks) (normalizingMap_spec swap_distinct).1
    ⊤ ⊤ (fun z : ℂ => 1 - z) swap_conf (fun z _ => swap_pt z)
  rw [P11.restrict_top, P11.restrict_top] at ht
  have e : (fun z : ℂ => 2 * Real.log ‖deriv (fun z : ℂ => 1 - z) z‖) = fun _ => 0 := by
    funext z
    have : deriv (fun z : ℂ => 1 - z) z = -1 := by simp
    rw [this]; simp
  rw [e] at ht
  exact P11.pullAdd_of_relation swap_conf continuousOn_const ht

theorem swap_add (h : PlaneField) {u : ℂ → ℝ} (hu : Continuous u) :
    swapField (h + regular ⊤ u) = swapField h + regular ⊤ fun z => u (1 - z) :=
  comp_add swap_conf h hu.continuousOn

/-- Exchanging two area samples does not change their law. -/
theorem marks_swap (μ : SphereProbability) :
    (threeAreaMarks (μ : Measure Sphere)).map (fun p i => p (swapIdx i)) = threeAreaMarks (μ : Measure Sphere) := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  have he : swapIdx = e := by funext i; fin_cases i <;> rfl
  rw [P49.threeAreaMarks_eq_pi, he]
  exact (measurePreserving_arrowCongr' (fun _ : Fin 3 => (μ : Measure Sphere)) (fun _ : Fin 3 => (μ : Measure Sphere)) e
    (MeasurableEquiv.refl Sphere) (fun _ => MeasurePreserving.id _)).map_eq

theorem pcrit_swap : (Pcrit : Measure State).map (fun s => resampledState s swapMarks) = (Pcrit : Measure State) := by
  have hr := P266.limit_law.1.2.2.2.2.2.2.2
  have hm : Measurable fun x : State × (Fin 3 → Sphere) => resampledState x.1 x.2 := P46.measurable_resampledState
  have hm1 : Measurable fun s : State => resampledState s swapMarks := hm.comp (measurable_id.prodMk measurable_const)
  let σ : State × (Fin 3 → Sphere) → State × (Fin 3 → Sphere) := fun x => (x.1, fun i => x.2 (swapIdx i))
  have hσ : Measurable σ := measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd)
  have hq : (stateAndMarks Pcrit).map σ = stateAndMarks Pcrit := by
    unfold stateAndMarks
    rw [P54.map_bind_eq _ hr.kernel_measurable hσ]
    congr 1
    funext s
    rw [Measure.map_map hσ measurable_prodMk_left]
    have h2 : Measurable fun (p : Fin 3 → Sphere) i => p (swapIdx i) := measurable_pi_iff.2 fun i => measurable_pi_apply _
    conv_rhs => rw [← marks_swap s.2, Measure.map_map measurable_prodMk_left h2]
    rfl
  have hs : (stateAndMarks Pcrit).map (fun x => resampledState x.1 x.2) = (Pcrit : Measure State) := hr.stationary
  calc _ = ((stateAndMarks Pcrit).map (fun x => resampledState x.1 x.2)).map (fun s => resampledState s swapMarks) := by rw [hs]
    _ = (stateAndMarks Pcrit).map (fun x => resampledState (resampledState x.1 x.2) swapMarks) := Measure.map_map hm1 hm
    _ = (stateAndMarks Pcrit).map (fun x => resampledState (σ x).1 (σ x).2) := by
        refine Measure.map_congr ?_
        filter_upwards [hr.distinct] with x hx
        have h3 : DistinctMarks fun i => x.2 (swapIdx i) := hx.comp swapIdx_inj
        have := P49.resampledState_comp x.1 hx h3
        rw [← this]
        congr 1
        funext i
        apply (normalizingMap x.2).injective
        rw [Homeomorph.apply_symm_apply]
        exact (normalizingMap_spec hx).2 _
    _ = ((stateAndMarks Pcrit).map σ).map (fun x => resampledState x.1 x.2) := (Measure.map_map hm hσ).symm
    _ = _ := by rw [hq, hs]

/-- A null set of plane fields is read off 0. -/
theorem read_off_zero {N : Set PlaneField} (hN : MeasurableSet N) : ∃ N' : Set CylinderField, MeasurableSet N' ∧
    ∀ H : HMinusOne, restrictField deletedPlane (localField 2 H) ∈ N' ↔ localField 2 H ∈ N := by
  let j : HMinusOne → CylinderField := fun H => restrictField deletedPlane (localField 2 H)
  have hj : Measurable j := (Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField 2)
  have hi : Function.Injective j := by
    intro H K h
    have e : P10.mobiusWindow 1 0 = deletedPlane := by
      ext z
      change (1 * z + 0 ≠ 0) ↔ z ∈ points deletedPlane
      rw [P50.mem_deleted, one_mul, add_zero]
    refine P10.scalar_eq_on_mobiusWindow 2 H K 0 1 1 0 (by norm_num) ?_
    rw [e]; exact h
  let : StandardBorelSpace CylinderField := LQGMetric.standardBorelSpace_distOn deletedPlane
  have he := hj.measurableEmbedding hi
  refine ⟨j '' (localField 2 ⁻¹' N), he.measurableSet_image.2 (P11.measurable_localField 2 hN), fun H => ?_⟩
  exact ⟨fun ⟨K, hK, e⟩ => hi e ▸ hK, fun h => ⟨H, h, rfl⟩⟩

/-- A bounded continuous change stays in the class of fields of norm fields. -/
theorem localField_add (H : HMinusOne) {r : ℂ → ℝ} (hr : Continuous r) (hb : ∃ C : ℝ, ∀ z, |r z| ≤ C) :
    ∃ K : HMinusOne, localField 2 K = localField 2 H + regular ⊤ r := by
  obtain ⟨R, hR⟩ := P10.regular_scalar r hr hb
  refine ⟨H + R, ?_⟩
  unfold localField
  rw [P10.scalarPlane_add, hR]
  abel

end CriticalFK.P1433
