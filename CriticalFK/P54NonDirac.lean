import CriticalFK.P54Consequences
import MoT.S03J1A
import IGBlueprint.Lib.N80_5FinJnExc2
import IGBlueprint.Lib.N76_1LogCov

/-! Nondegeneracy forced by local absolute continuity of pinned fields. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01 MoT.S03F1

theorem exists_neutral_positive_variance (U : Window)
    (hb : Bornology.IsBounded (points U)) (hne : (points U).Nonempty) :
    ∃ ψ : Test U, (∫ z : ℂ, ψ z) = 0 ∧ 0 < pair kerC ψ ψ := by
  obtain ⟨φ, hφ⟩ := P40.exists_pin U hne
  let ψ := dirTest φ
  have hψ : ∃ z, ψ z ≠ 0 := by
    by_contra! hz
    have hzero : ∀ z, φ z = 0 := by
      intro z
      rw [← MoT.S03J1.green φ z]
      simp only [show ∀ w, dirTest φ w = 0 from hz, mul_zero, integral_zero]
    have : (∫ z : ℂ, φ z) = 0 := by simp only [hzero, integral_zero]
    linarith
  have hadm := LQGMetric.zbAdmissible_of_isBounded hb
  refine ⟨ψ, MoT.S03J1.int_dir φ, ?_⟩
  rw [pair_logCov]
  exact (IGBlueprint.Root80_5.variance_pos hadm hne hψ).trans_le
    (Lib.N76_1LogCov.variance_le hadm ψ (MoT.S03J1.int_dir φ)).2

theorem pinnedReference_null_fiber (U : Window)
    (hb : Bornology.IsBounded (points U)) (hne : (points U).Nonempty)
    (ρ : Test U) :
    ∃ ψ : Test U, ∀ x : ℝ, pinnedReference U ρ {h | h ψ = x} = 0 := by
  obtain ⟨ψ, hψ, hv⟩ := exists_neutral_positive_variance U hb hne
  let Ψ : Test (⊤ : Window) := asTest ⊤ ψ
  have hext : (Ψ : ℂ → ℝ) = ψ := funext (asTest_apply le_top ψ)
  have hΨ : Ψ ∈ neutral ⊤ := by
    change (∫ z : ℂ, Ψ z) = 0
    rw [hext]
    exact hψ
  have hv' : 0 < pair kerC Ψ Ψ := by rw [hext]; exact hv
  have hg := (isFree_iff_gau.mp
    ((free_plane_iff measurable_id).mpr P40.wholePlaneLaw_normalized.1)).law
    (ker_kerC ⊤) hΨ
  have hp (h : PlaneField) : pin ρ (restrictField U h) ψ = h Ψ := by
    rw [pin, P02.shift_apply, hψ, mul_zero, add_zero, restrict_eval le_top]
  have hlaw : (pinnedReference U ρ).map (fun h => h ψ) =
      gaussianReal 0 (pair kerC Ψ Ψ).toNNReal := by
    rw [pinnedReference, Measure.map_map (measurable_eval ψ)
      (P40.measurable_pin_restrict le_top ρ)]
    simpa only [Function.comp_def, hp, id_eq] using hg.2
  haveI := nullSingletonClass_gaussianReal (μ := 0)
    (show (pair kerC Ψ Ψ).toNNReal ≠ 0 from ne_of_gt (Real.toNNReal_pos.mpr hv'))
  refine ⟨ψ, fun x => ?_⟩
  have hzero : ((pinnedReference U ρ).map (fun h => h ψ)) {x} = 0 := by
    rw [hlaw]
    exact measure_singleton x
  rw [Measure.map_apply (measurable_eval ψ) (measurableSet_singleton x)] at hzero
  exact hzero

theorem pinnedAC_ne_dirac {U V : Window} {P : Measure (Fld U)} {ρ : Test V}
    (h : PinnedAC P V ρ) (hne : (points V).Nonempty) (F : Fld U) :
    P ≠ Measure.dirac F := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp V.isOpen z hz
  let W : Window := ⟨Metric.ball z r, Metric.isOpen_ball⟩
  have hW : (points W).Nonempty := ⟨z, Metric.mem_ball_self hr⟩
  obtain ⟨σ, hσ⟩ := P40.exists_pin W hW
  have hp := pinnedAC_mono h hball σ hσ
  obtain ⟨ψ, hψ⟩ := pinnedReference_null_fiber W Metric.isBounded_ball hW σ
  intro hdirac
  have hz := hp.2.2 (hψ (pin σ (restrictField W F) ψ))
  rw [hdirac, Measure.map_dirac' (P40.measurable_pin_restrict hp.1 σ)] at hz
  have hm : MeasurableSet {k : Fld W | k ψ = pin σ (restrictField W F) ψ} :=
    (measurable_eval ψ) (measurableSet_singleton _)
  rw [Measure.dirac_apply' _ hm] at hz
  simpa using hz

theorem localAC_ne_dirac {U : Window} {P : Measure (Fld U)}
    (h : LocalAC U P) (hne : (points U).Nonempty) (F : Fld U) :
    P ≠ Measure.dirac F := by
  obtain ⟨V, ρ, hcover, hpin⟩ := h
  obtain ⟨z, hz⟩ := hne
  rw [hcover] at hz
  obtain ⟨n, hn⟩ := mem_iUnion.mp hz
  exact pinnedAC_ne_dirac (hpin n ⟨z, hn⟩).1 ⟨z, hn⟩ F

theorem fieldMarginal_nonDirac_of_localAC
    (h : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ∀ H : ST2.HMinusOne, fieldMarginal ST2.Pcrit ≠ Measure.dirac H := by
  intro H he
  have hne : (points sampledPlaneWindow).Nonempty := by
    refine ⟨2, ?_⟩
    change (2 : ℂ) ∈ interior ({0, 1} : Set ℂ)ᶜ
    rw [IsOpen.interior_eq (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl]
    norm_num
  apply localAC_ne_dirac h hne (restrictField sampledPlaneWindow (ST2.localField 2 H))
  have hm : Measurable (fun H : ST2.HMinusOne =>
      restrictField sampledPlaneWindow (ST2.localField 2 H)) :=
    (Lib.N2_3R.measurable_restrictField le_top).comp (P11.measurable_localField 2)
  have hlaw : sampledPlaneLaw = (fieldMarginal ST2.Pcrit).map
      (fun H => restrictField sampledPlaneWindow (ST2.localField 2 H)) := by
    rw [fieldMarginal, Measure.map_map hm continuous_fst.measurable]
    rfl
  rw [hlaw, he, Measure.map_dirac' hm]

theorem nondegenerate_of_localAC (h : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ST2.Nondegenerate ST2.Pcrit :=
  nondegenerate_of_fieldMarginal ST2.Pcrit (fieldMarginal_nonDirac_of_localAC h)

end CriticalFK.P54
