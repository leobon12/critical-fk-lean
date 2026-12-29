import CriticalFK.I01StatementsOrdinaryVersions
import CriticalFK.I01StatementsOrdinaryFields
import CriticalFK.P313Borel
import CriticalFK.P46ChartReads
import CriticalFK.P348Loc

/-! P519: the countable profile vector and the two retained fields of the ordinary
experiment are Borel (pp. 127-128, 148-150, 156). -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P519
open I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem state_measurable (x : OrdinaryData Ω) (hx : Measurable x.limit) :
    Measurable x.state :=
  P46.measurable_resampledState.comp (hx.fst.fst.fst.prodMk hx.fst.snd)

theorem field_measurable (x : OrdinaryData Ω) (hx : Measurable x.limit)
    (hh : Measurable x.height) : Measurable x.field := by
  have h1 : Measurable fun ω => (x.state ω).1 :=
    continuous_fst.measurable.comp (state_measurable x hx)
  exact P02.measurable_shift.comp (((P11.measurable_localField 2).comp h1).prodMk hh)

/-- Distributions on an empty window vanish: every test is zero. -/
theorem fld_subsingleton {U : Window} (hU : ¬ (points U).Nonempty) : Subsingleton (Fld U) := by
  refine ⟨fun a b => DFunLike.ext _ _ fun φ => ?_⟩
  have hφ : φ = 0 := by
    apply DFunLike.ext
    intro z
    have hz : z ∉ (U : Set ℂ) := fun h => hU ⟨z, h⟩
    exact image_eq_zero_of_notMem_tsupport fun h => hz (φ.tsupport_subset h)
  rw [hφ, map_zero, map_zero]

/-- The scalar pullback is Borel for every window, also for the empty one. -/
theorem pull_measurable {W U : Window} {f : ℂ → ℂ} (hf : MoT.Conf f U W) :
    Measurable (S10.scalarPullback W U f) := by
  by_cases hU : (points U).Nonempty
  · exact P348.measurable_pull hU hf
  · have := fld_subsingleton hU
    have : Subsingleton (S10.LocalAuxiliaryField U) :=
      ⟨fun a b => Quot.induction_on₂ a b fun h k => congrArg _ (Subsingleton.elim h k)⟩
    exact measurable_of_subsingleton_codomain _

theorem zoom_conf (U : Window) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    MoT.Conf (fun w => z + r * w) U ⊤ := by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨by fun_prop, ?_, fun _ _ => trivial⟩
  intro a _ b _ h
  exact mul_left_cancel₀ h0 (add_left_cancel h)

theorem zoomPair_measurable (U : Window) (z : ℂ) {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    Measurable fun p : PlaneField × S10.AuxiliaryField => S15.zoomPair U z r τ p.1 p.2 := by
  refine Measurable.prodMk ?_ ?_
  · exact P02.measurable_shift.comp
      (((MoT.S03F1.measurable_comp (zoom_conf U z hr)).comp measurable_fst).prodMk
        measurable_const)
  · exact (pull_measurable (zoom_conf U z hr)).comp
      ((P200.Aux.measurable_part ⊤).comp measurable_snd)

/-- Countable ordinary profile vector. No hypotheses. -/
theorem OrdinaryProfilesMeasurable_of : I01.OrdinaryProfilesMeasurable := by
  intro Ω _ x hx ξ i
  exact P313.U7_4_envelope_Borel_of Ω _ (fun ω => x.observations ξ i ω)
    (fun j q k => hx.2.2.2.2.2.2.2.2.2.1 ξ i j q k)

theorem regionProfiles_measurable (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x)
    (ξ : ℝ) (V : Set ℂ) (i : ℤ) : Measurable fun ω => regionProfiles x ξ V ω i := by
  have h := OrdinaryProfilesMeasurable_of Ω x hx ξ i
  exact (Measurable.of_eval fun q => (measurable_pi_apply _).comp h.fst).prodMk
    (Measurable.of_eval fun q => (measurable_pi_apply _).comp h.snd)

theorem fields_measurable (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x) :
    Measurable (ordinaryFields x) :=
  ((field_measurable x hx.2.2.2.1 hx.2.2.2.2.1).comp measurable_fst).prodMk measurable_snd.fst

theorem retained_measurable (x : OrdinaryData Ω) (hx : IsOrdinaryExtraction x)
    (ξ : ℝ) (U : Window) (s : S15.Shell) (hs : 0 < s.radius) :
    Measurable (retainedOrdinary x ξ U s) :=
  ((zoomPair_measurable U s.center hs 0).comp (fields_measurable x hx)).prodMk
    ((regionProfiles_measurable x hx ξ _ 0).comp measurable_fst)

/-- Joint protected versions. No hypotheses. -/
theorem OrdinaryRetainedMeasurable_of : I01.OrdinaryRetainedMeasurable := fun _ _ x hx =>
  ⟨fields_measurable x hx, fun ξ _ s hs =>
    ⟨retained_measurable x hx ξ _ s hs, retained_measurable x hx ξ _ s hs⟩⟩

#print axioms OrdinaryProfilesMeasurable_of
#print axioms OrdinaryRetainedMeasurable_of
end CriticalFK.P519
