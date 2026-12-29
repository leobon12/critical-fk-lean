import CriticalFK.P928Plan
import CriticalFK.P474AuxFields

/-! Charts of recorded children are conformal or zero, for every sample. So the
auxiliary field of a child is Borel in the recorded chart: no regularity of the
trace is used, nor values of the chart outside of the open disk. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P975
open S05 P474

/-- Conformal into the disk, or the zero fallback. -/
def Fine (f : ℂ → ℂ) : Prop := Conf f dWin dWin ∨ f = fun _ => 0

theorem points_disk : points dWin = IGBlueprint.D := Metric.isOpen_ball.interior_eq

theorem fine_component {U : Set ℂ} (hU : U ⊆ IGBlueprint.D) : Fine (componentChart U) := by
  unfold componentChart
  split_ifs with h
  · left
    have hf := h.choose_spec.1
    have he := P112.radial_ball h.choose
    refine ⟨?_, ?_, ?_⟩
    · rw [points_disk]; exact hf.1.congr he
    · rw [points_disk]; exact hf.2.injOn.congr he.symm
    · rw [points_disk]; exact (hf.2.mapsTo.mono_right hU).congr he.symm
  · exact Or.inr rfl

theorem fine_child {γ : ℝ} {d : MarkedD} {g : Geometry} {n : ℕ} {ch : PinchDisk S05.D}
    (h : (pinchRun γ d g).offspring n = some ch) : Fine ch.chart := by
  change (rawCut γ d g n).map (pinchChild γ d g) = some ch at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
  unfold rawCut at hc
  dsimp only at hc
  split at hc
  · cases hc
    exact fine_component ((connectedComponentIn_subset _ _).trans sdiff_subset)
  · cases hc

theorem zero_mem : (0 : ℂ) ∈ points dWin := by
  rw [points_disk]; exact Metric.mem_ball_self one_pos

theorem half_mem : (1 / 2 : ℂ) ∈ points dWin := by
  rw [points_disk]
  change (1 / 2 : ℂ) ∈ Metric.ball 0 1
  rw [mem_ball_zero_iff]; norm_num

theorem conf_of_ne {f : ℂ → ℂ} (h : Fine f) (hn : f 0 ≠ f (1 / 2)) : Conf f dWin dWin :=
  h.resolve_right fun he => hn (by rw [he])

theorem zero_of_eq {f : ℂ → ℂ} (h : Fine f) (he : f 0 = f (1 / 2)) : f = fun _ => 0 :=
  h.resolve_left fun hc => by
    have := hc.inj zero_mem half_mem he
    norm_num at this

/-- The pullback of the auxiliary field by a recorded chart. -/
theorem pull_meas {X : Type} [MeasurableSpace X] {f : X → ℂ → ℂ} (hf : Measurable f)
    (hF : ∀ x, Fine (f x)) {J : X → Fld dWin} (hJ : Measurable J) :
    Measurable fun x => pullAdd dWin (f x) (fun _ => 0) (J x) := by
  have hz (z : ℂ) : Measurable fun x => f x z := (measurable_pi_apply z).comp hf
  let S : Set X := {x | f x 0 = f x (1 / 2)}
  have hS : MeasurableSet S := measurableSet_eq_fun (hz _) (hz _)
  refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
  · convert (measurable_const (a := Classical.epsilon (fun _ : Fld dWin => False))) using 1
    funext x
    change pullAdd dWin (f x) _ _ = _
    rw [zero_of_eq (hF x) x.property]
    exact pullAdd_const ⟨0, zero_mem⟩ _ _ _
  · have hc (x : ↥Sᶜ) : Conf (f x) dWin dWin := conf_of_ne (hF x) x.property
    have hm := IGBlueprint.Lib.N29_2.measurable_pullAdd_chartFamily
      (fun x : ↥Sᶜ => f x) (fun _ _ => (0 : ℝ))
      (fun x => (hc x).1) (fun x => (hc x).inj) (fun x => (hc x).maps)
      (fun z _ => (hz z).comp measurable_subtype_coe)
      (fun _ => continuous_const.continuousOn) (fun _ _ => measurable_const)
    exact hm.comp ((hJ.comp measurable_subtype_coe).prodMk measurable_id)

end CriticalFK.P975
