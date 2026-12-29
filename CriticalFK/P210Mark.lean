import CriticalFK.P210Flank
import CriticalFK.P210Tree
import CriticalFK.P202OneLayer
import CriticalFK.S10Checks
import IGBlueprint.Lib.N29_2ChartPullback
import IGBlueprint.Lib.N1_1LiftMeas
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.Hydro
import SupercriticalConformalCovariance.Reversal.Inverse

/-! P210 (Lemma 6.5): the field of the half-plane which belongs to a pair of ends is jointly measurable in the
pair and the field, and has the law of the root for every pair. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P210
open IGBlueprint IGBlueprint.Lib CriticalFK.S10 CriticalFK.S10.Chord
open SupercriticalConformalCovariance (IsConformalBijection)
attribute [local instance] PathMeasurable.sph_borel

/-- Two different points of the boundary. -/
abbrev Ends (U : Window) : Type := {e : Sph × Sph // e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2}

/-- The chart of a pair. -/
abbrev Fe {U : Window} (e : Ends U) : SphereMap := chordChart U e.1.1 e.1.2

theorem meas_ends (U : Window) : MeasurableSet {e : Sph × Sph | e.1 ∈ frontier (onSphere U) ∧ e.2 ∈ frontier (onSphere U) ∧ e.1 ≠ e.2} := by
  have h1 : MeasurableSet (frontier (onSphere U)) := isClosed_frontier.measurableSet
  have h2 : MeasurableSet {e : Sph × Sph | e.1 = e.2} := by
    have : SecondCountableTopology Sph := CurveBorel.sph_secondCountable
    exact isClosed_diagonal.measurableSet
  exact (measurable_fst h1).inter ((measurable_snd h1).inter h2.compl)

theorem comp_on {T A B : Type} [MeasurableSpace T] [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    {f : A → B} {s : Set A} (hf : ContinuousOn f s) {p : T → A} (hp : Measurable p) (hs : ∀ t, p t ∈ s) : Measurable fun t => f (p t) :=
  (continuousOn_iff_continuous_domRestrict.1 hf).measurable.comp (hp.subtype_mk (h := hs))

section
variable {U : Window} (hU : IsJordanWindow U)
include hU

theorem fe_strip (e : Ends U) : StripChart (Fe e) (onSphere U) e.1.1 e.1.2 := chordChart_strip hU.1 e.2.1 e.2.2.1 e.2.2.2

theorem fe_conf (e : Ends U) : IsConformalBijection (localCoord (Fe e)) (points hWin) (points U) :=
  Hydro.isConformalBijection_localCoord (fe_strip hU e).1.1.1

theorem adm : LQGMetric.ZBAdmissible U := LQGMetric.zbAdmissible_of_isBounded hU.2

/-- The coordinate in the disk of a point of the boundary. -/
theorem meas_X {T : Type} [MeasurableSpace T] {p : T → Sph} (hp : Measurable p) (hT : ∀ t, p t ∈ frontier (onSphere U)) :
    Measurable fun t => value (InverseOn (baseChart U) (closure disc) (p t)) := by
  obtain ⟨h1, h2⟩ := baseChart_spec hU.1
  have hc := N14_1.continuousOn_inverseOn (isClosed_closure.isCompact (s := closure disc)) h1.2 h2
  refine N1_1.measurable_value.comp (comp_on hc hp fun t => ?_)
  obtain ⟨z, h3, h4⟩ := baseChart_surj hU.1 (frontier_subset_closure (hT t))
  exact ⟨z, h3, h4⟩

/-- The value of the chart at a point depends measurably on the pair. -/
theorem meas_fe {z : ℂ} (hz : z ∈ points hWin) : Measurable fun e : Ends U => localCoord (Fe e) z := by
  have hx := meas_X hU (T := Ends U) (measurable_subtype_coe.fst) fun e => e.2.1
  have hy := meas_X hU (T := Ends U) (measurable_subtype_coe.snd) fun e => e.2.2.1
  set X : Ends U → ℂ := fun e => value (InverseOn (baseChart U) (closure disc) e.1.1) with hX
  set Y : Ends U → ℂ := fun e => value (InverseOn (baseChart U) (closure disc) e.1.2) with hY
  have hT : Measurable fun e => chordShift (X e) (Y e) := by
    unfold chordShift
    exact measurable_const.mul (measurable_const.sub (hy.mul (Complex.continuous_conj.measurable.comp hx)))
  have hw : Measurable fun e => pt (Y e + (X e - Y e) * chordShift (X e) (Y e) / (z + chordShift (X e) (Y e))) :=
    OnePoint.continuous_coe.measurable.comp (hy.add (((hx.sub hy).mul hT).div (measurable_const.add hT)))
  have hz' : 0 < z.im := hz
  have key : ∀ e : Ends U, discChord (X e) (Y e) (pt z) = pt (Y e + (X e - Y e) * chordShift (X e) (Y e) / (z + chordShift (X e) (Y e))) ∧
      discChord (X e) (Y e) (pt z) ∈ disc := fun e => by
    obtain ⟨a, ha, e1, e1'⟩ := baseChart_inverse hU.1 e.2.1
    obtain ⟨b, hb, e2, e2'⟩ := baseChart_inverse hU.1 e.2.2.1
    have hab : a ≠ b := by rintro rfl; exact e.2.2.2 (e1'.symm.trans e2')
    have e3 : X e = a := e1
    have e4 : Y e = b := e2
    rw [e3, e4]
    exact ⟨discChord_pt (shift_ne ha hb hab hz'.le), (discChord_chart ha hb hab).1.1.2.2.1.mapsTo (mem_image_of_mem _ hz)⟩
  have h5 := N1_1.measurable_value.comp (comp_on (baseChart_spec hU.1).1.2 hw fun e => (key e).1 ▸ subset_closure (key e).2)
  convert h5 using 1
  funext e
  show value (chordChart U e.1.1 e.1.2 (pt z)) = value (baseChart U _)
  rw [chordChart, ite_eq_left hU.1, ← (key e).1]; rfl

variable (c : ℝ)

/-- The field of the pair in the half-plane. -/
def pe {U : Window} (c : ℝ) (p : Fld U × Ends U) : HField := pullAdd hWin (localCoord (Fe p.2)) (fun _ => -(c * heightGap)) p.1

theorem meas_pe : Measurable (pe (U := U) c) :=
  N29_2.measurable_pullAdd_chartFamily (fun e => localCoord (Fe e)) (fun _ _ => -(c * heightGap)) (fun e => (fe_conf hU e).1)
    (fun e => (fe_conf hU e).2.injOn) (fun e => (fe_conf hU e).2.mapsTo) (fun _ hz => meas_fe hU hz) (fun _ => continuousOn_const)
    (fun _ _ => measurable_const)

/-- **The field of the pair has the law of the root.** -/
theorem pe_law (e : Ends U) : (gffLaw U fun _ => c * heightGap).map (fun h => pe c (h, e)) = Ty.root.law := by
  have hf := fe_conf hU e
  have hg := SupercriticalConformalCovariance.Reversal.inverse_conformal (U := hWin) (V := U) hf
  have hl : ∀ z ∈ points hWin, Function.invFunOn (localCoord (Fe e)) (points hWin) (localCoord (Fe e) z) = z := fun z hz =>
    hf.2.injOn.leftInvOn_invFunOn hz
  have hr : ∀ z ∈ points U, localCoord (Fe e) (Function.invFunOn (localCoord (Fe e)) (points hWin) z) = z := fun z hz =>
    Function.invFunOn_eq (hf.2.surjOn hz)
  have h1 := N35_3.hasLawOn_pullAdd (m := fun _ => c * heightGap) (g := fun _ => -(c * heightGap)) (adm hU) (LQGMetric.zbAdmissible_of_subset_H (U := hWin) subset_rfl) hf
    (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn hWin.isOpen hf.1 hf.2.injOn hz)
    (fun z hz => hg.2.mapsTo hz) hl hr (fun z hz => (hf.1 z hz).differentiableAt (hWin.isOpen.mem_nhds hz))
    (fun z hz => (hg.1 z hz).differentiableAt (U.isOpen.mem_nhds hz)) continuousOn_const continuousOn_const
  have h2 := h1.2
  simp only [add_neg_cancel] at h2
  exact h2

end
end CriticalFK.P210
