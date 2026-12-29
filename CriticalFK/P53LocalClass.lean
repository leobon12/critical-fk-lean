import CriticalFK.S01StatementsTransfer
import CriticalFK.P02Normalization
import MoT.S03S2F
import MoT.S03S2G
import MoT.S03S2H
import MoT.S03A9AD

/-! The pinned local absolute-continuity class embeds into the library's
local GFF class. Only a random constant is restored in this argument. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P53
open S01 MoT.Anc MoT.S03S2

theorem measurable_pin {U : Window} (ρ : Test U) : Measurable (pin ρ) :=
  P02.measurable_centered ρ

theorem shift_pin {U : Window} (ρ : Test U) (h : Fld U) :
    shift (pin ρ h) (h ρ) = h := P02.shift_centered ρ h

theorem wholePlane_locGFF : LocGFF ⊤ wholePlaneLaw :=
  loc_pinned .plane MoT.S03F1.circ_pin.1

theorem pinnedReference_locGFF (U : Window) (ρ : Test U) :
    LocGFF U (pinnedReference U ρ) := by
  haveI : IsProbabilityMeasure wholePlaneLaw := by unfold wholePlaneLaw; infer_instance
  have hr := Lib.N2_3R.measurable_restrictField (show U ≤ ⊤ from le_top)
  exact locGFF_add' hr.aemeasurable
    (fun _ => ((LQGMetric.measurable_distOn_apply ρ).comp hr).neg)
    (fun _ => continuousOn_const) (loc_rest le_top wholePlane_locGFF)

theorem pinnedAC_locGFF {U V : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P]
    {ρ : Test V} (h : PinnedAC P V ρ) :
    LocGFF V (P.map (restrictField V)) := by
  have hr := Lib.N2_3R.measurable_restrictField h.1
  have hp := (measurable_pin ρ).comp hr
  have H := loc_mono (pinnedReference_locGFF V ρ) h.2.2
  have H' := locGFF_add' hp.aemeasurable
    (u := fun k _ => restrictField V k ρ)
    (fun _ => (LQGMetric.measurable_distOn_apply ρ).comp hr)
    (fun _ => continuousOn_const) H
  convert H' using 2
  funext k
  exact (shift_pin ρ (restrictField V k)).symm

theorem locGFF_glue {U : Window} {P : Measure (Fld U)} {V : ℕ → Window}
    (hVU : ∀ n, V n ≤ U) (hcover : points U ⊆ ⋃ n, points (V n))
    (H : ∀ n, LocGFF (V n) (P.map (restrictField (V n)))) : LocGFF U P := by
  choose z r hsub hcov hdom using H
  let e : ℕ ≃ ℕ × ℕ := (Denumerable.eqv (ℕ × ℕ)).symm
  refine ⟨fun k => z (e k).1 (e k).2, fun k => r (e k).1 (e k).2,
    fun k => (hsub _ _).trans (hVU _), ?_, fun k => ?_⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcover hx)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov n hn)
    exact mem_iUnion.2 ⟨e.symm (n, j), by simpa using hj⟩
  · have hb : ballW (z (e k).1 (e k).2) (r (e k).1 (e k).2) ≤ V (e k).1 :=
      Metric.ball_subset_closedBall.trans (hsub _ _)
    have hd := hdom (e k).1 (e k).2
    rw [Measure.map_map (Lib.N2_3R.measurable_restrictField hb)
      (Lib.N2_3R.measurable_restrictField (hVU _))] at hd
    convert hd using 2
    funext h
    exact (rest_rest hb (hVU _) h).symm

theorem localAC_locGFF {U : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P]
    (H : LocalAC U P) : LocGFF U P := by
  obtain ⟨V, ρ, hcover, h⟩ := H
  have hVU : ∀ n, V n ≤ U := fun n x hx => by
    change x ∈ points U
    rw [hcover]
    exact mem_iUnion.2 ⟨n, hx⟩
  refine locGFF_glue hVU hcover.subset fun n => ?_
  by_cases hn : (points (V n)).Nonempty
  · exact pinnedAC_locGFF (h n hn).1
  · exact locGFF_of fun z hz => False.elim (hn ⟨z, hz⟩)

theorem localAC_areaGood {U : Window} {P : Measure (Fld U)} [IsProbabilityMeasure P]
    (H : LocalAC U P) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∀ᵐ h ∂P, MoT.Sk03.AreaGood γ h :=
  MoT.S03A9A.area_good hγ (localAC_locGFF H)

end CriticalFK.P53
