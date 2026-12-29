import CriticalFK.P1000Outline
import CriticalFK.P609Nst
import CriticalFK.P589Charts
import CriticalFK.P603Shift

/-! A Borel code for the sphere chart, with a fixed valid mark substituted
outside the half-plane. No measurability of the epsilon-defined pull is used. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1000
open S49 ST3 P719
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann
open IGBlueprint.Lib.HydroBdry

theorem safe_mem (w : ℂ) : P603.sw w ∈ H := P603.sw_im w

/-- The sanitized sphere chart. -/
def chart (w : ℂ) : Sph ≃ₜ Sph :=
  P612.diskChart (P603.sw w) (safe_mem w)

theorem chart_pt (w z : ℂ) : chart w (pt z) =
    if z = star (P603.sw w) then pole else
      pt (P612.rootPhase (P603.sw w) *
        (-(P603.sw w - star (P603.sw w)) * (z - star (P603.sw w))⁻¹ + 1)) := by
  change mulH _ _ (shiftH 1 (mulH _ _ (toPole _ (pt z)))) = _
  simp only [starRingEnd_apply]
  by_cases hz : z = star (P603.sw w)
  · rw [ite_eq_left hz, hz, toPole_self]
    rfl
  · rw [ite_eq_right hz, toPole_pt (sub_ne_zero.2 hz), mulH_pt, shiftH_pt, mulH_pt]

theorem measurable_chart :
    Measurable (fun w => (⟨chart w, (chart w).continuous⟩ : C(Sph, Sph))) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  change Measurable (fun w => chart w z)
  induction z using OnePoint.rec with
  | infty =>
    have he : ∀ w, chart w pole = pt (P612.rootPhase (P603.sw w)) :=
      fun w => Lib.N34_5Fin.rmob_pole (safe_mem w) (P612.rootPhase_ne (safe_mem w))
    change Measurable (fun w => chart w pole)
    simp_rw [he]
    exact OnePoint.continuous_coe.measurable.comp
      ((continuous_star.measurable.comp P603.measurable_sw).div P603.measurable_sw)
  | coe z =>
    change Measurable (fun w => chart w (pt z))
    simp_rw [chart_pt]
    have ms := continuous_star.measurable.comp P603.measurable_sw
    apply Measurable.ite (measurableSet_eq_fun measurable_const ms) measurable_const
    apply OnePoint.continuous_coe.measurable.comp
    exact (ms.div P603.measurable_sw).mul
      (((P603.measurable_sw.sub ms).neg.mul (measurable_const.sub ms).inv).add_const 1)

/-- A single version for the field and the entire loop collection. -/
def version (R : Reader) (p : MDuo) : Core :=
  (P603.Tm 2 (p.1.1, p.2), mapCollection (chart p.2) (R.disk p.1))

theorem measurable_version {R : Reader} (hR : Reads R) : Measurable (version R) := by
  let := ST3.collection_secondCountable
  have mc : Measurable (fun p : MDuo => P589.homeoCode (chart p.2)) :=
    (measurable_chart.comp measurable_snd).subtype_mk
  have ml := P589.mapCollection_joint_continuous.measurable.comp
    (mc.prodMk (hR.meas.1.comp measurable_fst))
  have mf : Measurable (fun p : MDuo => P603.Tm 2 (p.1.1, p.2)) :=
    (P603.measurable_Tm 2).comp (measurable_fst.fst.prodMk measurable_snd)
  unfold version
  refine mf.prodMk ?_
  simpa only [Function.comp_def, P589.homeoCode_homeo] using ml

theorem version_good (R : Reader) (p : MDuo) (hp : Good R p) :
    version R p = view R p := by
  apply Prod.ext
  · change chg 2 pWin (rootH (P603.sw p.2)) p.1.1 = _
    rw [P603.sw_eq hp.1]
    rfl
  · change mapCollection (chart p.2) (R.disk p.1) = pull p.2 (R.disk p.1)
    rw [P609.pull_eq hp.1 hp.2.1 hp.2.2]
    congr 1
    unfold chart
    congr 1
    exact P603.sw_eq hp.1

theorem borelVersion : BorelVersion :=
  fun R hR => ⟨version R, measurable_version hR, version_good R⟩

end CriticalFK.P1000
#print axioms CriticalFK.P1000.borelVersion
