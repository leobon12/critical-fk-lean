import CriticalFK.P1086Plan
import CriticalFK.P205Lift
import CriticalFK.P208Campbell

/-! P1138: the retained lift is measurable from the lift, Gaussian and counting premises
alone, also when it is read at another numbered wall of the same sample. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P1138
open S10 P205

/-- `P205.lift_aem` without the carpet clause of the Palm prescription. -/
theorem lift_aem {Q : Measure WallSample}
    (hL : ∀ᵐ x ∂wallCampbell Q, LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    (hG : SideGaussian (wallCampbell Q)) (hs : SigmaFinite ((wallCampbell Q).map Prod.snd))
    (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid) :
    AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2) (wallCampbell Q) := by
  set M := wallCampbell Q with hM
  let K : PalmSample → ℤ := fun x => Classical.epsilon fun k : ℤ =>
    liftAtWall x.1.1 x.2 = shift x.1.1.rep (k * commonPeriod)
  have hK : ∀ᵐ x ∂M, liftAtWall x.1.1 x.2 = shift x.1.1.rep (K x * commonPeriod) := by
    filter_upwards [hL] with x hx
    exact Classical.epsilon_spec (lift_eq hx.1)
  have hrep : Measurable fun x : PalmSample => x.1.1.rep :=
    (N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst.fst
  let ι := (ℚ × ℚ) × {r : ℚ // 0 < r}
  have hr : ∀ i : ι, (0:ℝ) < ((i.2.1 : ℚ) : ℝ) := fun i => by exact_mod_cast i.2.2
  let B : ι → Set ℂ := fun i => Metric.closedBall ⟨i.1.1, i.1.2⟩ i.2.1
  let A : ι → Set PalmSample := fun i =>
    Prod.snd ⁻¹' {W | B i ⊆ points (sideWindow W .left)}
  have hKi : ∀ i, AEMeasurable K (M.restrict (A i)) := by
    intro i
    obtain ⟨φ, h1, h2⟩ := exists_mass_one ⟨i.1.1, i.1.2⟩ (hr i)
    refine aem_int fun t => ?_
    have h3 : AEMeasurable (fun x : PalmSample => cis (liftAtWall x.1.1 x.2 (t • φ)))
        (M.restrict (A i)) := by
      refine (char_aem hG hs (t • φ)).mono_measure (Measure.restrict_mono ?_ le_rfl)
      exact fun x hx => ((tsupport_smul t φ).trans h2).trans hx
    have h4 : Measurable fun x : PalmSample => cis (-(x.1.1.rep (t • φ))) :=
      cis_continuous.measurable.comp ((LQGMetric.measurable_distOn_apply (t • φ)).comp hrep).neg
    refine (h3.mul h4.aemeasurable).congr ?_
    filter_upwards [ae_restrict_of_ae hK] with x hx
    show cis (liftAtWall x.1.1 x.2 (t • φ)) * cis (-(x.1.1.rep (t • φ))) = _
    rw [← cis_split, hx, N25_2Pin.shift_apply, mass_smul, h1]
    congr 1
    ring
  have hcov : ∀ᵐ x ∂M, x ∈ ⋃ i, A i := by
    filter_upwards [hv] with x hx
    obtain ⟨c, r, h1, h2⟩ := exists_ball_left hx
    exact mem_iUnion.2 ⟨(c, ⟨r, h1⟩), h2⟩
  have hKm : AEMeasurable K M := by
    have h1 := aemeasurable_iUnion_iff.2 hKi
    rwa [Measure.restrict_eq_self_of_ae_mem hcov] at h1
  have hKr : AEMeasurable (fun x => (K x : ℝ) * commonPeriod) M :=
    ((measurable_from_top (f := fun k : ℤ => (k : ℝ) * commonPeriod)).comp_aemeasurable hKm)
  refine AEMeasurable.congr ?_ (hK.mono fun x hx => hx.symm)
  exact N25_2.measurable_shiftMap.comp_aemeasurable (hrep.aemeasurable.prodMk hKr)

/-- The samples in which the slot `m` is filled. -/
def slotOn (m : ℕ) : Set PalmSample := {x | (x.1.2 m).isSome}

theorem measurableSet_slotOn (m : ℕ) : MeasurableSet (slotOn m) :=
  measurable_fst (P208.measurable_wallSelected m)

theorem campbell_fst_ac (Q : Measure WallSample) : (wallCampbell Q).map Prod.fst ≪ Q := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
  rw [Measure.map_apply measurable_fst hA]
  have h1 : ∀ᵐ x ∂wallCampbell Q, x.1 ∉ A := by
    apply (P208.ae_wallCampbell_iff Q _).2
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx W _ using hx
  exact measure_eq_zero_iff_ae_notMem.2 h1

/-- A quantity which is measurable at the counted wall is measurable at the wall number `m`. -/
theorem slot_aem {Q : Measure WallSample} {Z : Type*} [MeasurableSpace Z] {F : PalmSample → Z}
    (hF : AEMeasurable F (wallCampbell Q)) (m : ℕ) :
    AEMeasurable (fun x : PalmSample => F (x.1, selectedWall x.1.2 m))
      ((wallCampbell Q).restrict (slotOn m)) := by
  have hg : Measurable fun y : WallSample => ((y, selectedWall y.2 m) : PalmSample) :=
    measurable_id.prodMk ((P208.measurable_selectedWall m).comp measurable_snd)
  have h1 : AEMeasurable F ((Q.restrict {x | (x.2 m).isSome}).map
      fun y : WallSample => (y, selectedWall y.2 m)) := by
    unfold wallCampbell at hF
    exact aemeasurable_sum_measure_iff.1 hF m
  have h2 := h1.comp_measurable hg
  have h3 : ((wallCampbell Q).restrict (slotOn m)).map Prod.fst ≪
      Q.restrict {x | (x.2 m).isSome} := by
    have e : ((wallCampbell Q).restrict (slotOn m)).map Prod.fst =
        ((wallCampbell Q).map Prod.fst).restrict {x | (x.2 m).isSome} :=
      (Measure.restrict_map measurable_fst (P208.measurable_wallSelected m)).symm
    rw [e]
    exact (campbell_fst_ac Q).restrict _
  exact h2.comp_quasiMeasurePreserving ⟨measurable_fst, h3⟩

end CriticalFK.P1138
