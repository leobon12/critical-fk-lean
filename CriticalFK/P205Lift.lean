import CriticalFK.P205Char
import CriticalFK.P205Carath
import CriticalFK.P206Product
import CriticalFK.P204Kernels
import CriticalFK.P205Polar

/-! P205: the selected real lift is measurable under the wall Palm law, and the integer
which it adds to the canonical representative too. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P205

theorem mass_smul (t : ℝ) (φ : PlaneTest) : mass (t • φ) = t * mass φ := by
  unfold IGBlueprint.mass
  exact integral_const_mul t _

theorem tsupport_smul (t : ℝ) (φ : PlaneTest) : tsupport (t • φ : PlaneTest) ⊆ tsupport φ :=
  closure_mono fun z hz hz' => hz (by
    show t * φ z = 0
    rw [hz', mul_zero])

theorem cis_split (a b : ℝ) : cis (a + b) = cis a * cis b := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- The selected lift is almost everywhere a measurable function. -/
theorem lift_aem {Q : Measure WallSample} (h : SidePalmPrescription Q)
    (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid) :
    AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2) (wallCampbell Q) := by
  obtain ⟨-, hL, hG, -, hs⟩ := h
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
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    measurable_snd (measurableSet_left (isCompact_closedBall _ _))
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

theorem wall_lift_aem (hb : S10.U6_1b) (p : Bool) :
    AEMeasurable (fun x : PalmSample => liftAtWall x.1.1 x.2) (wallCampbell (preliminaryLaw p)) :=
  lift_aem (hb p).1.2.2.2.2.2 (P204.wallCampbell_valid_of hb p)

/-- The same under the arc Palm law, for whatever enumeration was selected. -/
theorem arc_lift_aem (hb : S10.U6_1b) (p : Bool) (B : Window) :
    AEMeasurable (fun x : ArcSample => liftAtWall x.1.1.1 x.1.2) (arcCampbell p B) := by
  let := P206.arcSample_standardBorel
  unfold arcCampbell
  refine aemeasurable_sum_measure_iff.2 fun n => ?_
  exact aem_fst_map (f := fun x : PalmSample => liftAtWall x.1.1 x.2)
    ((wall_lift_aem hb p).mono_measure Measure.restrict_le_self)

end CriticalFK.P205
