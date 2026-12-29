import CriticalFK.P205Double
import CriticalFK.P205Mean
import CriticalFK.P205Bump

/-! P205: U6.1f, pp. 89-90. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P205

/-- A fixed test of mass one. -/
theorem exists_unit : ∃ φ : PlaneTest, mass φ = 1 :=
  (exists_mass_one 0 one_pos).imp fun _ h => h.1

/-- The selected lift and the actual level of the second wall are the intended objects, and
the level is read from a test. -/
theorem level_ae (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {φ : PlaneTest} (hφ : mass φ = 1) :
    ∀ᵐ x ∂doubleLaw p q B, LiftAtWall x.1 x.outer x.lift ∧
      IsActualLevel x.lift x.inner x.level ∧
      x.level = integerHeight x.inner.level + (x.lift φ - liftAtWall x.1 x.inner φ) := by
  have h1 := outer_ae hb hl p q hB
    (P := fun y => LiftAtWall y.1 y.2 (liftAtWall y.1 y.2)) (hb p).1.2.2.2.2.2.2.1
  have h2 := inner_ae hb hl p q hB
    (P := fun y => LiftAtWall y.1 y.2 (liftAtWall y.1 y.2) ∧ y.2.Valid)
    ((hb q).1.2.2.2.2.2.2.1.and (P204.wallCampbell_valid_of hb q))
  filter_upwards [h1, h2] with x h3 h4
  have h5 := actualLevel_eq h4.2 h3.1 h4.1 hφ
  exact ⟨h3, h5.1, h5.2⟩

theorem outer_lift (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => x.lift) (doubleLaw p q B) :=
  outer_aem hb hl p q hB (g := fun y => liftAtWall y.1 y.2) (wall_lift_aem hb p)

theorem inner_lift (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => liftAtWall x.1 x.inner) (doubleLaw p q B) :=
  inner_aem hb hl p q hB (g := fun y => liftAtWall y.1 y.2.1) (arc_lift_aem hb q B)

theorem double_arm (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => x.arm) (doubleLaw p q B) := by
  let := P206.arc_standardBorel
  exact inner_aem hb hl p q hB (g := fun y => complementaryArm y.2.1 y.2.2.arc) (arm_aem hl q hB)

theorem measurable_outer : Measurable fun x : DoubleSample => x.outer := measurable_snd.fst
theorem measurable_inner : Measurable fun x : DoubleSample => x.inner := measurable_snd.snd.fst
theorem measurable_observed : Measurable fun x : DoubleSample => x.observed :=
  measurable_snd.snd.snd

theorem measurable_height : Measurable integerHeight := measurable_from_top

theorem double_level (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => x.level) (doubleLaw p q B) := by
  obtain ⟨φ, hφ⟩ := exists_unit
  have h1 : Measurable fun h : PlaneField => h φ := LQGMetric.measurable_distOn_apply φ
  have h2 : Measurable fun x : DoubleSample => integerHeight x.inner.level :=
    measurable_height.comp (P206.measurable_wallCode.snd.snd.comp measurable_inner)
  have h3 : AEMeasurable (fun x : DoubleSample => x.lift φ) (doubleLaw p q B) :=
    h1.comp_aemeasurable (outer_lift hb hl p q hB)
  have h4 : AEMeasurable (fun x : DoubleSample => liftAtWall x.1 x.inner φ) (doubleLaw p q B) :=
    h1.comp_aemeasurable (inner_lift hb hl p q hB)
  exact (h2.aemeasurable.add (h3.sub h4)).congr
    ((level_ae hb hl p q hB hφ).mono fun x hx => hx.2.2.symm)

/-- The stopped record is a Borel function of the arc, its label and the arm. -/
theorem aem_record {X : Type*} [MeasurableSpace X] {μ : Measure X} {a : X → ArcData}
    {c : X → Curve} (ha : Measurable a) (hc : AEMeasurable c μ) {F : Curve → Curve}
    (hF : Measurable F) :
    AEMeasurable (fun x => (⟨(a x).arc.join (F (c x)), (a x).level⟩ : ArcData)) μ := by
  have h2 : Measurable fun q : ArcData => q.arc := P206.measurable_arcCode.fst
  have h3 : Measurable fun q : ArcData => q.level := P206.measurable_arcCode.snd
  have h4 : AEMeasurable (fun x => ((a x).arc, F (c x))) μ :=
    (h2.comp ha).aemeasurable.prodMk (hF.comp_aemeasurable hc)
  have h5 : AEMeasurable (fun x => (a x).arc.join (F (c x))) μ :=
    Measurable.comp_aemeasurable (g := fun q : Curve × Curve => q.1.join q.2)
      (f := fun x => ((a x).arc, F (c x))) measurable_join h4
  have h6 : AEMeasurable (fun x => ((a x).arc.join (F (c x)), (a x).level)) μ :=
    h5.prodMk (h3.comp ha).aemeasurable
  exact Measurable.comp_aemeasurable (g := P206.arcDecode)
    (f := fun x => ((a x).arc.join (F (c x)), (a x).level)) P206.measurable_arcDecode h6

theorem double_prefix (hb : S10.U6_1b) (hl : S10.L6_2_initial) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x : DoubleSample =>
      (⟨prefixArc x S, x.observed.level⟩ : ArcData)) (doubleLaw p q B) :=
  aem_record (a := fun x : DoubleSample => x.observed) measurable_observed
    (double_arm hb hl p q hB) hS.2.1

/-- **U6.1f, version obligations**, pp. 89-90. -/
theorem U6_1f_measurability_of (hb : CriticalFK.S10.U6_1b) (hl : CriticalFK.S10.L6_2_initial) :
    CriticalFK.S10.U6_1f_measurability := by
  refine ⟨wall_lift_aem hb, fun p B hB => measurable_snd.aemeasurable.prodMk
    ((arm_aem hl p hB).prodMk (arc_lift_aem hb p B)), fun p q B hB => ⟨?_, fun S hS => ?_⟩⟩
  · exact (measurable_outer.aemeasurable.prodMk (measurable_observed.aemeasurable.prodMk
      (double_level hb hl p q hB))).prodMk (outer_lift hb hl p q hB)
  · exact (measurable_outer.aemeasurable.prodMk ((double_prefix hb hl p q hB hS).prodMk
      (double_level hb hl p q hB))).prodMk (outer_lift hb hl p q hB)

/-- **U6.1f**, pp. 89-90. -/
theorem U6_1f_of (hb : CriticalFK.S10.U6_1b) (hc : CriticalFK.S10.U6_1c_loops)
    (hl : CriticalFK.S10.L6_2_initial) : CriticalFK.S10.U6_1f := by
  refine ⟨U6_1f_measurability_of hb hl, sleeveTest_apply, pair_unique, fun p q B hB => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_unit
  have h1 := outer_ae hb hl p q hB
    (P := fun y => NegativeRegularity (liftAtWall y.1 y.2)) ((hc p).mono fun _ h => h.1)
  filter_upwards [level_ae hb hl p q hB hφ, h1] with x h2 h3 s _
  exact ⟨h2.1, h2.2.1, h3⟩

end CriticalFK.P205
