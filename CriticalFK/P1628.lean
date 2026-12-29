import CriticalFK.P205Lift
import CriticalFK.P205Level
import CriticalFK.P205Join
import CriticalFK.P205Mean
import CriticalFK.P205Bump
import CriticalFK.P205Palm
import CriticalFK.P204Enumeration
import CriticalFK.P204Reduction
import CriticalFK.P204ArmMeas
import CriticalFK.S10StatementsPalm

/-! P1628: the measurability of U6.1f (pp. 89-90) from U6.1b alone. The proofs are those of P205; there the
hypothesis was L6.2 (law of the arms, slit field), here only its first clauses are used, which are bookkeeping
(`P204.initial_bookkeeping`), and the complementary arm is measurable as the unique curve with its closed
conditions (`P204.complementaryArm_aemeasurable`). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology CriticalFK.S10
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal
namespace CriticalFK.P1628
open P205 hiding arm_aem outer_aem inner_aem outer_ae inner_ae exists_unit level_ae outer_lift inner_lift double_arm measurable_outer measurable_inner measurable_observed measurable_height double_level aem_record double_prefix

/-- The first clauses of L6.2: enumeration and intensities of the arcs. -/
def Book : Prop := ∀ p : Bool, ∀ B : Window, CoordinateBall B →
  ArcEnumerator B (arcEnumeration B) ∧ IsArcIntensity p B (arcIntensity p B) ∧ IsSFiniteKernel (arcIntensity p B) ∧
  IsMarkedArcIntensity p B (markedArcIntensity p B) ∧ IsSFiniteKernel (markedArcIntensity p B) ∧
  SigmaFinite (arcCampbell p B) ∧
  (∀ᵐ x ∂wallCampbell (preliminaryLaw p), ArcEnumeration B x.2 (arcEnumeration B x.2))

theorem book_of (hb : S10.U6_1b) : Book := fun p B hB =>
  P204.initial_bookkeeping hb (fun B _ => P204.exists_arcEnumerator B) p B hB

/-- The complementary arm is measurable: it is the unique arm of a valid wall. -/
theorem arm_aem' (hb : S10.U6_1b) (hl : Book) (p : Bool) {B : Window} (hB : CoordinateBall B) :
    AEMeasurable (fun x : ArcSample => complementaryArm x.1.2 x.2.arc) (arcCampbell p B) := by
  refine P204.complementaryArm_aemeasurable _ measurable_fst.snd (P206.measurable_arcCode.fst.comp measurable_snd) ?_
  filter_upwards [P204.arcCampbell_supported_of hb p B (hl p B hB).1] with x hx
  exact ⟨hx.1, hx.2.1.2.2.1⟩



section transfer
variable {Z : Type} [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]

/-- From the wall Palm law to the first observation of the double law. -/
theorem outer_aem (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {g : AuxiliaryField × S10.Wall → Z}
    (h : AEMeasurable (fun x : PalmSample => g (x.1.1, x.2)) (wallCampbell (preliminaryLaw p))) :
    AEMeasurable (fun x : DoubleSample => g (x.1, x.2.1)) (doubleLaw p q B) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := hp.1.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.palm_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  have h1 : AEMeasurable g (auxiliaryLaw.compProd (loopIntensity p)) := by
    rw [hp.2.2.2.1.2]
    exact aem_descend (measurable_fst.fst.prodMk measurable_snd) h
  refine ⟨fun x => h1.mk g (x.1, x.2.1),
    h1.measurable_mk.comp (measurable_fst.prodMk measurable_snd.fst), ?_⟩
  exact P206.ae_conditional_product_left (η := markedArcIntensity q B) h1.ae_eq_mk

/-- From the arc Palm law to the second observation of the double law. -/
theorem inner_aem (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {g : AuxiliaryField × (S10.Wall × ArcData) → Z}
    (h : AEMeasurable (fun x : ArcSample => g (x.1.1.1, (x.1.2, x.2))) (arcCampbell q B)) :
    AEMeasurable (fun x : DoubleSample => g (x.1, x.2.2)) (doubleLaw p q B) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (arcCampbell q B) := hq.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty ArcSample :=
    ⟨(((reduceField commonPeriod 0, fun _ => none), defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  have h1 : AEMeasurable g (auxiliaryLaw.compProd (markedArcIntensity q B)) := by
    rw [hq.2.2.2.1.2]
    exact aem_descend
      (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) h
  refine ⟨fun x => h1.mk g (x.1, x.2.2),
    h1.measurable_mk.comp (measurable_fst.prodMk measurable_snd.snd), ?_⟩
  exact P206.ae_conditional_product_right (κ := loopIntensity p) h1.ae_eq_mk

end transfer

/-- Properties of the wall Palm law pass to the first observation. -/
theorem outer_ae (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {P : AuxiliaryField × S10.Wall → Prop}
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw p), P (x.1.1, x.2)) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.2.1) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := hp.1.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.palm_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  refine P206.ae_conditional_product_left (η := markedArcIntensity q B) ?_
  rw [hp.2.2.2.1.2]
  exact N22_1.ae_map_pred_source_sigmaFinite (measurable_fst.fst.prodMk measurable_snd) h

/-- Properties of the wall pass to the wall of the second observation. -/
theorem inner_ae (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {P : AuxiliaryField × S10.Wall → Prop}
    (h : ∀ᵐ x ∂wallCampbell (preliminaryLaw q), P (x.1.1, x.2)) :
    ∀ᵐ x ∂doubleLaw p q B, P (x.1, x.2.2.1) := by
  have hp := hb p
  have hq := hl q B hB
  let : IsSFiniteKernel (loopIntensity p) := hp.2.2.2.1.1
  let : IsSFiniteKernel (markedArcIntensity q B) := hq.2.2.2.1.1
  let : SigmaFinite (wallCampbell (preliminaryLaw q)) := (hb q).1.2.2.2.2.2.1
  let : SigmaFinite (arcCampbell q B) := hq.2.2.2.2.2.1
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.palm_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : Nonempty ArcSample := ⟨(Classical.ofNonempty, ⟨Curve.const (pt 0), 0⟩)⟩
  refine P206.ae_conditional_product_right (κ := loopIntensity p)
    (P := fun y : AuxiliaryField × (S10.Wall × ArcData) => P (y.1, y.2.1)) ?_
  rw [hq.2.2.2.1.2]
  refine N22_1.ae_map_pred_source_sigmaFinite
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)) ?_
  unfold arcCampbell
  refine Measure.ae_sum_iff.2 fun n => ?_
  exact N22_1.ae_map_pred_source_sigmaFinite
    (measurable_id.prodMk ((P206.measurable_arcAt hq.1 n).comp measurable_snd))
    (ae_restrict_of_ae h)



/-- A fixed test of mass one. -/
theorem exists_unit : ∃ φ : PlaneTest, mass φ = 1 :=
  (exists_mass_one 0 one_pos).imp fun _ h => h.1

/-- The selected lift and the actual level of the second wall are the intended objects, and
the level is read from a test. -/
theorem level_ae (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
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

theorem outer_lift (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => x.lift) (doubleLaw p q B) :=
  outer_aem hb hl p q hB (g := fun y => liftAtWall y.1 y.2) (wall_lift_aem hb p)

theorem inner_lift (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => liftAtWall x.1 x.inner) (doubleLaw p q B) :=
  inner_aem hb hl p q hB (g := fun y => liftAtWall y.1 y.2.1) (arc_lift_aem hb q B)

theorem double_arm (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) :
    AEMeasurable (fun x : DoubleSample => x.arm) (doubleLaw p q B) := by
  let := P206.arc_standardBorel
  exact inner_aem hb hl p q hB (g := fun y => complementaryArm y.2.1 y.2.2.arc) (arm_aem' hb hl q hB)

theorem measurable_outer : Measurable fun x : DoubleSample => x.outer := measurable_snd.fst
theorem measurable_inner : Measurable fun x : DoubleSample => x.inner := measurable_snd.snd.fst
theorem measurable_observed : Measurable fun x : DoubleSample => x.observed :=
  measurable_snd.snd.snd

theorem measurable_height : Measurable integerHeight := measurable_from_top

theorem double_level (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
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

theorem double_prefix (hb : S10.U6_1b) (hl : Book) (p q : Bool) {B : Window}
    (hB : CoordinateBall B) {S : PrefixStop} (hS : S.Valid) :
    AEMeasurable (fun x : DoubleSample =>
      (⟨prefixArc x S, x.observed.level⟩ : ArcData)) (doubleLaw p q B) :=
  aem_record (a := fun x : DoubleSample => x.observed) measurable_observed
    (double_arm hb hl p q hB) hS.2.1

/-- **U6.1f, version obligations**, pp. 89-90. -/
theorem U6_1f_measurability_book (hb : CriticalFK.S10.U6_1b) (hl : Book) :
    CriticalFK.S10.U6_1f_measurability := by
  refine ⟨wall_lift_aem hb, fun p B hB => measurable_snd.aemeasurable.prodMk
    ((arm_aem' hb hl p hB).prodMk (arc_lift_aem hb p B)), fun p q B hB => ⟨?_, fun S hS => ?_⟩⟩
  · exact (measurable_outer.aemeasurable.prodMk (measurable_observed.aemeasurable.prodMk
      (double_level hb hl p q hB))).prodMk (outer_lift hb hl p q hB)
  · exact (measurable_outer.aemeasurable.prodMk ((double_prefix hb hl p q hB hS).prodMk
      (double_level hb hl p q hB))).prodMk (outer_lift hb hl p q hB)


/-- **U6.1f, version obligations**, pp. 89-90, from U6.1b alone. -/
theorem U6_1f_measurability_of (hb : CriticalFK.S10.U6_1b) : CriticalFK.S10.U6_1f_measurability :=
  U6_1f_measurability_book hb (book_of hb)

/-- **U6.1f**, pp. 89-90, from U6.1b and U6.1c. -/
theorem U6_1f_of (hb : CriticalFK.S10.U6_1b) (hc : CriticalFK.S10.U6_1c_loops) : CriticalFK.S10.U6_1f := by
  have hl := book_of hb
  refine ⟨U6_1f_measurability_of hb, P205.sleeveTest_apply, P205.pair_unique, fun p q B hB => ?_⟩
  obtain ⟨φ, hφ⟩ := exists_unit
  have h1 := outer_ae hb hl p q hB
    (P := fun y => NegativeRegularity (liftAtWall y.1 y.2)) ((hc p).mono fun _ h => h.1)
  filter_upwards [level_ae hb hl p q hB hφ, h1] with x h2 h3 s _
  exact ⟨h2.1, h2.2.1, h3⟩

end CriticalFK.P1628
#print axioms CriticalFK.P1628.U6_1f_measurability_of
#print axioms CriticalFK.P1628.U6_1f_of
