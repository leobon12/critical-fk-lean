import CriticalFK.P1874Plan
import CriticalFK.P519Fields
import CriticalFK.P571Codes
import CriticalFK.P348Loc

/-! P1916: `P1874.Gap3`. Read and fields at the place y = (z,a) are measurable in place and sample together. The profiles are so
without exception (`RegionInto` is a countable union of closed conditions on places: an open set of the plane is a countable
union of compact sets); the fields off a = 0. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1916
open I01 P567 P1874

/-! ### Profiles -/

/-- Compact sets of points go into open sets for an open set of places. -/
theorem open_places {K : Set ℂ} (hK : IsCompact K) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen {y : Place | ∀ w ∈ K, y.1 + y.2 * w ∈ U} := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  refine hK.eventually_forall_of_forall_eventually fun w hw => ?_
  have hc : Continuous fun p : Place × ℂ => p.1.1 + p.1.2 * p.2 := by fun_prop
  exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hy w hw))

theorem region_plane_open (c : RegionCode) (s : ℝ) : IsOpen (pt ⁻¹' region c s : Set ℂ) :=
  (P571.region_open _ _).preimage OnePoint.continuous_coe

theorem regionInto_measurable (c c' : RegionCode) : MeasurableSet {y : Place | RegionInto y.1 y.2 c c'} := by
  have e : {y : Place | RegionInto y.1 y.2 c c'} = ⋃ k : ℕ,
      {y | ∀ w ∈ (pt ⁻¹' region c (1 / ((k : ℝ) + 1)) : Set ℂ), y.1 + y.2 * w ∈ (pt ⁻¹' region c' 0 : Set ℂ)} := by
    ext y; simp [RegionInto]
  rw [e]
  refine MeasurableSet.iUnion fun k => ?_
  obtain ⟨F, hF, -, hU, -⟩ := (region_plane_open c (1 / ((k : ℝ) + 1))).exists_iUnion_isClosed
  have e2 : {y : Place | ∀ w ∈ (pt ⁻¹' region c (1 / ((k : ℝ) + 1)) : Set ℂ), y.1 + y.2 * w ∈ (pt ⁻¹' region c' 0 : Set ℂ)} =
      ⋂ (n : ℕ) (m : ℕ), {y | ∀ w ∈ F n ∩ Metric.closedBall 0 m, y.1 + y.2 * w ∈ (pt ⁻¹' region c' 0 : Set ℂ)} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h n m w hw => h w (hU ▸ mem_iUnion.2 ⟨n, hw.1⟩), fun h w hw => ?_⟩
    rw [← hU] at hw
    obtain ⟨n, hn⟩ := mem_iUnion.1 hw
    obtain ⟨m, hm⟩ := exists_nat_ge ‖w‖
    exact h n m w ⟨hn, mem_closedBall_zero_iff.2 hm⟩
  rw [e2]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
    (open_places ((isCompact_closedBall _ _).inter_left (hF n)) (region_plane_open c' 0)).measurableSet

theorem forall₂_measurable {α β Y : Type*} [MeasurableSpace Y] {R : Y → α → β → Prop} (h : ∀ a b, MeasurableSet {y | R y a b}) :
    ∀ (l : List α) (l' : List β), MeasurableSet {y | List.Forall₂ (R y) l l'}
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: l, b :: l' => by
    simp only [List.forall₂_cons, ofPred_and]
    exact (h a b).inter (forall₂_measurable h l l')

theorem testInto_measurable (c c' : TestCode) : MeasurableSet {y : Place | TestInto y.1 y.2 c c'} := by
  refine (forall₂_measurable (fun a b => regionInto_measurable a b) c.1 c'.1).inter
    ((regionInto_measurable _ _).inter (forall₂_measurable (fun a b => ?_) c.2.2 c'.2.2))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (regionInto_measurable _ _))

/-- A moved profile is Borel in the place and the profiles. -/
theorem movedTest_measurable (q : ℕ) :
    Measurable fun p : Place × (ℕ → ℝ≥0∞) => movedTest p.1.1 p.1.2 p.2 q := by
  unfold movedTest
  refine Measurable.iSup fun q' => ?_
  have e : (fun p : Place × (ℕ → ℝ≥0∞) => ⨆ _ : TestInto p.1.1 p.1.2 (testCode q) (testCode q'), p.2 q') =
      fun p => if TestInto p.1.1 p.1.2 (testCode q) (testCode q') then p.2 q' else 0 := by
    funext p
    split_ifs with h <;> simp [h]
  rw [e]
  exact Measurable.ite (measurable_fst (testInto_measurable _ _)) ((measurable_pi_apply q').comp measurable_snd) measurable_const

attribute [local irreducible] movedTest supportCoordinate

theorem movedList_measurable (c : ℕ → ℕ) : Measurable fun p : Place × (ℕ → ℝ≥0∞) => fun q => movedTest p.1.1 p.1.2 p.2 (c q) :=
  Measurable.of_eval fun q => movedTest_measurable (c q)

/-- All moved profiles of the tests with numbers c q. -/
theorem movedPair_measurable (c : ℕ → ℕ) : Measurable fun p : Place × PassageProfiles =>
    (((fun q => movedTest p.1.1 p.1.2 p.2.1 (c q)), fun q => movedTest p.1.1 p.1.2 p.2.2 (c q)) : PassageProfiles) := by
  have h1 : Measurable fun p : Place × PassageProfiles => (p.1, p.2.1) := measurable_fst.prodMk measurable_snd.fst
  have h2 : Measurable fun p : Place × PassageProfiles => (p.1, p.2.2) := measurable_fst.prodMk measurable_snd.snd
  exact ((movedList_measurable c).comp h1).prodMk ((movedList_measurable c).comp h2)

/-! ### Fields -/

/-- The chart of the place, the identity for a = 0. -/
def chart (y : Place) (w : ℂ) : ℂ := if y.2 = 0 then w else y.1 + y.2 * w

theorem chart_conf (y : Place) : MoT.Conf (chart y) ⊤ ⊤ := by
  by_cases h : y.2 = 0
  · have e : chart y = fun w => w := by funext w; simp [chart, h]
    rw [e]
    exact ⟨differentiableOn_id, injOn_id _, fun _ _ => trivial⟩
  · have e : chart y = fun w => y.1 + y.2 * w := by funext w; simp [chart, h]
    rw [e]
    exact ⟨by fun_prop, fun a _ b _ hab => mul_left_cancel₀ h (add_left_cancel hab), fun _ _ => trivial⟩

theorem chart_measurable (w : ℂ) : Measurable fun y : Place => chart y w :=
  Measurable.ite (measurable_snd (measurableSet_singleton (0:ℂ))) measurable_const (by fun_prop)

theorem comp_measurable : Measurable fun p : PlaneField × Place => MoT.S03F1.comp ⊤ (chart p.2) p.1 :=
  Lib.N29_2.measurable_pullAdd_chartFamily (U := ⊤) (V := ⊤) chart (fun _ _ => 0) (fun y => (chart_conf y).diff)
    (fun y => (chart_conf y).inj) (fun y => (chart_conf y).maps) (fun w _ => chart_measurable w)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem pull_eq (y : Place) (J : S10.AuxiliaryField) : S10.scalarPullback ⊤ ⊤ (chart y) (S10.localField ⊤ J) =
    reduceField S10.commonPeriod (MoT.S03F1.comp ⊤ (chart y) (restrictField ⊤ J.rep)) :=
  P348.pull_red (W := ⊤) (U := ⊤) ⟨(0:ℂ), trivial⟩ (chart_conf y) _

/-- The fields at the place, a Borel function of place and fields. -/
def zoomed (p : Place × FieldPair) : FieldPair :=
  (shift (MoT.S03F1.comp ⊤ (chart p.1) p.2.1) (2 * Real.log ‖p.1.2‖ + 0),
    S10.scalarPullback ⊤ ⊤ (chart p.1) (S10.localField ⊤ p.2.2))

theorem zoomed_measurable : Measurable zoomed := by
  refine Measurable.prodMk ?_ ?_
  · refine P02.measurable_shift.comp ((comp_measurable.comp (measurable_snd.fst.prodMk measurable_fst)).prodMk ?_)
    exact ((Real.measurable_log.comp measurable_fst.snd.norm).const_mul 2).add_const 0
  · simp only [pull_eq]
    exact (Lib.N21_2Fin.measurable_reduce _).comp (comp_measurable.comp
      ((((Lib.N25_2.measurable_restrictField le_top).comp (Lib.N21_2Fin.measurable_rep S10.commonPeriod_pos)).comp
        measurable_snd.snd).prodMk measurable_fst))

theorem zoomed_eq {y : Place} (h : y.2 ≠ 0) (F : FieldPair) : zoomFields y.1 y.2 0 F = zoomed (y, F) := by
  have e : chart y = fun w => y.1 + y.2 * w := by funext w; simp [chart, h]
  simp only [zoomed, zoomFields, e]

theorem localFields_measurable (U : Window) : Measurable (S16.localFields U) :=
  ((Lib.N25_2.measurable_restrictField le_top).comp measurable_fst).prodMk ((P200.Aux.measurable_part U).comp measurable_snd)

/-! ### The goal -/

theorem jointRead {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) : JointRead x ξ := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have hfin : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  have h0 : ∀ᵐ s ∂spots.prod (ordinaryFieldLaw x), s.1.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := spots) (ν := ordinaryFieldLaw x)).ae nonzero_ae
  have m1 : Measurable fun s : Place × OrdinaryFieldSample Ω => zoomed (s.1, ordinaryFields x s.2) :=
    zoomed_measurable.comp (measurable_fst.prodMk ((P519.fields_measurable x hx).comp measurable_snd))
  refine ⟨fun i => ?_, ⟨_, m1, h0.mono fun s hs => zoomed_eq hs _⟩⟩
  have mp : Measurable fun s : Place × OrdinaryFieldSample Ω => ordinaryProfiles x ξ i s.2.1 :=
    (P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_snd.fst
  have m2 := (movedPair_measurable (supportCoordinate (Metric.closedBall 10 4))).comp (measurable_fst.prodMk mp)
  refine ⟨_, ((localFields_measurable near).comp m1).prodMk m2, ?_⟩
  filter_upwards [h0] with s hs
  exact Prod.ext (congrArg (S16.localFields near) (zoomed_eq hs _)) rfl

theorem Gap3_of : CriticalFK.P1874.Gap3 := fun _ _ _ x ξ => jointRead x.property.1 ξ

end CriticalFK.P1916
#print axioms CriticalFK.P1916.Gap3_of
