import CriticalFK.P1641Tree
import CriticalFK.P661Joint
import CriticalFK.P1157

/-! P1641: finite laws, places of the cells, mesh and joint clause of the copy. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1641
open I01 P557

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem places_measurable (a : S12.Address) : Measurable fun e : Rec => e.2.1.2.2 a :=
  (measurable_pi_apply a).comp measurable_snd.fst.snd.snd

theorem cellOf_isClosed (p : ℕ → Bool) : IsClosed (cellOf p) := by
  have e : cellOf p = ⋂ i, ⋂ _ : p i = false, (ballUnion i)ᶜ := by
    ext z
    simp only [cellOf, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    refine forall_congr' fun i => ?_
    cases p i <;> simp
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ => (P591.ballUnion_open i).isClosed_compl

theorem finite_laws (hx : IsRawChartExtraction x) (j : ℕ) : 0 < (rebuilt x).primary.scale j ∧
    Measurable ((rebuilt x).primary.finite j) ∧
    (rebuilt x).primary.law.map ((rebuilt x).primary.finite j) = pairLaw ((rebuilt x).primary.scale j) := by
  refine ⟨(hx.1.1.1.2.1 j).1,finite_measurable j,?_⟩
  refine (AEMeasurable.map_map_of_aemeasurable (finite_measurable j).aemeasurable (record_aemeasurable hx)).trans ?_
  exact (hx.1.1.1.2.1 j).2.2

/-- The coded places are the places of the coded set. -/
def Cons (e : Rec) : Prop := ∀ a, P591.placesOf (cellOf (e.2.1.2.2 a)) = e.2.1.2.2 a

theorem cons_record (ω : Ω) : Cons (record x ω) := fun a => by
  have h : (record x ω).2.1.2.2 a = P591.placesOf ((x.primary.limit ω).cell a) := rfl
  rw [h, cellOf_placesOf, placesOf_closure]

theorem cons_um : LQGMetric.UMeasurableSet {e : Rec | Cons e} := by
  have h : {e : Rec | Cons e} = ⋂ a, ⋂ i, ({e | e.2.1.2.2 a i = true}ᶜ ∪
      {e | ∃ z, z ∈ cellOf (e.2.1.2.2 a) ∩ ballUnion i}) ∩
      ({e | e.2.1.2.2 a i = true} ∪ {e | ∃ z, z ∈ cellOf (e.2.1.2.2 a) ∩ ballUnion i}ᶜ) := by
    ext e
    simp only [Cons, funext_iff, mem_iInter, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff]
    refine forall_congr' fun a => forall_congr' fun i => ?_
    change decide (cellOf (e.2.1.2.2 a) ∩ ballUnion i).Nonempty = _ ↔ _
    change _ ↔ (_ ∨ (cellOf (e.2.1.2.2 a) ∩ ballUnion i).Nonempty) ∧ (_ ∨ ¬ (cellOf (e.2.1.2.2 a) ∩ ballUnion i).Nonempty)
    by_cases h1 : (cellOf (e.2.1.2.2 a) ∩ ballUnion i).Nonempty <;> cases h2 : e.2.1.2.2 a i <;> simp [h1]
  rw [h]
  refine .iInter fun a => .iInter fun i => ?_
  have h1 : LQGMetric.UMeasurableSet {e : Rec | e.2.1.2.2 a i = true} :=
    .of_measurableSet (measurableSet_setOfPred.2 (place_test (places_measurable a) i))
  have h2 : LQGMetric.UMeasurableSet {e : Rec | ∃ z, z ∈ cellOf (e.2.1.2.2 a) ∩ ballUnion i} := by
    refine LQGMetric.UMeasurableSet.setOf_exists
      (S := {q : Rec × ST1.Sphere | (∀ l, q.2 ∈ ballUnion l → q.1.2.1.2.2 a l = true) ∧ q.2 ∈ ballUnion i})
      (measurableSet_setOfPred.2 ?_)
    refine Measurable.and (Measurable.forall fun l => Measurable.imp ?_ ?_) ?_
    · exact measurableSet_setOfPred.1 (measurable_snd (P591.ballUnion_open l).measurableSet)
    · exact place_test ((places_measurable a).comp measurable_fst) l
    · exact measurableSet_setOfPred.1 (measurable_snd (P591.ballUnion_open i).measurableSet)
  exact (h1.compl.union h2).inter (h1.union h2.compl)

theorem cons_ae (hx : IsRawChartExtraction x) : ∀ᵐ e ∂lawOf x, Cons e :=
  ae_rebuilt hx cons_um (.of_forall fun ω => cons_record ω)

theorem rebuilt_mesh (hx : IsRawChartExtraction x) : S12.L7_2_mesh_exact (primaryExperiment (rebuilt x).primary) := by
  have h : ∀ᵐ e ∂lawOf x, ∀ n : ℕ, ∃ A : Finset S12.Address, ∀ a, a ∉ A → (∃ v, e.2.1.1 a = .inr v) →
      SmallB (1 / ((n : ℝ) + 1)) (e.2.1.2.2 a) := by
    refine ae_rebuilt' hx (Measurable.forall fun n => Measurable.exists fun A => Measurable.forall fun a =>
      measurable_const.imp ((exists_node a).imp (smallB_measurable _ (places_measurable a)))) ?_
    filter_upwards [hx.1.1.1.2.2.2.2.1] with ω h n
    obtain ⟨A,hA⟩ := h _ (Nat.one_div_pos_of_nat (n := n))
    exact ⟨A,fun a ha hv => smallB_of (hA a ⟨ha,hv⟩)⟩
  filter_upwards [h, cons_ae hx] with e h hc ε hε
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨A,hA⟩ := h n
  refine ⟨A,fun a ha => small_of hn ?_⟩
  rw [show (primaryExperiment (rebuilt x).primary).cell e a = cellOf (e.2.1.2.2 a) from rfl, hc a]
  exact hA a ha.1 ha.2

theorem survival_measurable (P : ℕ → ℝ) (ν : Measure Rec) (k : ℕ) :
    MeasurableSet ((primaryExperiment (copy P ν).primary).survival k) := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun i => forall_node (q := fun v : S12.PrimaryNode =>
    ENNReal.ofReal (cylinderHorizon k i) < v.2.2.2.2.1 ∧ S08.CompactSurvival (cylinderHorizon k i) (1 / (k + 1 : ℝ)) (k + 1)
      v.2.2.2.2.2.2.1) ?_ _)
  refine Measurable.and (measurableSet_setOfPred.1 (measurableSet_lt measurable_const (by fun_prop))) ?_
  exact measurableSet_setOfPred.1 ((by fun_prop : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1) (P661.survival_borel _ _ _))

theorem finiteTree_measurable (P : ℕ → ℝ) (ν : Measure Rec) (j : ℕ) :
    Measurable ((primaryExperiment (copy P ν).primary).finiteTree j) :=
  (P1157.tree_measurable (P j)).comp (finite_measurable j)

/-- What the joint clause reads. -/
def jointRead {W : Type} [MeasurableSpace W] (D : PrimaryData W) (k j : ℕ) (w : W) :=
  (S12.primaryCylinder (cylinderAddress k) (cylinderHorizon k) ((primaryExperiment D).finiteTree j w),
    (fun i : Fin (k + 1) => S12.scaledTriangleArea (primaryExperiment D) j w (cylinderAddress k i)),
    (fun i : Fin (k + 1) => (primaryExperiment D).finiteRead j w i))
def limitJoint {W : Type} [MeasurableSpace W] (D : PrimaryData W) (k : ℕ) (w : W) :=
  (S12.primaryCylinder (cylinderAddress k) (cylinderHorizon k) ((primaryExperiment D).tree w),
    (fun i : Fin (k + 1) => (primaryExperiment D).area w (cylinderAddress k i)),
    (fun i : Fin (k + 1) => (primaryExperiment D).limitRead w i))

theorem limitJoint_record (k : ℕ) (ω : Ω) : limitJoint (rebuilt x).primary k (record x ω) = limitJoint x.primary k ω :=
  Prod.ext rfl (Prod.ext (funext fun i => area_record ω (cylinderAddress k i)) rfl)

theorem jointRead_record (k j : ℕ) (ω : Ω) : jointRead (rebuilt x).primary k j (record x ω) = jointRead x.primary k j ω := by
  have ht : (primaryExperiment (rebuilt x).primary).finiteTree j (record x ω) = (primaryExperiment x.primary).finiteTree j ω := rfl
  refine Prod.ext (congrArg (S12.primaryCylinder _ _) ht) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · exact (P661.finite_area _ j _ _).trans ((congrArg (fun t : S12.PrimaryInput => P661.areaRead (t (cylinderAddress k i))) ht).trans (P661.finite_area _ j _ _).symm)
  · exact (P661.finite_read _ j _ _).trans ((congrArg (fun t : S12.PrimaryInput => P661.timeRead (P661.readTime i) (t (P661.readAddress i))) ht).trans (P661.finite_read _ j _ _).symm)

theorem survival_record (k : ℕ) : record x ⁻¹' (primaryExperiment (rebuilt x).primary).survival k =
    (primaryExperiment x.primary).survival k := rfl

theorem map_restrict {B : Type*} [MeasurableSpace B] (hx : IsRawChartExtraction x) {S : Set Rec} (hS : MeasurableSet S)
    {g : Rec → B} (hg : Measurable g) : ((lawOf x).restrict S).map g =
      (x.primary.law.restrict (record x ⁻¹' S)).map (g ∘ record x) := by
  have hΦ := record_aemeasurable hx
  ext s hs
  have hn : NullMeasurableSet (record x ⁻¹' S) x.primary.law := hΦ.nullMeasurableSet_preimage hS
  rw [Measure.map_apply hg hs, Measure.restrict_apply (hg hs), lawOf,
    Measure.map_apply_of_aemeasurable hΦ ((hg hs).inter hS),
    Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable (hΦ.mono_measure Measure.restrict_le_self)) hs,
    Measure.restrict_apply₀' hn]
  rfl

theorem rebuilt_joint (hx : IsRawChartExtraction x) : S12.L7_2_joint_repaired (primaryExperiment (rebuilt x).primary) := by
  obtain ⟨⟨-,-,-,-,h5⟩,-,-,-,h9⟩ := hx.1.1.1.2.2.2.2.2.1
  have hT := finiteTree_measurable x.primary.scale (lawOf x)
  have hr (j : ℕ) : Measurable ((primaryExperiment (rebuilt x).primary).finiteRead j) := measurable_pi_iff.2 fun n => by
    simp only [P661.finite_read]
    exact (P661.timeRead_measurable _).comp ((measurable_pi_apply _).comp (hT j))
  have ha (j : ℕ) : Measurable fun ω a => S12.scaledTriangleArea (primaryExperiment (rebuilt x).primary) j ω a :=
    measurable_pi_iff.2 fun a => by
      simp only [P661.finite_area]
      exact P661.areaRead_measurable.comp ((measurable_pi_apply a).comp (hT j))
  have hA : Measurable (primaryExperiment (rebuilt x).primary).area := measurable_pi_iff.2 area_measurable
  have hR : Measurable (primaryExperiment (rebuilt x).primary).limitRead := measurable_snd.snd
  refine ⟨⟨hT,tree_measurable,ha,hA,fun k => ?_⟩,hr,hR,survival_measurable _ _,h9⟩
  have hf (j : ℕ) : Measurable (jointRead (rebuilt x).primary k j) := ((h9 k).comp (hT j)).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (ha j)).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (hr j)))
  have hl : Measurable (limitJoint (rebuilt x).primary k) := ((h9 k).comp tree_measurable).prodMk
    ((measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp hA).prodMk
      (measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp hR))
  have hS : MeasurableSet ((primaryExperiment (rebuilt x).primary).survival k) := survival_measurable _ _ k
  have e1 (j : ℕ) := map_restrict hx hS (hf j)
  have e2 := map_restrict hx hS hl
  intro f hfc hfb
  have h := h5 k f hfc hfb
  change Tendsto (fun j => ∫ v, f v ∂((lawOf x).restrict _).map (jointRead (rebuilt x).primary k j)) atTop
    (𝓝 (∫ v, f v ∂((lawOf x).restrict _).map (limitJoint (rebuilt x).primary k)))
  rw [e2, show limitJoint (rebuilt x).primary k ∘ record x = limitJoint x.primary k from funext (limitJoint_record k)]
  simp only [e1, survival_record, show ∀ j, jointRead (rebuilt x).primary k j ∘ record x = jointRead x.primary k j from
    fun j => funext (jointRead_record k j)]
  exact h

end CriticalFK.P1641
