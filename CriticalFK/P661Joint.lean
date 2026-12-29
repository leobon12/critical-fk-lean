import CriticalFK.I01DefsPrimaryExtraction
import CriticalFK.P661Borel

/-! P661: the joint clause of L7.2: the finite readouts converge in law, restricted to the survival events. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P661
open S48 S08 I01 S12

def readAddress (n : ℕ) : Address := (Encodable.decode (α := Address) n.unpair.1).getD []
def readTime (n : ℕ) : ℝ≥0 := Real.toNNReal (((Encodable.decode (α := ℚ) n.unpair.2).getD 0 : ℚ) : ℝ)

/-- All readouts of number `k`, as one function of the tree. -/
def readAll (k : ℕ) (t : PrimaryInput) : ReadSpace k :=
  ((fun i => cylRead (k + 1) (I01.cylinderHorizon k i) (t (I01.cylinderAddress k i))), (fun i => areaRead (t (I01.cylinderAddress k i))),
    fun i => timeRead (readTime i) (t (readAddress i)))

theorem readAll_measurable (k : ℕ) : Measurable (readAll k) :=
  (Measurable.of_eval fun i => (cylRead_measurable _ _).comp (measurable_pi_apply _)).prodMk
    ((Measurable.of_eval fun i => areaRead_measurable.comp (measurable_pi_apply _)).prodMk
      (Measurable.of_eval fun i => (timeRead_measurable _).comp (measurable_pi_apply _)))

/-- No jump at a rational time. -/
def Still (t : PrimaryInput) : Prop := ∀ A, ∃ v, t A = .inr v ∧ ∀ r : ℚ, ContinuousAt (fun s => v.2.2.2.2.2.2.1 s) (Real.toNNReal (r : ℝ))

theorem readAll_continuousAt (k : ℕ) {t : PrimaryInput} (h : Still t) : ContinuousAt (readAll k) t := by
  have ha : ∀ A, ContinuousAt (fun t : PrimaryInput => t A) t := fun A => (continuous_apply A).continuousAt
  refine ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) (ContinuousAt.prodMk (continuousAt_pi.2 fun i => ?_) (continuousAt_pi.2 fun i => ?_))
  · obtain ⟨v, h1, h2⟩ := h (I01.cylinderAddress k i)
    exact ContinuousAt.comp (f := fun t : PrimaryInput => t _) (by rw [h1]; exact cylRead_continuousAt _ (h2 _)) (ha _)
  · obtain ⟨v, h1, -⟩ := h (I01.cylinderAddress k i)
    exact ContinuousAt.comp (f := fun t : PrimaryInput => t _) (by rw [h1]; exact areaRead_continuousAt) (ha _)
  · obtain ⟨v, h1, h2⟩ := h (readAddress i)
    exact ContinuousAt.comp (f := fun t : PrimaryInput => t _) (by rw [h1]; exact timeRead_continuousAt (h2 _)) (ha _)

section any
variable {Y : Type} [MeasurableSpace Y] (D : PrimaryData Y)

theorem cylinder_eq (k : ℕ) (t : PrimaryInput) : primaryCylinder (I01.cylinderAddress k) (I01.cylinderHorizon k) t =
    fun i => cylRead (k + 1) (I01.cylinderHorizon k i) (t (I01.cylinderAddress k i)) := by
  funext i; unfold primaryCylinder cylRead; cases t (I01.cylinderAddress k i) <;> rfl

theorem finite_area (j : ℕ) (y : Y) (A : Address) :
    scaledTriangleArea (primaryExperiment D) j y A = areaRead ((primaryExperiment D).finiteTree j y A) := by
  unfold scaledTriangleArea
  change ENNReal.ofReal (_ * ((((finiteCaller (D.finite j y) A).map _).getD 0 : ℕ) : ℝ)) = areaRead (finitePrimary _ _ _ A)
  unfold finitePrimary
  cases finiteCaller (D.finite j y) A <;> simp [areaRead, callerNode, primaryExperiment]

theorem finite_read (j : ℕ) (y : Y) (n : ℕ) :
    (primaryExperiment D).finiteRead j y n = timeRead (readTime n) ((primaryExperiment D).finiteTree j y (readAddress n)) := by
  change primaryFiniteRead D j y n = timeRead (readTime n) (finitePrimary _ _ _ (readAddress n))
  unfold primaryFiniteRead finitePrimary readAddress
  dsimp only
  cases finiteCaller (D.finite j y) ((Encodable.decode (α := Address) n.unpair.1).getD []) <;> rfl

theorem limit_area (y : Y) (A : Address) : (primaryExperiment D).area y A = areaRead ((primaryExperiment D).tree y A) := by
  change (D.limit y).area A = areaRead ((D.limit y).tree A)
  unfold PrimaryLimit.area PrimaryLimit.node
  cases (D.limit y).tree A <;> rfl

/-- **Joint clause** from convergence at almost every sample. -/
theorem joint_of (hp : IsProbabilityMeasure D.law) (hf : ∀ j, Measurable ((primaryExperiment D).finiteTree j)) (hT : Measurable fun y => (D.limit y).tree)
    (hr : ∀ y n, (D.limit y).read n = timeRead (readTime n) ((D.limit y).tree (readAddress n)))
    (hs : ∀ᵐ y ∂D.law, Still (D.limit y).tree)
    (hc : ∀ᵐ y ∂D.law, ∀ A, Tendsto (fun j => (primaryExperiment D).finiteTree j y A) atTop (𝓝 ((D.limit y).tree A))) :
    L7_2_joint_repaired (primaryExperiment D) := by
  have hS : ∀ k, MeasurableSet ((primaryExperiment D).survival k) := fun k => by
    have e : (primaryExperiment D).survival k = ⋂ i : Fin (k + 1), (fun y => (D.limit y).tree (I01.cylinderAddress k i)) ⁻¹'
        (range Sum.inl ∪ Sum.inr '' ({v : PrimaryNode | ENNReal.ofReal (I01.cylinderHorizon k i) < v.2.2.2.2.1} ∩
          (fun v : PrimaryNode => v.2.2.2.2.2.2.1) ⁻¹' {w | S08.CompactSurvival (I01.cylinderHorizon k i) (1 / (k + 1 : ℝ)) (k + 1) w})) := by
      ext y
      simp only [mem_iInter]
      refine forall_congr' fun i => ?_
      have key : ∀ (q : PrimaryNode → Prop) (x : Unit ⊕ PrimaryNode), (∀ v, x = .inr v → q v) ↔ x ∈ range Sum.inl ∪ Sum.inr '' {v | q v} := by
        rintro q (u | v) <;> simp
      exact key (fun v => ENNReal.ofReal (I01.cylinderHorizon k i) < v.2.2.2.2.1 ∧
        S08.CompactSurvival (I01.cylinderHorizon k i) (1 / (k + 1 : ℝ)) (k + 1) v.2.2.2.2.2.2.1) _
    rw [e]
    refine .iInter fun i => (measurable_pi_apply _).comp hT ?_
    refine measurableSet_range_inl.union (MeasurableSet.inr_image (MeasurableSet.inter ?_ ?_))
    · exact measurableSet_lt measurable_const (by fun_prop)
    · exact (by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.2.2.2.1) (survival_borel _ _ _)
  refine ⟨⟨hf, hT, fun j => ?_, ?_, fun k => ?_⟩, fun j => ?_, ?_, hS, fun k => ?_⟩
  · refine Measurable.of_eval fun A => ?_
    simp only [finite_area]
    exact areaRead_measurable.comp ((measurable_pi_apply A).comp (hf j))
  · refine Measurable.of_eval fun A => ?_
    simp only [limit_area]
    exact areaRead_measurable.comp ((measurable_pi_apply A).comp hT)
  · have e1 : ∀ j, (fun y => (primaryCylinder ((primaryExperiment D).cylinderAddress k) ((primaryExperiment D).cylinderHorizon k)
        ((primaryExperiment D).finiteTree j y), (fun i : Fin (k + 1) => scaledTriangleArea (primaryExperiment D) j y ((primaryExperiment D).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment D).finiteRead j y i))) = fun y => readAll k ((primaryExperiment D).finiteTree j y) := fun j => by
      funext y
      refine Prod.ext (cylinder_eq k _) (Prod.ext (funext fun i => finite_area D j y _) (funext fun i => finite_read D j y _))
    have e2 : (fun y => (primaryCylinder ((primaryExperiment D).cylinderAddress k) ((primaryExperiment D).cylinderHorizon k)
        ((primaryExperiment D).tree y), (fun i : Fin (k + 1) => (primaryExperiment D).area y ((primaryExperiment D).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment D).limitRead y i))) = fun y => readAll k (D.limit y).tree := by
      funext y
      refine Prod.ext (cylinder_eq k _) (Prod.ext (funext fun i => limit_area D y _) (funext fun i => hr y _))
    simp only [e1, e2]
    intro f hfc hfb
    obtain ⟨C, hC⟩ := hfb.exists_norm_le
    have hB := borel_read k
    have hm : Measurable (fun x : ReadSpace k => f x) := Continuous.measurable (α := ReadSpace k) hfc
    have hi : ∀ g : Y → ReadSpace k, Measurable g → ∫ x, f x ∂((D.law.restrict ((primaryExperiment D).survival k)).map g) =
        ∫ y, f (g y) ∂(D.law.restrict ((primaryExperiment D).survival k)) := fun g hg =>
      integral_map hg.aemeasurable hm.aestronglyMeasurable
    change Tendsto (fun j => ∫ x, f x ∂((D.law.restrict _).map _)) atTop (𝓝 (∫ x, f x ∂((D.law.restrict _).map _)))
    rw [hi (fun y => readAll k (D.limit y).tree) ((readAll_measurable k).comp hT)]
    simp only [fun j => hi (fun y => readAll k ((primaryExperiment D).finiteTree j y)) ((readAll_measurable k).comp (hf j))]
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun j => (hm.comp ((readAll_measurable k).comp (hf j))).aestronglyMeasurable)
      (integrable_const C) (fun j => Eventually.of_forall fun y => hC _ ⟨_, rfl⟩) (ae_restrict_of_ae ?_)
    filter_upwards [hs, hc] with y h1 h2
    exact (hfc.tendsto _).comp ((readAll_continuousAt k h1).tendsto.comp (tendsto_pi_nhds.2 h2))
  · refine Measurable.of_eval fun n => ?_
    simp only [finite_read]
    exact (timeRead_measurable _).comp ((measurable_pi_apply _).comp (hf j))
  · refine Measurable.of_eval fun n => ?_
    change Measurable fun y => (D.limit y).read n
    simp only [hr]
    exact (timeRead_measurable _).comp ((measurable_pi_apply _).comp hT)
  · change Measurable (primaryCylinder (I01.cylinderAddress k) (I01.cylinderHorizon k))
    rw [show primaryCylinder (I01.cylinderAddress k) (I01.cylinderHorizon k) = fun t i => cylRead (k + 1) (I01.cylinderHorizon k i)
      (t (I01.cylinderAddress k i)) from funext (cylinder_eq k)]
    exact Measurable.of_eval fun i => (cylRead_measurable _ _).comp (measurable_pi_apply _)

end any

end CriticalFK.P661
