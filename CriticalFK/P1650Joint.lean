import CriticalFK.P1382Tail
import CriticalFK.P505Readout
import CriticalFK.P661Joint

/-! P1650: the joint cylinder laws of L7.2 pass to every recoupling which follows the survival events of the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1650
open I01 P1382

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Every stage carries a copy of the survival events of the limit. -/
def survivalEvents (x : RawSurfaceData Ω) : Events Ω where
  stage _ _ := univ
  limit c := primarySurvival x.primary c
  count j := j

theorem survivalEvents_valid {x : RawSurfaceData Ω} (h : ∀ k, MeasurableSet (primarySurvival x.primary k)) :
    (survivalEvents x).Valid x :=
  fun c => ⟨fun _ => MeasurableSet.univ, h c, Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => mem_univ _⟩

/-- All readouts of number k of one finite map. -/
def stageCode (k : ℕ) (P : ℝ) (z : PalmSample) : P661.ReadSpace k :=
  P661.readAll k (finitePrimary z P (pairAreaUnit P))

theorem stageCode_measurable (k : ℕ) (P : ℝ) : Measurable (stageCode k P) :=
  (P661.readAll_measurable k).comp (Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a)

theorem code_eq (p : PrimaryData Ω) (k j : ℕ) :
    (fun ω => (S12.primaryCylinder ((primaryExperiment p).cylinderAddress k) ((primaryExperiment p).cylinderHorizon k)
      ((primaryExperiment p).finiteTree j ω),
      (fun i : Fin (k + 1) => S12.scaledTriangleArea (primaryExperiment p) j ω ((primaryExperiment p).cylinderAddress k i)),
      (fun i : Fin (k + 1) => (primaryExperiment p).finiteRead j ω i))) =
      fun ω => stageCode k (p.scale j) (p.finite j ω) := by
  funext ω
  exact Prod.ext (P661.cylinder_eq k _) (Prod.ext (funext fun i => P661.finite_area p j ω _)
    (funext fun i => P661.finite_read p j ω _))

/-- The integral over a survival event reads the stage together with one bit. -/
theorem stage_integral {x : RawSurfaceData Ω} {e : Events Ω} {y : RawSurfaceData Ω'} {i k : ℕ}
    {Z : Ω' → RawStage × Bits} (hZ : Measurable Z) (hs : Measurable (stageRead x e i))
    (he : y.primary.law.map Z = x.primary.law.map (stageRead x e i)) (hS : MeasurableSet (e.limit k))
    {φ : PalmSample → ℝ} (hφ : Measurable φ) :
    ∫ ω, (if (Z ω).2 k = true then φ (Z ω).1.1 else 0) ∂y.primary.law =
      ∫ ω in e.limit k, φ (x.primary.finite i ω) ∂x.primary.law := by
  have hm : Measurable fun p : RawStage × Bits => if p.2 k = true then φ p.1.1 else 0 :=
    Measurable.ite (((measurable_pi_apply k).comp measurable_snd : Measurable fun p : RawStage × Bits => p.2 k)
      (measurableSet_singleton true)) (hφ.comp measurable_fst.fst) measurable_const
  rw [← integral_map (f := fun p : RawStage × Bits => if p.2 k = true then φ p.1.1 else 0) hZ.aemeasurable
    hm.aestronglyMeasurable, he, integral_map hs.aemeasurable hm.aestronglyMeasurable, ← integral_indicator hS]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ e.limit k <;> simp [P1382.stageRead, h, rawStage]

theorem joint_of_follows {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {r : ℕ → ℕ}
    (finite_x : ∀ j, Measurable (x.primary.finite j))
    (hx : S12.L7_2_joint_repaired (primaryExperiment x.primary)) (h : Follows x (survivalEvents x) y r) :
    S12.L7_2_joint_repaired (primaryExperiment y.primary) := by
  obtain ⟨⟨-, b2, -, b4, b5⟩, -, b7, b8, b9⟩ := hx
  have hr := h.1.tendsto_atTop
  have hsc : y.primary.scale = x.primary.scale ∘ r := h.2.2.1
  have hP : IsProbabilityMeasure y.primary.law := h.2.1
  have hf := fun j => (finite_law h j).1
  obtain ⟨π, Z, a1, a2, a3, a4, a5⟩ := h.ae fun c => eventually_ge_atTop c
  have hl : ∀ ω, y.primary.limit ω = x.primary.limit (π ω) := fun ω => (a3 ω).1
  have hT : ∀ j, Measurable ((primaryExperiment y.primary).finiteTree j) := fun j =>
    (Measurable.of_eval fun a => P505.finitePrimary_measurable _ _ a :
      Measurable fun z : PalmSample => finitePrimary z (y.primary.scale j) (pairAreaUnit (y.primary.scale j))).comp (hf j)
  have e1 : (primaryExperiment y.primary).tree = (primaryExperiment x.primary).tree ∘ π :=
    funext fun ω => congrArg PrimaryLimit.tree (hl ω)
  have e2 : (primaryExperiment y.primary).area = (primaryExperiment x.primary).area ∘ π :=
    funext fun ω => congrArg PrimaryLimit.area (hl ω)
  have e3 : (primaryExperiment y.primary).limitRead = (primaryExperiment x.primary).limitRead ∘ π :=
    funext fun ω => congrArg PrimaryLimit.read (hl ω)
  have e4 : ∀ k, (primaryExperiment y.primary).survival k = π ⁻¹' (primaryExperiment x.primary).survival k := fun k => by
    ext ω
    change ω ∈ primarySurvival y.primary k ↔ π ω ∈ primarySurvival x.primary k
    simp only [primarySurvival, mem_ofPred_eq, hl]
  refine ⟨⟨hT, e1 ▸ b2.comp a1, fun j => ?_, e2 ▸ b4.comp a1, fun k f hfc hfb => ?_⟩, fun j => ?_,
    e3 ▸ b7.comp a1, fun k => e4 k ▸ a1 (b8 k), b9⟩
  · refine Measurable.of_eval fun A => ?_
    simp only [P661.finite_area]
    exact P661.areaRead_measurable.comp ((measurable_pi_apply A).comp (hT j))
  · have hB := P661.borel_read k
    have hm : Measurable (fun z : P661.ReadSpace k => f z) := Continuous.measurable (α := P661.ReadSpace k) hfc
    obtain ⟨C, hC⟩ := hfb.exists_norm_le
    have hC' : ∀ z, ‖f z‖ ≤ C := fun z => hC _ ⟨z, rfl⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' (stageCode k 0 (x.primary.finite 0 (π (Classical.choice
      (nonempty_of_isProbabilityMeasure y.primary.law))))))
    have hSx := b8 k
    -- the limit
    have hG : Measurable fun ω => ((S12.primaryCylinder ((primaryExperiment x.primary).cylinderAddress k)
        ((primaryExperiment x.primary).cylinderHorizon k) ((primaryExperiment x.primary).tree ω),
        (fun i : Fin (k + 1) => (primaryExperiment x.primary).area ω ((primaryExperiment x.primary).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment x.primary).limitRead ω i)) : P661.ReadSpace k) :=
      ((b9 k).comp b2).prodMk ((Measurable.of_eval fun i => (measurable_pi_apply _).comp b4).prodMk
        (Measurable.of_eval fun i => (measurable_pi_apply _).comp b7))
    have hlim : (y.primary.law.restrict ((primaryExperiment y.primary).survival k)).map (fun ω =>
        ((S12.primaryCylinder ((primaryExperiment y.primary).cylinderAddress k)
          ((primaryExperiment y.primary).cylinderHorizon k) ((primaryExperiment y.primary).tree ω),
        (fun i : Fin (k + 1) => (primaryExperiment y.primary).area ω ((primaryExperiment y.primary).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment y.primary).limitRead ω i)) : P661.ReadSpace k)) =
        (x.primary.law.restrict ((primaryExperiment x.primary).survival k)).map (fun ω =>
        ((S12.primaryCylinder ((primaryExperiment x.primary).cylinderAddress k)
          ((primaryExperiment x.primary).cylinderHorizon k) ((primaryExperiment x.primary).tree ω),
        (fun i : Fin (k + 1) => (primaryExperiment x.primary).area ω ((primaryExperiment x.primary).cylinderAddress k i)),
        (fun i : Fin (k + 1) => (primaryExperiment x.primary).limitRead ω i)) : P661.ReadSpace k)) := by
      rw [← a2, Measure.restrict_map a1 hSx, Measure.map_map hG a1, ← e4 k, e1, e2, e3]
      rfl
    -- the stages
    have hxj := (b5 k f hfc hfb).comp hr
    simp only [Function.comp_def, code_eq] at hxj
    have hφ : ∀ P, Measurable fun z => f (stageCode k P z) := fun P => hm.comp (stageCode_measurable k P)
    have hint : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (g : Y → P661.ReadSpace k), Measurable g →
        ∫ z, f z ∂(μ.map g) = ∫ ω, f (g ω) ∂μ := fun μ g hg =>
      integral_map hg.aemeasurable hm.aestronglyMeasurable
    have hZ2 : ∀ j, MeasurableSet {ω | (Z j ω).2 k = true} := fun j =>
      ((measurable_pi_apply k).comp (a4 j).1.snd : Measurable fun ω => (Z j ω).2 k) (measurableSet_singleton true)
    have hS : MeasurableSet (π ⁻¹' (primaryExperiment x.primary).survival k) := a1 hSx
    have key : Tendsto (fun j => ∫ ω, ((π ⁻¹' (primaryExperiment x.primary).survival k).indicator
        (fun ω => f (stageCode k (y.primary.scale j) (y.primary.finite j ω))) ω -
        if (Z j ω).2 k = true then f (stageCode k (y.primary.scale j) (Z j ω).1.1) else 0) ∂y.primary.law)
        atTop (𝓝 0) := by
      rw [← integral_zero Ω' ℝ (μ := y.primary.law)]
      refine tendsto_integral_of_dominated_convergence (fun _ => C + C) (fun j => ?_) (integrable_const _)
        (fun j => Eventually.of_forall fun ω => (norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_
      · exact ((((hφ _).comp (hf j)).indicator hS).sub
          (Measurable.ite (hZ2 j) ((hφ _).comp (a4 j).1.fst.fst) measurable_const)).aestronglyMeasurable
      · exact (norm_indicator_le_norm_self _ _).trans (hC' _)
      · split_ifs
        · exact hC' _
        · simpa using hC0
      · filter_upwards [a5] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hω.2 k] with j hj
        have h1 : (Z j ω).2 k = decide (π ω ∈ (primaryExperiment x.primary).survival k) := hj.1
        rw [h1, (hω.1 j).1]
        by_cases h2 : π ω ∈ (primaryExperiment x.primary).survival k <;> simp [indicator, h2]
    have hsum := key.add hxj
    rw [zero_add] at hsum
    simp only [code_eq]
    refine (hsum.congr fun j => ?_).trans_eq (congrArg (fun μ : Measure (P661.ReadSpace k) => 𝓝 (∫ z, f z ∂μ)) hlim.symm)
    have i1 : Integrable ((π ⁻¹' (primaryExperiment x.primary).survival k).indicator
        (fun ω => f (stageCode k (y.primary.scale j) (y.primary.finite j ω)))) y.primary.law :=
      Integrable.of_bound (((hφ _).comp (hf j)).indicator hS).aestronglyMeasurable C
        (Eventually.of_forall fun ω => (norm_indicator_le_norm_self _ _).trans (hC' _))
    have i2 : Integrable (fun ω => if (Z j ω).2 k = true then f (stageCode k (y.primary.scale j) (Z j ω).1.1) else 0)
        y.primary.law :=
      Integrable.of_bound (Measurable.ite (hZ2 j) ((hφ _).comp (a4 j).1.fst.fst) measurable_const).aestronglyMeasurable C
        (Eventually.of_forall fun ω => by
          split_ifs
          · exact hC' _
          · simpa using hC0)
    have h3 := stage_integral (k := k) (a4 j).1 (a4 j).2.1 (a4 j).2.2 hSx (hφ (y.primary.scale j))
    have h4 : x.primary.scale (r j) = y.primary.scale j := (congrFun hsc j).symm
    have h5 := hint (x.primary.law.restrict ((primaryExperiment x.primary).survival k)) _
      ((stageCode_measurable k (x.primary.scale (r j))).comp (finite_x (r j)))
    have h6 := hint (y.primary.law.restrict ((primaryExperiment y.primary).survival k)) _
      ((stageCode_measurable k (y.primary.scale j)).comp (hf j))
    rw [integral_sub i1 i2, h3, integral_indicator hS]
    refine Eq.trans ?_ h6.symm
    rw [e4 k]
    refine (congrArg (_ + ·) h5).trans ?_
    rw [h4]
    exact sub_add_cancel _ _
  · refine Measurable.of_eval fun n => ?_
    simp only [P661.finite_read]
    exact (P661.timeRead_measurable _).comp ((measurable_pi_apply _).comp (hT j))

end CriticalFK.P1650
