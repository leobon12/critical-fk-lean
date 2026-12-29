import CriticalFK.P266Observables
import CriticalFK.ST4Convergence
import CriticalFK.P60Graphs

/-! P266: multiplying the scale sequence by a constant multiplies the graph height, on both sides of the limit. -/
noncomputable section
open Set Topology MeasureTheory Filter
open scoped Classical NNReal ENNReal
namespace CriticalFK.P266

def lift (c : ℝ≥0) (p : ST3.GraphPoint) : ST3.GraphPoint := ⟨p.first, p.second, c * p.height⟩

theorem lift_continuous (c : ℝ≥0) : Continuous (lift c) := by
  obtain ⟨e, he⟩ := ST3.graphPoint_product_homeomorph
  have h1 : Continuous fun p : ST3.GraphPoint => (p.first, p.second, p.height) := e.continuous.congr he
  exact graphPoint_continuous (continuous_fst.comp h1) ((continuous_fst.comp continuous_snd).comp h1)
    (continuous_const.mul ((continuous_snd.comp continuous_snd).comp h1))

/-- The scaling of the joint state. -/
def scaleState (c : ℝ≥0) (x : ST3.JointWithMesh) : ST3.JointWithMesh :=
  (ST3.jointState (ST3.jointArea x.1) ((ST3.jointGraph x.1).map (lift c) (lift_continuous c)) (ST3.jointLoops x.1), x.2)

theorem scaleState_continuous (c : ℝ≥0) : Continuous (scaleState c) := by
  have h1 : Continuous fun x : ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection =>
      (x.1, x.2.1.map (lift c) (lift_continuous c), x.2.2) :=
    continuous_fst.prodMk (((lift_continuous c).nonemptyCompacts_map.comp (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  have h2 : Continuous fun x : ST3.JointState =>
      ST3.jointState (ST3.jointArea x) ((ST3.jointGraph x).map (lift c) (lift_continuous c)) (ST3.jointLoops x) := h1
  exact (h2.comp continuous_fst).prodMk continuous_snd

theorem scaleState_measurable (c : ℝ≥0) : Measurable (scaleState c) := by
  have := ST3.jointState_polish
  exact (scaleState_continuous c).measurable

theorem finiteValue_scale {n : ℕ+} (a c : ℝ≥0) (s : ST4.Sample n) :
    ST4.finiteValue (c * a) s = scaleState c (ST4.finiteValue a s) := by
  have h : ST4.distanceGraph (ST1.representative s.1).1 s.2 (c * a) =
      (ST4.distanceGraph (ST1.representative s.1).1 s.2 a).map (lift c) (lift_continuous c) := by
    apply TopologicalSpace.NonemptyCompacts.ext
    rw [TopologicalSpace.NonemptyCompacts.coe_map]
    change range _ = lift c '' range _
    rw [← range_comp]
    congr 1; funext p
    exact congrArg (fun h : ℝ≥0 => (⟨_, _, h⟩ : ST3.GraphPoint)) (mul_assoc c a _)
  unfold ST4.finiteValue ST4.labeledValue
  rw [h]; rfl

theorem fullGraph_scale (c : ℝ≥0) (d : C(ST3.Sphere × ST3.Sphere, ℝ)) :
    ST4.fullGraph ((c : ℝ) • d) = (ST4.fullGraph d).map (lift c) (lift_continuous c) := by
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [TopologicalSpace.NonemptyCompacts.coe_map, ST4.fullGraph_spec_of P60.FullGraphExists_of,
    ST4.fullGraph_spec_of P60.FullGraphExists_of]
  have hc : ∀ q, Real.toNNReal (((c : ℝ) • d) q) = c * Real.toNNReal (d q) := by
    intro q
    change Real.toNNReal ((c : ℝ) * d q) = _
    exact (Real.toNNReal_mul (NNReal.coe_nonneg c)).trans (congrArg (· * Real.toNNReal (d q)) Real.toNNReal_coe)
  ext p; constructor
  · intro hp
    change p.height = _ at hp
    exact ⟨⟨p.first, p.second, Real.toNNReal (d (p.first, p.second))⟩, rfl, by
      change (⟨_, _, _⟩ : ST3.GraphPoint) = p
      rw [← hc, ← hp]⟩
  · rintro ⟨q, hq, rfl⟩
    change q.height = _ at hq
    change c * q.height = Real.toNNReal (((c : ℝ) • d) (q.first, q.second))
    rw [hc, hq]

theorem targetValue_scale (c : ℝ≥0) (M : ST2.HMinusOne → ST2.SphereDistance) (s : ST4.DecoratedSample) :
    ST4.targetValue (ST4.rescaleMetric c M) s = scaleState c (ST4.targetValue M s) := by
  unfold ST4.targetValue ST4.rescaleMetric
  rw [fullGraph_scale]; rfl

theorem finiteLaw_scale (n : ℕ+) (a c : ℝ≥0) :
    (ST4.finiteRandom n (c * a)).law = (ST4.finiteRandom n a).law.map (scaleState c) := by
  apply Subtype.ext
  change ((ST4.finiteRandom n (c * a)).law : Measure _) = ((ST4.finiteRandom n a).law : Measure _).map (scaleState c)
  rw [ST4.finiteRandom_exact_of FiniteSetup_of, ST4.finiteRandom_exact_of FiniteSetup_of,
    Measure.map_map (scaleState_measurable c) (FiniteSetup_of.2.2 n a)]
  congr 1; funext s; exact finiteValue_scale a c s

theorem targetMeasurable_scale (c : ℝ≥0) {M : ST2.HMinusOne → ST2.SphereDistance} (h : ST4.TargetMeasurable M) :
    ST4.TargetMeasurable (ST4.rescaleMetric c M) := by
  have e : ST4.targetValue (ST4.rescaleMetric c M) = scaleState c ∘ ST4.targetValue M :=
    funext (targetValue_scale c M)
  unfold ST4.TargetMeasurable
  rw [e]; exact (scaleState_measurable c).comp h

theorem targetLaw_scale (c : ℝ≥0) {M : ST2.HMinusOne → ST2.SphereDistance} (h : ST4.TargetMeasurable M) :
    ST4.targetLaw (ST4.rescaleMetric c M) = (ST4.targetLaw M).map (scaleState c) := by
  apply Subtype.ext
  change (ST4.targetLaw _ : Measure _) = (ST4.targetLaw M : Measure _).map (scaleState c)
  rw [ST4.targetLaw_exact_of _ (targetMeasurable_scale c h), ST4.targetLaw_exact_of _ h,
    Measure.map_map (scaleState_measurable c) h]
  congr 1; funext s; exact targetValue_scale c M s

theorem scale_positiveVanishing {a : ST4.Scales} (h : ST4.PositiveVanishing a) {c : ℝ≥0} (hc : 0 < c) :
    ST4.PositiveVanishing fun n => c * a n := by
  refine ⟨fun n => mul_pos hc (h.1 n), ?_⟩
  simpa only [mul_zero] using h.2.const_mul c

theorem scale_jointLimit {a : ST4.Scales} {M : ST2.HMinusOne → ST2.SphereDistance} (h : ST4.JointLimit a M)
    (c : ℝ≥0) : ST4.JointLimit (fun n => c * a n) (ST4.rescaleMetric c M) := by
  refine ⟨targetMeasurable_scale c h.1, ?_⟩
  have := ST3.jointState_polish
  simp only [finiteLaw_scale, targetLaw_scale c h.1]
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 (scaleState_continuous c)

theorem scale_meshLimit {a : ST4.Scales} (h : ST4.MeshLimit a) (c : ℝ≥0) :
    ST4.MeshLimit fun n => c * a n := by
  intro ε hε
  refine (h ε hε).congr fun k => ?_
  rw [finiteLaw_scale]
  change _ = ((ST4.finiteRandom _ _).law : Measure _).map (scaleState c) _
  rw [Measure.map_apply (scaleState_measurable c)
    (measurableSet_lt measurable_const (measurable_snd.coe_nnreal_real))]
  rfl

theorem remark_scaling (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (_ : ST2.IsCriticalDG ξ D) (a : ST4.Scales)
    (h : ST4.Calibrated D a) (c : ℝ≥0) (hc : 0 < c) :
    ST4.PositiveVanishing (fun n => c * a n) ∧
      ST4.JointLimit (fun n => c * a n) (ST4.rescaleMetric c (ST4.criticalMetric D)) ∧
      ST4.MeshLimit (fun n => c * a n) :=
  ⟨scale_positiveVanishing h.1 hc, scale_jointLimit h.2.1 c, scale_meshLimit h.2.2 c⟩

#print axioms remark_scaling
end CriticalFK.P266
