import CriticalFK.P414Topology
import CriticalFK.P414Inverse
import CriticalFK.S22StatementsJoint

/-! P414: U11.7e, p.212. The distance coordinate of the whole joint state is multiplied by a
deterministic convergent factor; area, loops and mesh are untouched. -/
noncomputable section
open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal
namespace CriticalFK.P414

/-- Multiply the height of one graph point. -/
def scalePoint (l : ℝ≥0) (p : ST3.GraphPoint) : ST3.GraphPoint := ⟨p.first, p.second, l * p.height⟩

theorem scalePoint_continuous :
    Continuous (Function.uncurry scalePoint) := by
  obtain ⟨e, he⟩ := ST3.graphPoint_product_homeomorph
  have hc : Continuous fun q : ℝ≥0 × ST3.GraphPoint =>
      ((e q.2).1, (e q.2).2.1, q.1 * (e q.2).2.2) := by fun_prop
  have h : Function.uncurry scalePoint = fun q : ℝ≥0 × ST3.GraphPoint =>
      e.symm ((e q.2).1, (e q.2).2.1, q.1 * (e q.2).2.2) := by
    funext q
    apply e.injective
    rw [e.apply_symm_apply, he, he]
    rfl
  rw [h]
  exact e.symm.continuous.comp hc

theorem scalePoint_continuous_right (l : ℝ≥0) : Continuous (scalePoint l) :=
  scalePoint_continuous.comp (continuous_const.prodMk continuous_id)

def scaleGraph (l : ℝ≥0) (K : ST3.DistanceGraph) : ST3.DistanceGraph :=
  NonemptyCompacts.map (scalePoint l) (scalePoint_continuous_right l) K

theorem scaleGraph_coe (l : ℝ≥0) (K : ST3.DistanceGraph) :
    (scaleGraph l K : Set ST3.GraphPoint) = scalePoint l '' K := rfl

theorem scaleGraph_continuous : Continuous (Function.uncurry scaleGraph) := by
  apply NonemptyCompacts.isEmbedding_toCompacts.continuous_iff.mpr
  have hf : Continuous fun q : ℝ≥0 × ST3.DistanceGraph => q.2.toCompacts :=
    NonemptyCompacts.continuous_toCompacts.comp continuous_snd
  have hg : Continuous (Function.uncurry
      fun (q : ℝ≥0 × ST3.DistanceGraph) (p : ST3.GraphPoint) => scalePoint q.1 p) :=
    scalePoint_continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  exact hf.compacts_map' hg

/-- Multiply the distance coordinate of the joint state. -/
def scaleState (l : ℝ≥0) (x : ST3.JointWithMesh) : ST3.JointWithMesh :=
  (ST3.jointState (ST3.jointArea x.1) (scaleGraph l (ST3.jointGraph x.1)) (ST3.jointLoops x.1), x.2)

theorem jointGraph_continuous : Continuous ST3.jointGraph :=
  (continuous_fst.comp continuous_snd : Continuous
    fun x : ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection => x.2.1)

theorem scaleState_continuous : Continuous (Function.uncurry scaleState) := by
  have h1 : Continuous ST3.jointArea := (continuous_fst : Continuous
    fun x : ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection => x.1)
  have h3 : Continuous ST3.jointLoops := (continuous_snd.comp continuous_snd : Continuous
    fun x : ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection => x.2.2)
  have hx : Continuous fun q : ℝ≥0 × ST3.JointWithMesh => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hG : Continuous fun q : ℝ≥0 × ST3.JointWithMesh =>
      scaleGraph q.1 (ST3.jointGraph q.2.1) :=
    scaleGraph_continuous.comp (continuous_fst.prodMk (jointGraph_continuous.comp hx))
  have hj : Continuous fun q : ℝ≥0 × ST3.JointWithMesh =>
      ST3.jointState (ST3.jointArea q.2.1) (scaleGraph q.1 (ST3.jointGraph q.2.1))
        (ST3.jointLoops q.2.1) :=
    ((h1.comp hx).prodMk (hG.prodMk (h3.comp hx)) : Continuous
      fun q : ℝ≥0 × ST3.JointWithMesh => ((ST3.jointArea q.2.1,
        scaleGraph q.1 (ST3.jointGraph q.2.1), ST3.jointLoops q.2.1) :
          ST3.AreaMeasure × ST3.DistanceGraph × ST3.LoopCollection))
  exact hj.prodMk (continuous_snd.comp continuous_snd)

theorem scaleState_finite {n : ℕ+} (l a : ℝ≥0) (s : ST1.Sample n) :
    scaleState l (S22.finiteObservation a s) = S22.finiteObservation (l * a) s := by
  have h : scaleGraph l (S22.finiteGraphInTarget s a) = S22.finiteGraphInTarget s (l * a) := by
    apply SetLike.coe_injective
    rw [scaleGraph_coe]
    change scalePoint l '' range _ = range _
    rw [← range_comp]
    congr 1
    funext uv
    simp only [Function.comp_apply, scalePoint, mul_assoc]
  change (ST3.jointState _ (scaleGraph l (S22.finiteGraphInTarget s a)) _, _) = _
  rw [h]
  rfl

theorem scaleState_target (D : ST2.DGMetric) (l c : ℝ≥0) (hlc : l * c = 1)
    (x : ST2.State × ST3.LoopCollection) :
    scaleState l (S22.targetObservation D c x) = S22.targetObservation D 1 x := by
  have h : scaleGraph l (ST3.metricGraph (S22.targetMetric D c x.1.1)) =
      ST3.metricGraph (S22.targetMetric D 1 x.1.1) := by
    have hm (z : ST3.Sphere × ST3.Sphere) :
        l * S22.targetMetric D c x.1.1 z = S22.targetMetric D 1 x.1.1 z := by
      simp only [S22.targetMetric, ContinuousMap.coe_mk, Real.toNNReal_coe]
      rw [← mul_assoc, hlc]
    apply SetLike.coe_injective
    rw [scaleGraph_coe, ST3.metricGraph_coe, ST3.metricGraph_coe]
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      change l * q.height = _
      rw [show q.height = _ from hq]
      exact hm _
    · intro hp
      refine ⟨⟨p.first, p.second, S22.targetMetric D c x.1.1 (p.first, p.second)⟩, rfl, ?_⟩
      change ST3.GraphPoint.mk _ _ _ = p
      rw [hm, ← show p.height = _ from hp]
  change (ST3.jointState _ (scaleGraph l (ST3.metricGraph (S22.targetMetric D c x.1.1))) _, _) = _
  rw [h]
  rfl

theorem integral_finite_scale (h : CriticalFK.S22.U11_7b) (n : ℕ+) (l a : ℝ≥0)
    (f : BoundedContinuousFunction ST3.JointWithMesh ℝ) :
    ∫ x, f (scaleState l x) ∂S22.finiteJointMeasure n a =
      ∫ x, f x ∂S22.finiteJointMeasure n (l * a) := by
  have hs : Measurable fun x => f (scaleState l x) :=
    (f.continuous.comp (scaleState_continuous.comp
      (continuous_const.prodMk continuous_id))).measurable
  unfold S22.finiteJointMeasure
  rw [integral_map (h.2.1 n a).1.aemeasurable hs.aestronglyMeasurable,
    integral_map (h.2.1 n (l * a)).1.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  simp only [scaleState_finite]

/-- Joint continuous rescaling; the same text as `I01.JointRescalingTransfer`, with U11.7b only. -/
theorem joint_rescaling (h : CriticalFK.S22.U11_7b)
    (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (u v : ℕ → ℝ) (n : ℕ → ℕ) (c : ℝ≥0) (hu : ∀ k, 0 < u k) (hv : ∀ k, 0 < v k) (hc : 0 < c)
    (hw : S03.WeakLimit (fun k => S22.finiteJointMeasure ⟨n k + 1, Nat.succ_pos _⟩
      (u k)⁻¹.toNNReal) (S22.targetJointMeasure D c))
    (hl : Tendsto (fun k => v k * u k) atTop (𝓝 (c : ℝ)⁻¹)) :
    S03.WeakLimit (fun k => S22.finiteJointMeasure ⟨n k + 1, Nat.succ_pos _⟩
      (v k).toNNReal) (S22.targetJointMeasure D 1) := by
  have hT := (h.2.2 ξ D hD).2.2.2.2
  refine ⟨fun k => ?_, ?_, fun f => ?_⟩
  · have := (h.2.1 ⟨n k + 1, Nat.succ_pos _⟩ (v k).toNNReal).2
    infer_instance
  · have := (hT 1).2
    infer_instance
  have hl' : Tendsto (fun k => (v k * u k).toNNReal) atTop (𝓝 c⁻¹) := by
    have := (continuous_real_toNNReal.tendsto _).comp hl
    rwa [← NNReal.coe_inv, Real.toNNReal_coe] at this
  have key := weakLimit_parameter hw (fun l x => f (scaleState l x))
    (f.continuous.comp scaleState_continuous) ‖f‖ (fun l x => f.norm_coe_le_norm _) hl'
  have hfm : AEStronglyMeasurable f (S22.targetJointMeasure D 1) :=
    f.continuous.measurable.aestronglyMeasurable
  have hsm (l : ℝ≥0) : Measurable fun x => f (scaleState l x) :=
    (f.continuous.comp (scaleState_continuous.comp
      (continuous_const.prodMk continuous_id))).measurable
  convert key using 2 with k
  · have e : (v k).toNNReal = (v k * u k).toNNReal * (u k)⁻¹.toNNReal := by
      rw [← Real.toNNReal_mul (mul_pos (hv k) (hu k)).le, mul_inv_cancel_right₀ (hu k).ne']
    have hk := integral_finite_scale h ⟨n k + 1, Nat.succ_pos _⟩ (v k * u k).toNNReal
      (u k)⁻¹.toNNReal f
    rw [← e] at hk
    exact hk.symm
  · unfold S22.targetJointMeasure at hfm ⊢
    rw [integral_map (hT 1).1.aemeasurable hfm,
      integral_map (hT c).1.aemeasurable (hsm _).aestronglyMeasurable]
    congr 2
    funext x
    rw [scaleState_target D c⁻¹ c (inv_mul_cancel₀ hc.ne')]

/-- U11.7e from the bare content of P11.14: positive units `b` and, for every size sequence, one
extraction with a deterministic factor. -/
theorem U11_7e_core (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (hex : ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
      ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∃ (s : ℕ → ℕ) (c : ℝ≥0), StrictMono s ∧ 0 < c ∧
        S03.WeakLimit (fun k => S22.finiteJointMeasure ⟨n (s k) + 1, Nat.succ_pos _⟩
          (b (n (s k)))⁻¹.toNNReal) (S22.targetJointMeasure D c))
    (h1 : CriticalFK.S22.U11_7b) (h2 : CriticalFK.S22.E11_22) (h3 : CriticalFK.S22.E11_23) :
    CriticalFK.S22.U11_7e := by
  intro ξ D hD
  refine ⟨fun n => ?_, ?_, fun f => ?_⟩
  · have := (h1.2.1 ⟨n + 1, Nat.succ_pos n⟩ (S22.finiteCalibration D n).toNNReal).2
    infer_instance
  · have := ((h1.2.2 ξ D hD).2.2.2.2 1).2
    infer_instance
  apply CommonSubsequenceLimit_of ℝ (fun n => ∫ x, f x ∂S22.finiteJointMeasure
    ⟨n + 1, Nat.succ_pos n⟩ (S22.finiteCalibration D n).toNNReal)
  intro s hs
  obtain ⟨t, c, ht, hc, hw⟩ := hex ξ D hD s hs.tendsto_atTop
  have hcal := U11_7g_of h2 h3 h1 ξ D hD b (s ∘ t) c hb (hs.comp ht).tendsto_atTop hc hw
  exact ⟨t, ht, (joint_rescaling h1 ξ D hD (fun k => b (s (t k)))
    (fun k => S22.finiteCalibration D (s (t k))) (s ∘ t) c (fun _ => hb _)
    (fun _ => (h3 ξ D hD).1 _) hc hw hcal).2.2 f⟩

/-- U11.7e from the statement P11.14 of S22 at any quantile input. -/
theorem U11_7e_of {E Ω : Type} [MeasurableSpace Ω] {O : IGBlueprint.Window} {W : ℕ → Type}
    {q : S18.QuantileInput E Ω O W} (h : CriticalFK.S22.P11_14 q)
    (h1 : CriticalFK.S22.U11_7b) (h2 : CriticalFK.S22.E11_22) (h3 : CriticalFK.S22.E11_23) :
    CriticalFK.S22.U11_7e :=
  U11_7e_core (fun n => S18.scale q.a (S03.B (n + 1))) h.1 h.2 h1 h2 h3

end CriticalFK.P414
