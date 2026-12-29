import CriticalFK.P493PlanDefs
import CriticalFK.P493Diameter

/-! The continuous test on the sphere which reads a test through the closure map of a piece. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P714
open S48 P493

theorem pull_test (φ : S07.ClosureMap) {f : ST3.Sphere → ℝ} (hf : Continuous f) :
    ∃ g : ST3.Sphere → ℝ, Continuous g ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g (OnePoint.some z) = f (OnePoint.some (ext φ z)) := by
  let e : S07.ClosedDisk → ST3.Sphere := fun z => OnePoint.some z.val
  have hc : Continuous e := OnePoint.continuous_coe.comp continuous_subtype_val
  have he : IsClosedEmbedding e := hc.isClosedEmbedding
    (fun a b h => Subtype.ext (OnePoint.coe_injective h))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he
    (⟨fun z => f (OnePoint.some (φ z)), hf.comp (OnePoint.continuous_coe.comp φ.continuous)⟩ :
      C(S07.ClosedDisk, ℝ))
  refine ⟨g, g.continuous, fun z hz => ?_⟩
  have h := DFunLike.congr_fun hg ⟨z, hz⟩
  simpa [e, S48.ext, hz] using h

/-- Uniform continuity of a test on the closed disc, in the plane distance. -/
theorem plane_test {f : ST3.Sphere → ℝ} (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
      dist u v < δ → |f (OnePoint.some u) - f (OnePoint.some v)| < η := by
  have h := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous
    (hf.comp OnePoint.continuous_coe).continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h η hη
  exact ⟨δ, hδ, fun u hu v hv huv => h u hu v hv huv⟩

theorem sphere_test {g : ST3.Sphere → ℝ} (hg : Continuous g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ u v, dist u v < δ → |g u - g v| < η := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) η hη
  exact ⟨δ, hδ, fun u v huv => h huv⟩

theorem samePoint_involutive {m n : ℕ+} (t : ST1.Flag m) (t' : ST1.Flag n) (p : ST1.Triangle) :
    samePoint t t' (samePoint t t' p) = p := by
  unfold samePoint
  split_ifs
  · rfl
  · exact swapCorners_involutive p

/-- Two placed points of the same flag give near values: `q` is the point at which `ChildAgree` is read. -/
theorem point_compare {φ : S07.ClosureMap}
    (hφ : ext φ '' Metric.closedBall 0 1 ⊆ Metric.closedBall 0 1)
    {f g : ST3.Sphere → ℝ}
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g (OnePoint.some z) = f (OnePoint.some (ext φ z)))
    {η δ δ' : ℝ}
    (h1 : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ∀ v ∈ Metric.closedBall (0 : ℂ) 1,
      dist u v < δ → |f (OnePoint.some u) - f (OnePoint.some v)| < η)
    (h2 : ∀ u v, dist u v < δ' → |g u - g v| < η)
    {x y y' : ST3.Sphere} (hx : x ∈ closedDisc) (hy : y ∈ closedDisc)
    (hxy : dist (plane x) (ext φ (plane y)) < δ) (hyy : dist y y' < δ') :
    |f x - g y'| ≤ 2 * η := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have a1 := abs_lt.1 (h1 u hu _ (hφ ⟨v, hv, rfl⟩) hxy)
  have a2 := abs_lt.1 (h2 _ _ hyy)
  rw [hg v hv] at a2
  rw [abs_le]
  change (_ : ℝ) ≤ f (OnePoint.some u) - g y' ∧ _
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The area of the piece in the limit, tested on the sphere of the child. -/
theorem integral_pieceArea {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (ω : Ω) (i : ℕ)
    (hr : RegularDisk (T.disk (T.shift i ω))) {f g : ST3.Sphere → ℝ} (hf : Continuous f)
    (hgc : Continuous g)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g (OnePoint.some z) = f (OnePoint.some (T.map ω i z))) :
    ∫ x, f x ∂planPieceArea T ω i = S07.jumpSize (T.path ω) i ^ 2 *
      ∫ x, g x ∂(T.disk (T.shift i ω)).area.map OnePoint.some := by
  have hm : Measurable fun z : ℂ => (OnePoint.some (T.map ω i z) : ST3.Sphere) :=
    OnePoint.continuous_coe.measurable.comp (measurable_ext _)
  unfold planPieceArea
  rw [integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul,
    integral_map hm.aemeasurable hf.aestronglyMeasurable,
    integral_map OnePoint.continuous_coe.measurable.aemeasurable hgc.aestronglyMeasurable]
  congr 1
  apply integral_congr_ae
  have h0 : ∀ᵐ z ∂(T.disk (T.shift i ω)).area, z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [ae_iff]; exact hr.2.2.1
  filter_upwards [h0] with z hz
  exact (hg z (Metric.ball_subset_closedBall hz)).symm

#print axioms integral_pieceArea
#print axioms point_compare
end CriticalFK.P714
