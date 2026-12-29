import CriticalFK.ST4Finite
import CriticalFK.S22DefsJoint

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ENNReal Classical
namespace CriticalFK.S22

/-- U11.7a, p.211. Density and every approaching vertex pair identify the
whole compact graph; the converse is uniform over all pairs. from: E1.2, T1.1,
P10.10. General deterministic compact-space statement, including noninjective
embeddings and zero distances. Product max and sum metrics have the same
Hausdorff convergence, so the general statement uses Mathlib's product metric. -/
def U11_7a : Prop :=
  ∀ (S : Type) [MetricSpace S] [CompactSpace S] [Nonempty S]
    (V : ℕ → Type) [∀ n, Fintype (V n)] [∀ n, Nonempty (V n)]
    (e : (n : ℕ) → V n → S) (d : (n : ℕ) → V n → V n → ℝ)
    (D : S → S → ℝ), Continuous (Function.uncurry D) →
    (∀ n u v, 0 ≤ d n u v) → (∀ x y, 0 ≤ D x y) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z : S, ∃ u, dist (e n u) z < ε) →
    ((∀ u v : (n : ℕ) → V n, ∀ x y : S,
       Tendsto (fun n => e n (u n)) atTop (𝓝 x) →
       Tendsto (fun n => e n (v n)) atTop (𝓝 y) →
       Tendsto (fun n => d n (u n) (v n)) atTop (𝓝 (D x y))) ↔
      Tendsto (fun n => Metric.hausdorffDist (finiteDistanceGraph (e n) (d n))
        (distanceGraph D)) atTop (𝓝 0)) ∧
    (Tendsto (fun n => Metric.hausdorffDist (finiteDistanceGraph (e n) (d n))
        (distanceGraph D)) atTop (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u v,
        |d n u v-D (e n u) (e n v)| < ε)

/-- U11.7b, p.212. The flag-selected distance is measurable, selected vertices
are within the flag mesh of 0 and 1, and 0<E[tanh Z]<1. from: T1.1, E1.1,
E1.2, P11.14. Includes the concrete ST1-to-ST3 carrier and joint-measurability
obligations; neither is supplied by convergence of marginals. -/
def U11_7b : Prop :=
  (∀ n : ℕ+, Measurable (@sampledDistance n) ∧
    IsProbabilityMeasure (sampledDistanceLaw n) ∧
    ∀ s : ST1.Sample n, ∀ i : Fin 2,
      ST1.rho (ST4.uniformization (ST1.representative s.1).1 s.2
        (ST1.vertexPoint (ST1.representative s.1).1.val (sampledVertex s i.castSucc)))
        (ST1.targetMark i.castSucc) ≤ ST4.flagMesh (ST1.representative s.1).1 s.2) ∧
  (∀ (n : ℕ+) (a : ℝ≥0), Measurable (@finiteObservation n a) ∧
    IsProbabilityMeasure (finiteJointMeasure n a)) ∧
  (∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    IsProbabilityMeasure (targetDistanceLaw D) ∧
    (∀ᵐ z ∂targetDistanceLaw D, 0 < z) ∧
    0 < calibrationResponse (targetDistanceLaw D) 1 ∧
    calibrationResponse (targetDistanceLaw D) 1 < 1 ∧
    ∀ c : ℝ≥0, Measurable (targetObservation D c) ∧
      IsProbabilityMeasure (targetJointMeasure D c))

/-- E11.22, p.212. Moving marked vertices give the sampled-distance limit on
each joint extraction. from: P11.14, U11.7a, U11.7b. The extraction convergence
is the meaning of “on an extraction”, not an assumed existence of extractions. -/
def E11_22 : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (b : ℕ → ℝ) (s : ℕ → ℕ) (c : ℝ≥0),
    (∀ n, 0 < b n) → Tendsto s atTop atTop → 0 < c →
    S03.WeakLimit (fun k => finiteJointMeasure ⟨s k+1, Nat.succ_pos _⟩
      (b (s k))⁻¹.toNNReal) (targetJointMeasure D c) →
    S03.WeakLimit (fun k => (sampledDistanceLaw ⟨s k+1, Nat.succ_pos _⟩).map
      (fun y => y/b (s k))) ((targetDistanceLaw D).map (fun z => (c : ℝ)*z))

/-- U11.7c, p.212. Coincident sampled primal vertices disappear through the
FULL sequence, although they may occur at finite sizes. from: E11.22, P11.14,
U11.7b. -/
def U11_7c : Prop :=
  Tendsto (fun n : ℕ => sampledDistanceLaw ⟨n+1, Nat.succ_pos n⟩ {0}) atTop (𝓝 0)

/-- General bounded inverse fact used in E11.23, p.212. No moments of μ are
assumed; μ may have an atom at zero. from: dominated convergence and IVT. -/
def CalibrationInverse : Prop :=
  ∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ y ∂μ, 0 ≤ y) →
  ∀ t : ℝ, 0 < t → ENNReal.ofReal t < μ (Set.Ioi 0) →
    Continuous (calibrationResponse μ) ∧
    StrictMonoOn (calibrationResponse μ) (Set.Ici 0) ∧
    calibrationResponse μ 0 = 0 ∧
    Tendsto (calibrationResponse μ) atTop (𝓝 (μ (Set.Ioi 0)).toReal) ∧
    (∃! a : ℝ, 0 < a ∧ calibrationResponse μ a = t) ∧
    0 < calibrationRoot μ t ∧ calibrationResponse μ (calibrationRoot μ t) = t

/-- E11.23, p.212. Eventual unique positive calibration, with positive fallback
at every finite exception. from: U11.7b, U11.7c, CalibrationInverse. -/
def E11_23 : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    (∀ n, 0 < finiteCalibration D n) ∧
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃! a : ℝ, 0 < a ∧
        calibrationResponse (sampledDistanceLaw ⟨n+1, Nat.succ_pos n⟩) a =
          calibrationResponse (targetDistanceLaw D) 1) ∧
      calibrationResponse (sampledDistanceLaw ⟨n+1, Nat.succ_pos n⟩)
        (finiteCalibration D n) = calibrationResponse (targetDistanceLaw D) 1

end CriticalFK.S22
