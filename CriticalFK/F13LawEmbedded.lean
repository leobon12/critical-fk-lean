import CriticalFK.F13Law
import CriticalFK.F13ReadoutMeasurable

open Set Filter Topology TopologicalSpace MeasureTheory
open scoped ENNReal NNReal

namespace CriticalFK.F13

/-- A version which constructs the measurable GHP observations, rather than
assuming their measurability. Vertex areas and graph data are the inputs.
The hypotheses need hold only almost surely on each original sample space. -/
theorem corollary13_inLaw_of_embedded_core
    (X : ℕ → ST3.RandomElement ST3.JointWithMesh) (Y : ST3.RandomElement ST3.JointState)
    (M : ∀ n, (X n).Sample → CompactMM.{0}) (N : Y.Sample → CompactMM.{0})
    (a : ∀ n, (X n).Sample → ST3.AreaMeasure)
    (ha : ∀ n, @Measurable _ _ (X n).sampleMeasurable _ (a n))
    (hrep : ∀ n, ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
      RepresentsEmbedded (a n ω) (ST3.jointGraph ((X n).value ω).1) (M n ω))
    (hmesh : ∀ n, ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
      levyProkhorovEDist (a n ω : Measure ST3.Sphere)
        (ST3.jointArea ((X n).value ω).1 : Measure ST3.Sphere) ≤
          (((X n).value ω).2 : ℝ≥0∞))
    (hlimit : ∀ᵐ ω ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable),
      RepresentsEmbedded (ST3.jointArea (Y.value ω)) (ST3.jointGraph (Y.value ω)) (N ω))
    (hjoint : ST3.JointConvergenceWithMesh X Y) :
    ∃ (v : ∀ n, (X n).Sample → GHPspace.{0}) (w : Y.Sample → GHPspace.{0})
      (hv : ∀ n, @Measurable _ _ (X n).sampleMeasurable _ (v n))
      (hw : @Measurable _ _ Y.sampleMeasurable _ w),
      (∀ n, ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
        v n ω = toGHPspace (M n ω)) ∧
      (∀ᵐ ω ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable),
        w ω = toGHPspace (N ω)) ∧
      ST3.ConvergesInLaw (fun n => ghpJointRandom (X n) (v n) (hv n))
        (ghpJointRandom (Y.map zeroMesh zeroMesh_continuous.measurable) w hw) := by
  classical
  have hK (n : ℕ) : @Measurable _ _ (X n).sampleMeasurable _
      (fun ω => ST3.jointGraph ((X n).value ω).1) := by
    letI := (X n).sampleMeasurable
    have h : Continuous (fun p : ST3.JointWithMesh => ST3.jointGraph p.1) :=
      (continuous_fst.comp continuous_snd).comp continuous_fst
    exact h.measurable.comp (X n).measurable_value
  have he (n : ℕ) : ∃ v : (X n).Sample → GHPspace.{0},
      @Measurable _ _ (X n).sampleMeasurable _ v ∧
      ∀ᵐ ω ∂((X n).probability : @Measure (X n).Sample (X n).sampleMeasurable),
        v ω = toGHPspace (M n ω) := by
    letI := (X n).sampleMeasurable
    exact exists_measurable_toGHPspace_core (X n).probability (a n) _ (M n)
      (ha n) (hK n) (hrep n)
  choose v hv hev using he
  have hwex : ∃ w : Y.Sample → GHPspace.{0}, @Measurable _ _ Y.sampleMeasurable _ w ∧
      ∀ᵐ ω ∂(Y.probability : @Measure Y.Sample Y.sampleMeasurable),
        w ω = toGHPspace (N ω) := by
    letI := Y.sampleMeasurable
    have hYa : Continuous ST3.jointArea := continuous_fst
    have hYk : Continuous ST3.jointGraph := continuous_fst.comp continuous_snd
    exact exists_measurable_toGHPspace_core Y.probability _ _ N
      (hYa.measurable.comp Y.measurable_value)
      (hYk.measurable.comp Y.measurable_value) hlimit
  obtain ⟨w, hw, hew⟩ := hwex
  refine ⟨v, w, hv, hw, hev, hew, corollary13_inLaw_core X Y v w hv hw ?_ ?_ hjoint⟩
  · intro n
    filter_upwards [hrep n, hmesh n, hev n] with ω hr hm heq
    let d : EmbeddedData := ⟨(a n ω, ST3.jointGraph ((X n).value ω).1), M n ω, hr⟩
    exact ⟨d, rfl, hm, (embeddedReadout_eq d _ hr).trans heq.symm⟩
  · filter_upwards [hlimit, hew] with ω hr heq
    let d : EmbeddedData :=
      ⟨(ST3.jointArea (Y.value ω), ST3.jointGraph (Y.value ω)), N ω, hr⟩
    exact ⟨d, rfl, rfl, (embeddedReadout_eq d _ hr).trans heq.symm⟩

end CriticalFK.F13
