import MoT.S03F3B
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace CriticalFK.P07.Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem finite_process {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
    (h : IsGaussianProcess X μ) : HasGaussianLaw (fun ω i => X i ω) μ := by
  classical
  exact (h.hasGaussianLaw Finset.univ).map
    { toFun := fun x i => x ⟨i, Finset.mem_univ i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem three_values {T S : Type*} {X : T → Ω → ℝ}
    (h : IsGaussianProcess X μ) (s₁ s₂ s₃ : S → T) (p q r : S → ℝ) :
    IsGaussianProcess (fun i ω => p i * X (s₁ i) ω + q i * X (s₂ i) ω +
      r i * X (s₃ i) ω) μ := by
  classical
  apply h.of_isGaussianProcess
  intro i
  refine ⟨{s₁ i, s₂ i, s₃ i},
    { toFun := fun x => p i * x ⟨s₁ i, by simp⟩ +
        q i * x ⟨s₂ i, by simp⟩ + r i * x ⟨s₃ i, by simp⟩
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }, ?_⟩
  intro ω
  rfl

theorem path_event {B : Set C(ℝ, ℝ)} (hB : MeasurableSet B) :
    ∃ B' : Set (ℝ → ℝ), MeasurableSet B' ∧
      B = (fun X : C(ℝ, ℝ) => fun t => X t) ⁻¹' B' := by
  have hsig : (ContinuousMap.measurableSpace : MeasurableSpace C(ℝ, ℝ)) ≤
      MeasurableSpace.comap (fun X : C(ℝ, ℝ) => fun t => X t) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine iSup_le fun t => ?_
    rintro B ⟨D, hD, rfl⟩
    exact ⟨(fun f : ℝ → ℝ => f t) ⁻¹' D, measurable_pi_apply t hD, rfl⟩
  obtain ⟨B', hB', he⟩ := hsig B hB
  exact ⟨B', hB', he.symm⟩

theorem indep_path_of_indep_evaluations {E : Type*} [MeasurableSpace E]
    {X : Ω → E} {Y : Ω → C(ℝ, ℝ)}
    (h : IndepFun X (fun ω t => Y ω t) μ) : IndepFun X Y μ := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro A B hA hB
  obtain ⟨B', hB', rfl⟩ := path_event hB
  exact h.measure_inter_preimage_eq_mul A B' hA hB'

end CriticalFK.P07.Gaussian
