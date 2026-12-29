import CriticalFK.P07GaussianCountable
import CriticalFK.P07DensityMap
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Basic.Denumerable

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace CriticalFK.P07.Gaussian

theorem infinitePi_prefix (P : ℕ → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)] (k : ℕ) :
    (Measure.infinitePi P).map (fun x (i : Fin k) => x i) =
      Measure.pi (fun i : Fin k => P i) := by
  rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

theorem sequence_measure_ext (μ ν : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ k, μ.map (fun x (i : Fin k) => x i) = ν.map (fun x (i : Fin k) => x i)) : μ = ν := by
  apply IsProjectiveLimit.unique (P := fun I : Finset ℕ => μ.map I.restrict) (fun I => rfl)
  intro I
  let k := I.sup id + 1
  let j : I → Fin k := fun i => ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  let f : (Fin k → ℝ) → I → ℝ := fun x i => x (j i)
  have hf : Measurable f := by fun_prop
  have he : I.restrict = f ∘ (fun (x : ℕ → ℝ) (i : Fin k) => x i) := rfl
  change ν.map I.restrict = μ.map I.restrict
  rw [he, ← Measure.map_map hf (by fun_prop), ← Measure.map_map hf (by fun_prop), h k]

theorem standard_product_coordinates :
    LFPPAnalyticity.GaussianLikelihood.HasStandardGaussianCoordinates
      (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) id := by
  intro k
  refine ⟨?_, infinitePi_prefix _ k⟩
  exact (measurable_pi_iff.mpr fun i : Fin k => measurable_pi_apply (i : ℕ)).aemeasurable

/-- An actual density for the whole countable product, including normalization. -/
theorem nat_gaussian_product_density (δ : ℕ → ℝ) (hs : Summable (fun i => ‖δ i‖))
    (hb : ∀ i, |δ i| ≤ 1 / 4) :
    ∃ q : (ℕ → ℝ) → ℝ≥0∞, Measurable q ∧
      Measure.infinitePi (fun i => gaussianReal 0 (1 + δ i).toNNReal) =
        (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)) ≤
        ENNReal.ofReal (Real.exp (∑' i, δ i ^ 2)) := by
  let μ := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)
  let q : (ℕ → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (spectralDensity δ x)
  have hq : Measurable q := (measurable_spectralDensity δ).ennreal_ofReal
  obtain ⟨hp,hl⟩ := spectralDensity_law μ id measurable_id standard_product_coordinates δ hs hb
  haveI : IsProbabilityMeasure (μ.withDensity q) := hp
  have he : μ.withDensity q =
      Measure.infinitePi (fun i => gaussianReal 0 (1 + δ i).toNNReal) := by
    apply sequence_measure_ext
    intro k
    rw [infinitePi_prefix]
    refine (hl k).map_eq.trans ?_
    congr 1
    funext i
    congr 1
    exact (Real.toNNReal_of_nonneg (by linarith [neg_abs_le (δ i), hb i])).symm
  refine ⟨q,hq,he.symm,?_⟩
  have hh := lintegral_spectralDensity_sq_le μ id measurable_id standard_product_coordinates
    δ hs (fun i => (hb i).trans (by norm_num))
  simpa only [q, id_eq, ← ENNReal.ofReal_pow (spectralDensity_nonneg δ _) 2] using hh

/-- Reindexing gives the same result for any countably infinite eigenbasis. -/
theorem countable_gaussian_product_density {I : Type*} [Countable I] [Infinite I]
    (δ : I → ℝ) (hs : Summable (fun i => ‖δ i‖)) (hb : ∀ i, |δ i| ≤ 1 / 4) :
    ∃ q : (I → ℝ) → ℝ≥0∞, Measurable q ∧
      Measure.infinitePi (fun i => gaussianReal 0 (1 + δ i).toNNReal) =
        (Measure.infinitePi (fun _ : I => gaussianReal 0 1)).withDensity q ∧
      (∫⁻ x, q x ^ 2 ∂Measure.infinitePi (fun _ : I => gaussianReal 0 1)) ≤
        ENNReal.ofReal (Real.exp (∑' i, δ i ^ 2)) := by
  let e : ℕ ≃ I := Classical.choice inferInstance
  have hse : Summable (fun n => ‖δ (e n)‖) := e.summable_iff.mpr hs
  obtain ⟨q,hq,he,hbound⟩ := nat_gaussian_product_density (fun n => δ (e n)) hse
    (fun n => hb (e n))
  have hout := map_density_secondMoment
    (Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1))
    (Measure.infinitePi (fun n => gaussianReal 0 (1 + δ (e n)).toNNReal))
    q hq he _ hbound (fun x i => x (e.symm i)) (by fun_prop)
  simp only [Measure.map_infinitePi_infinitePi_of_inj e.symm.injective,
    e.apply_symm_apply, e.tsum_eq (fun i => δ i ^ 2)] at hout
  exact hout

end CriticalFK.P07.Gaussian
