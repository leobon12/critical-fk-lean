import CriticalFK.P162ReferenceIID
import CriticalFK.P162ReferenceBins

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma move_probability_of_prefix {q : ℤ → ℝ} {μ : Measure RawSequence}
    [IsProbabilityMeasure μ]
    (hm : ∀ n, μ.map (fun w (i : Fin n) => w i) = Measure.pi (fun _ : Fin n => P33.moveLaw q)) :
    IsProbabilityMeasure (P33.moveLaw q) := by
  letI : SigmaFinite (P33.moveLaw q) :=
    Measure.sigmaFinite_iff_measure_singleton_lt_top.mpr fun a => by
      rw [P33.moveLaw_singleton]; exact ENNReal.ofReal_lt_top
  have h := congrArg (fun ν : Measure (Fin 1 → RawMove) => ν univ) (hm 1)
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_pi_apply _) MeasurableSet.univ] at h
  refine ⟨?_⟩
  simpa only [preimage_univ, measure_univ, Measure.pi_univ, Fin.prod_univ_one] using h.symm

lemma weight_total_of_probability {q : ℤ → ℝ} (hq : ∀ d, 0 ≤ q d)
    [IsProbabilityMeasure (P33.moveLaw q)] : HasSum q (1 / 2) := by
  letI := P33.fintypeSide
  have hmass := measure_univ (μ := P33.moveLaw q)
  unfold P33.moveLaw at hmass
  rw [Measure.sum_apply _ MeasurableSet.univ] at hmass
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at hmass
  rw [ENNReal.tsum_prod' (f := fun a : F14.Side × ℤ => ENNReal.ofReal (q a.2)),
    tsum_fintype, P33.sum_side] at hmass
  have ht : (∑' d : ℤ, ENNReal.ofReal (q d)) ≠ ⊤ := by
    intro h
    rw [h] at hmass
    simp at hmass
  have hs : Summable q := (ENNReal.summable_toReal ht).congr
    (fun d => ENNReal.toReal_ofReal (hq d))
  have hr := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_add ht ht, ENNReal.toReal_one,
    ← ENNReal.ofReal_tsum_of_nonneg hq hs, ENNReal.toReal_ofReal (tsum_nonneg hq)] at hr
  have he : ∑' d, q d = 1 / 2 := by linarith
  exact he ▸ hs.hasSum

lemma q_path_iid_law {q : ℤ → ℝ} {μ : Measure RawSequence}
    [IsProbabilityMeasure (P33.moveLaw q)]
    (hm : ∀ n, μ.map (fun w (i : Fin n) => w i) = Measure.pi (fun _ : Fin n => P33.moveLaw q))
    (P : ℝ) (z : ℝ × ℝ) :
    μ.map (rawSequencePath P z) =
      (Measure.infinitePi (fun _ : ℕ => qStepLaw q P)).map
        (sumPath (Real.toNNReal (1 / F05.peelingTime P)) z) := by
  rw [eq_infinitePi_of_prefix _ hm]
  have hs : Measurable (fun w : RawSequence => fun i => scaledMove P (w i)) :=
    measurable_pi_iff.mpr fun i => (measurable_scaledMove P).comp (measurable_pi_apply i)
  rw [show (fun _ : ℕ => qStepLaw q P) =
      (fun _ : ℕ => (P33.moveLaw q).map (scaledMove P)) from rfl,
    ← Measure.infinitePi_map_pi _ (fun _ => measurable_scaledMove P),
    Measure.map_map (measurable_sumPath _ z) hs]
  congr 1
  funext w
  exact reference_sumPath P z w

end CriticalFK.P162
