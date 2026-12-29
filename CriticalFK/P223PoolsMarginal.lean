import CriticalFK.P223PoolsSupport
import CriticalFK.P223Product

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P223
open S11
variable {E : Type} [MeasurableSpace E]

def readSeed (p : (ℕ → E) × ℕ × E) : E :=
  match p.2.1 with | k + 1 => p.1 k | 0 => p.2.2

theorem measurable_readSeed : Measurable (@readSeed E) := by
  have h : Measurable fun p : ((ℕ → E) × E) × ℕ =>
      match p.2 with | k + 1 => p.1.1 k | 0 => p.1.2 := by
    refine measurable_from_prod_countable_left fun n => ?_
    cases n <;> fun_prop
  exact h.comp (show Measurable (fun p : (ℕ → E) × ℕ × E => ((p.1, p.2.2), p.2.1)) from by
    fun_prop)

theorem readSeed_map_dirac (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν] (n : ℕ) :
    (P.prod ((Measure.dirac n).prod ν)).map readSeed =
      match n with | k + 1 => P.map (fun a => a k) | 0 => ν := by
  rw [Measure.dirac_prod]
  have he := Measure.map_prod_map P ν measurable_id
    (show Measurable (Prod.mk n : E → ℕ × E) from measurable_prodMk_left)
  rw [Measure.map_id] at he
  rw [he, Measure.map_map measurable_readSeed (by fun_prop)]
  cases n with
  | zero => simpa [readSeed, Function.comp_def, Prod.map] using Measure.map_snd_prod P ν
  | succ k =>
    change (P.prod ν).map ((fun a : ℕ → E => a k) ∘ Prod.fst) = _
    rw [← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]

theorem readSeed_map_smul_dirac (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν] (w : ℝ≥0∞) (n : ℕ) :
    (P.prod ((w • Measure.dirac n).prod ν)).map readSeed =
      w • (match n with | k + 1 => P.map (fun a => a k) | 0 => ν) := by
  rw [Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_smul, readSeed_map_dirac]
  exact measurable_readSeed.aemeasurable

theorem readSeed_map_mixture (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (ν : Measure E) [IsProbabilityMeasure ν] (L : SourceLayout E) (s c : ℕ) :
    (P.prod ((categoryLaw L s c).prod ν)).map readSeed =
      (∑ k ∈ L.slots s c, (L.common k univ / L.boundary s c univ) •
        P.map (fun a => a k)) +
      (L.privateMeasure s c univ / L.boundary s c univ) • ν := by
  have hsum (F : Finset ℕ) :
      (P.prod ((∑ k ∈ F, (L.common k univ / L.boundary s c univ) •
        Measure.dirac (k + 1)).prod ν)).map readSeed =
      ∑ k ∈ F, (L.common k univ / L.boundary s c univ) • P.map (fun a => a k) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert k F hk ih =>
      rw [Finset.sum_insert hk, Measure.add_prod, Measure.prod_add,
        Measure.map_add _ _ measurable_readSeed, readSeed_map_smul_dirac,
        ih, Finset.sum_insert hk]
  rw [categoryLaw, Measure.add_prod, Measure.prod_add,
    Measure.map_add _ _ measurable_readSeed, hsum, readSeed_map_smul_dirac]

theorem mass_mul_seedLaw (e₀ : E) (ν : Measure E) (hfin : ν univ < ⊤) :
    ν univ • seedLaw e₀ ν = ν := by
  by_cases h0 : ν univ = 0
  · have : ν = 0 := Measure.measure_univ_eq_zero.1 h0
    simp [this]
  · simp [seedLaw, pos_iff_ne_zero.2 h0, hfin, lengthSampling, smul_smul,
      ENNReal.mul_inv_cancel h0 hfin.ne]

theorem readSeed_map_boundary (e₀ : E) (P : Measure (ℕ → E)) [IsProbabilityMeasure P]
    (L : SourceLayout E) (hL : L.Valid) (s c : ℕ)
    (hP : ∀ k ∈ L.slots s c, P.map (fun a => a k) = seedLaw e₀ (L.common k)) :
    (P.prod ((categoryLaw L s c).prod (seedLaw e₀ (L.privateMeasure s c)))).map readSeed =
      lengthSampling (L.boundary s c) := by
  rw [readSeed_map_mixture, ← mixtureLaw_eq L hL s c, mixtureLaw, smul_add, Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [hP k hk, div_eq_mul_inv, mul_comm, mul_smul, mass_mul_seedLaw]
    rw [hL.2.2.1 s c k hk, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt (hL.1 s c).2
  · rw [div_eq_mul_inv, mul_comm, mul_smul, mass_mul_seedLaw]
    rw [SourceLayout.privateMeasure, Measure.restrict_apply_univ]
    exact (measure_mono (subset_univ _)).trans_lt (hL.1 s c).2

end CriticalFK.P223
