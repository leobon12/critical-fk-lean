import Mathlib.Probability.Kernel.Representation
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.ProductMeasure

/-! Couplings which are good up to probability `ε`, one for each index, give one coupling of a whole
subsequence which is good almost surely (noise for the conditional laws, and Borel–Cantelli). -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P191

variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F]

/-- `μ` and `ν` have a coupling which violates `p` with probability at most `ε`. -/
def CoupledUpTo (ε : ℝ) (μ : Measure E) (ν : Measure F) (p : E → F → Prop) : Prop :=
  ∃ Q : Measure (E × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
    Q {z | ¬ p z.1 z.2} ≤ ENNReal.ofReal ε

/-- A coupling is a measurable function of its second coordinate and an independent uniform. -/
theorem noise {Q : Measure (E × F)} [IsProbabilityMeasure Q] : ∃ f : F → I → E,
    Measurable (Function.uncurry f) ∧
      ((Q.map Prod.snd).prod (volume : Measure I)).map (fun z => (f z.1 z.2, z.1)) = Q := by
  have : Nonempty E := (nonempty_of_isProbabilityMeasure Q).map Prod.fst
  obtain ⟨f, hf, h⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib Prod.fst Prod.snd Q)
  refine ⟨f, hf, ?_⟩
  have h1 := compProd_map_condDistrib (μ := Q) (X := Prod.snd) (Y := Prod.fst)
    measurable_snd.aemeasurable measurable_fst.aemeasurable
  have hg : Measurable (fun z : F × I => (z.1, f z.1 z.2)) := measurable_fst.prodMk hf
  have : IsProbabilityMeasure (Q.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  have h2 : ((Q.map Prod.snd).prod (volume : Measure I)).map (fun z => (z.1, f z.1 z.2)) =
      Q.map (fun z => (z.2, z.1)) := by
    refine Eq.trans ?_ h1
    ext s hs
    rw [Measure.map_apply hg hs, Measure.prod_apply (hg hs), Measure.compProd_apply hs]
    refine lintegral_congr fun y => ?_
    have hy : Measurable (f y) := hf.comp measurable_prodMk_left
    rw [← h y, Measure.map_apply hy (measurable_prodMk_left hs)]
    rfl
  have h3 := congrArg (Measure.map Prod.swap) h2
  rw [Measure.map_map measurable_swap hg, Measure.map_map measurable_swap (by fun_prop)] at h3
  exact h3.trans Measure.map_id

theorem couple_sequence {μ : ℕ → Measure E} {ν : Measure F} {p : ℝ → E → F → Prop}
    (hm : ∀ ε δ x y, ε ≤ δ → p ε x y → p δ x y)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, CoupledUpTo ε (μ n) ν (p ε)) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ Q : Measure ((ℕ → E) × F), IsProbabilityMeasure Q ∧
      (∀ j, Q.map (fun x => x.1 j) = μ (r (s j))) ∧ Q.map Prod.snd = ν ∧
      ∃ N : Set ((ℕ → E) × F), MeasurableSet N ∧ Q N = 0 ∧
        ∀ x ∉ N, ∀ ε > 0, ∀ᶠ j in atTop, p ε (x.1 j) x.2 := by
  obtain ⟨s, hs, hQ⟩ := extraction_forall_of_eventually fun j : ℕ =>
    hr.tendsto_atTop.eventually (h ((1 / 2 : ℝ) ^ j) (by positivity))
  choose Q hQ1 hQ2 hQ3 hQ4 using hQ
  have hν : IsProbabilityMeasure ν := by
    rw [← hQ3 0]
    exact (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  choose f hf hfQ using fun j => noise (Q := Q j)
  let R : Measure (F × (ℕ → I)) := ν.prod (Measure.infinitePi fun _ => volume)
  let Φ : F × (ℕ → I) → (ℕ → E) × F := fun z => (fun j => f j z.1 (z.2 j), z.1)
  have hΦ : Measurable Φ := by
    refine (Measurable.of_eval fun j => ?_).prodMk measurable_fst
    exact (hf j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have law (j : ℕ) : (R.map Φ).map (fun x => (x.1 j, x.2)) = Q j := by
    have hj : Measurable (fun x : (ℕ → E) × F => (x.1 j, x.2)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
    have hg : Measurable (fun z : F × I => (f j z.1 z.2, z.1)) := (hf j).prodMk measurable_fst
    have he : Measurable (Prod.map id (fun u : ℕ → I => u j) : F × (ℕ → I) → F × I) :=
      measurable_id.prodMap (measurable_pi_apply j)
    have e : R.map (Prod.map id fun u : ℕ → I => u j) = ν.prod volume := by
      rw [← Measure.map_prod_map ν _ measurable_id (measurable_pi_apply j), Measure.map_id,
        Measure.infinitePi_map_eval]
    rw [Measure.map_map hj hΦ, ← hfQ j, hQ3 j, ← e, Measure.map_map hg he]
    rfl
  have hj (j : ℕ) : Measurable (fun x : (ℕ → E) × F => (x.1 j, x.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  let B : ℕ → Set ((ℕ → E) × F) := fun j => (fun x => (x.1 j, x.2)) ⁻¹'
    toMeasurable (Q j) {z | ¬ p ((1 / 2 : ℝ) ^ j) z.1 z.2}
  have hB (j) : MeasurableSet (B j) := hj j (measurableSet_toMeasurable _ _)
  have hB0 (j) : (R.map Φ) (B j) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
    rw [← Measure.map_apply (hj j) (measurableSet_toMeasurable _ _), law, measure_toMeasurable]
    exact hQ4 j
  refine ⟨s, hs, R.map Φ, (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance, fun j => ?_, ?_,
    limsup B atTop, MeasurableSet.measurableSet_limsup hB, measure_limsup_atTop_eq_zero ?_, ?_⟩
  · rw [← hQ2 j, ← law j, Measure.map_map measurable_fst (hj j)]; rfl
  · rw [← hQ3 0, ← law 0, Measure.map_map measurable_snd (hj 0)]; rfl
  · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hB0)
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_ofReal_ne_top
  · intro x hx ε hε
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hx
    have h2 : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) ^ j < ε :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hε
    filter_upwards [hx, h2] with j h3 h4
    by_contra hc
    refine h3 (subset_toMeasurable _ _ ?_)
    exact fun h5 => hc (hm _ _ _ _ h4.le h5)

#print axioms couple_sequence
end CriticalFK.P191
