import CriticalFK.S18StatementsUnits
import Mathlib.MeasureTheory.Measure.Continuity

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal
namespace CriticalFK.P666

/-- One exhaustion controls both extrema, independently of the shortcut label. -/
lemma common_cutoff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (lo hi : Ω → ℝ) (hl : Measurable lo) (hh : Measurable hi)
    (hpos : ∀ᵐ ω ∂μ, 0 < lo ω) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ μ {ω | ¬(a ≤ lo ω ∧ hi ω ≤ b)} < δ := by
  let A : ℕ → Set Ω := fun n => {ω | 0 < lo ω ∧ (lo ω)⁻¹ ≤ n ∧ hi ω ≤ n}
  have hm : ∀ n, MeasurableSet (A n) := fun n =>
    (measurableSet_lt measurable_const hl).inter
      ((measurableSet_le hl.inv measurable_const).inter
        (measurableSet_le hh measurable_const))
  have hmono : Monotone A := by
    intro n m hnm ω hω
    exact ⟨hω.1, hω.2.1.trans (by exact_mod_cast hnm),
      hω.2.2.trans (by exact_mod_cast hnm)⟩
  have hnull : μ (⋂ n, (A n)ᶜ) = 0 := by
    apply measure_mono_null (t := {ω | ¬ 0 < lo ω}) ?_ (ae_iff.1 hpos)
    intro ω hω hpositive
    obtain ⟨n, hn⟩ := exists_nat_ge (max (lo ω)⁻¹ (hi ω))
    exact (mem_iInter.1 hω n) ⟨hpositive, (le_max_left _ _).trans hn,
      (le_max_right _ _).trans hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (hm n).compl.nullMeasurableSet)
    (fun n m hnm => compl_subset_compl.mpr (hmono hnm))
    (show ∃ n, μ (A n)ᶜ ≠ ∞ from ⟨0, measure_ne_top _ _⟩)
  rw [hnull] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine ⟨1 / (n + 1), n + 2, by positivity, ?_, ?_⟩
  · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    nlinarith
  · apply lt_of_le_of_lt (measure_mono (t := (A n)ᶜ) ?_) hn
    intro ω hω hA
    apply hω
    constructor
    · have hinv : (lo ω)⁻¹ ≤ (n : ℝ) + 1 := by linarith [hA.2.1]
      rw [← one_div, div_le_iff₀ hA.1] at hinv
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      nlinarith
    · linarith [hA.2.2]

/-- E9.5, with no assumptions from the skeleton. -/
theorem E9_5_of : CriticalFK.S18.E9_5 := by
  intro Ω _ μ hμ lo hi S labels p hl hh hp hpos hS
  letI := hμ
  obtain ⟨a, b, ha, hab, hbad⟩ := common_cutoff μ lo hi hl hh
    (hpos.mono fun _ h => h.1) (δ := ENNReal.ofReal (p / 2)) (by positivity)
  refine ⟨a, b, ha, hab, fun i hi' => ?_⟩
  have hsplit := measure_le_inter_add_sdiff μ (S i) {ω | a ≤ lo ω ∧ hi ω ≤ b}
  have hdiff : μ (S i \ {ω | a ≤ lo ω ∧ hi ω ≤ b}) ≤ ENNReal.ofReal (p / 2) :=
    (measure_mono (fun _ h => h.2)).trans hbad.le
  have hsum : ENNReal.ofReal (p / 2) + ENNReal.ofReal (p / 2) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  apply (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
  rw [hsum]
  exact (hS i hi').2.trans (hsplit.trans (add_le_add le_rfl hdiff))

#print axioms E9_5_of
end CriticalFK.P666
