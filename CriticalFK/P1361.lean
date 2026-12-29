import CriticalFK.P1361Tight
import CriticalFK.P1361Scale

/-! P1361: area and perimeter localization under the mixed Palm law. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1361

theorem mixed_apply (P : ℝ) (S : Set P191.CutCode) :
    S48.mixedCode P S = ∫⁻ p : ℕ × ℕ,
      S03.ringFillings p.1 p.2 ((fun q => (⟨p, q⟩ : P191.CutCode)) ⁻¹' S)
      ∂S09.normalizedFinite (P660.indexLaw P) := by
  have h := congrArg (fun μ : Measure (P191.CutCode × (Bool → I01.Seeds)) =>
    μ (S ×ˢ univ)) (P660.mixed_eq P)
  rw [Measure.prod_prod, measure_univ, mul_one,
    Measure.bind_apply (MeasurableSet.prod .of_discrete .univ) Measurable.of_discrete.aemeasurable] at h
  simp only [P660.cellLaw, Measure.prod_prod, measure_univ, mul_one,
    Measure.map_apply (P660.measurable_cellMk _) MeasurableSet.of_discrete] at h
  exact h

theorem cell_tail {A B P δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hP : 1 < P) (hlog : (Real.log P) ^ 2 ≤ P) (hδ : 0 ≤ δ)
    (ht : ∀ k : ℕ, S03.criticalDisk k {D | A < S03.v k * S03.diskVolume D} ≤
      ENNReal.ofReal δ) (p : ℕ × ℕ)
    (hp : IndexWindow B ⌈Real.exp 1⌉₊ P p) :
    S03.ringFillings p.1 p.2
      ((fun q => (⟨p, q⟩ : P191.CutCode)) ⁻¹' {c | ¬ CodeLocalized (A * B ^ 2 + B) P c}) ≤
        ENNReal.ofReal (2 * δ) := by
  let D : Set (S03.Disk p.1) := {d | A < S03.v p.1 * S03.diskVolume d}
  let E : Set (S03.Disk p.2) := {d | A < S03.v p.2 * S03.diskVolume d}
  have hk : Real.exp 1 ≤ (p.1 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp.1)
  have hl : Real.exp 1 ≤ (p.2 : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hp.2.1)
  have hs : (fun q => (⟨p, q⟩ : P191.CutCode)) ⁻¹' {c | ¬ CodeLocalized (A * B ^ 2 + B) P c} ⊆
      (univ ×ˢ (D ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ E)) := by
    intro q hq
    by_cases hD : q.2.1 ∈ D
    · exact Or.inl ⟨trivial, hD, trivial⟩
    by_cases hE : q.2.2 ∈ E
    · exact Or.inr ⟨trivial, trivial, hE⟩
    exact (hq (code_localized hA hB hP hlog ⟨p, q⟩ hk hl hp.2.2.1 hp.2.2.2
      (le_of_not_gt hD) (le_of_not_gt hE))).elim
  have hb : S03.ringFillings p.1 p.2 (univ ×ˢ (D ×ˢ univ)) ≤ ENNReal.ofReal δ := by
    simpa only [S03.ringFillings, S03.independentDisks, Measure.prod_prod,
      measure_univ, one_mul, mul_one] using ht p.1
  have hr : S03.ringFillings p.1 p.2 (univ ×ˢ (univ ×ˢ E)) ≤ ENNReal.ofReal δ := by
    simpa only [S03.ringFillings, S03.independentDisks, Measure.prod_prod,
      measure_univ, one_mul, mul_one] using ht p.2
  calc
    _ ≤ S03.ringFillings p.1 p.2
      ((univ ×ˢ (D ×ˢ univ)) ∪ (univ ×ˢ (univ ×ˢ E))) := measure_mono hs
    _ ≤ S03.ringFillings p.1 p.2 (univ ×ˢ (D ×ˢ univ)) +
      S03.ringFillings p.1 p.2 (univ ×ˢ (univ ×ˢ E)) := measure_union_le _ _
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := add_le_add hb hr
    _ = ENNReal.ofReal (2 * δ) := by rw [← ENNReal.ofReal_add hδ hδ]; congr 1; ring

theorem mixed_tail {A B P δ : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hP : 1 < P) (hlog : (Real.log P) ^ 2 ≤ P) (hδ : 0 ≤ δ)
    (ht : ∀ k : ℕ, S03.criticalDisk k {D | A < S03.v k * S03.diskVolume D} ≤
      ENNReal.ofReal δ) :
    S48.mixedCode P {c | ¬ CodeLocalized (A * B ^ 2 + B) P c} ≤
      S09.normalizedFinite (P660.indexLaw P) {p | ¬ IndexWindow B ⌈Real.exp 1⌉₊ P p} +
        ENNReal.ofReal (2 * δ) := by
  let μ := S09.normalizedFinite (P660.indexLaw P)
  have : IsProbabilityMeasure μ := P660.index_prob (zero_lt_one.trans hP)
  let bad : Set (ℕ × ℕ) := {p | ¬ IndexWindow B ⌈Real.exp 1⌉₊ P p}
  rw [mixed_apply]
  calc
    _ ≤ (∫⁻ p, bad.indicator (fun _ => (1 : ℝ≥0∞)) p + ENNReal.ofReal (2 * δ) ∂μ) := by
      apply lintegral_mono
      intro p
      dsimp only
      by_cases hp : p ∈ bad
      · rw [indicator_of_mem hp]
        exact prob_le_one.trans le_self_add
      · rw [indicator_of_notMem hp, zero_add]
        exact cell_tail hA hB hP hlog hδ ht p (not_not.mp hp)
    _ = μ bad + ENNReal.ofReal (2 * δ) := by
      rw [lintegral_add_left Measurable.of_discrete,
        lintegral_indicator_const MeasurableSet.of_discrete, lintegral_const,
        measure_univ, mul_one, one_mul]

theorem code_tight : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ P : ℝ in atTop, S48.mixedCode P {c | ¬ CodeLocalized R P c} ≤ η := by
  intro η hη
  obtain ⟨e, he0, heη⟩ := exists_between hη
  have het : e ≠ ⊤ := ne_top_of_lt heη
  have hepos : 0 < e.toReal := ENNReal.toReal_pos he0.ne' het
  let δ : ℝ := e.toReal / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨A, hA, htail⟩ := disk_tail (ENNReal.ofReal_pos.mpr hδ)
  obtain ⟨B, hB, hindex⟩ := index_tight hδ
  refine ⟨A * B ^ 2 + B, by positivity, ?_⟩
  filter_upwards [hindex ⌈Real.exp 1⌉₊, log_sq_le, eventually_gt_atTop (1 : ℝ)] with P hp hl hP
  calc _ ≤ S09.normalizedFinite (P660.indexLaw P) {p | ¬ IndexWindow B ⌈Real.exp 1⌉₊ P p} +
        ENNReal.ofReal (2 * δ) := mixed_tail hA hB hP hl hδ.le htail
    _ ≤ ENNReal.ofReal (2 * δ) + ENNReal.ofReal (2 * δ) := add_le_add hp le_rfl
    _ = e := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      have he : 2 * δ + 2 * δ = e.toReal := by dsimp [δ]; ring
      rw [he, ENNReal.ofReal_toReal het]
    _ ≤ η := heη.le

/-- The total area and both marked perimeters are tight in the requested units. -/
theorem Gap1_of : CriticalFK.P1177.Gap1 := Gap1_of_code code_tight

end CriticalFK.P1361

#print axioms CriticalFK.P1361.Gap1_of
