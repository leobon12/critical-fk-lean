import CriticalFK.P283Sample
import CriticalFK.P433Rad

/-! P433, part B: small moments of the total length and of the total area of the bead shapes, uniform near 2, for all drifts in `[0,1]`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For
open CriticalFK.P283 (hl st leM arM)
open scoped ENNReal NNReal
namespace CriticalFK.P433

theorem rpow_small {x : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) : x ^ p ≤ 1 + x ^ q := by
  rcases le_total x 1 with h1 | h1
  · exact (ENNReal.rpow_le_one h1 hp).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le h1 h).trans le_add_self

theorem mom_small {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) :
    ∫⁻ ω, X ω ^ p ∂P ≤ 1 + ∫⁻ ω, X ω ^ q ∂P := by
  refine (lintegral_mono fun ω => rpow_small hp h).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const]; simp

/-- The bound for the units. -/
theorem scale_bd : ∃ B g : ℝ, g ∈ Ico (1 : ℝ) 2 ∧ ∀ η ∈ Ioo g 2, S04.boundaryScale η ≤ B := by
  have h2 := P283.scale_within.eventually_lt_const (lt_add_one (S04.boundaryScale 2))
  obtain ⟨g, hg, h3⟩ := (mem_nhdsLE_iff_exists_Ioc_subset' (show (1 : ℝ) < 2 by norm_num)).1 h2
  exact ⟨_, max g 1, ⟨le_max_right _ _, max_lt hg (by norm_num)⟩, fun η h => (h3 ⟨(le_max_left _ _).trans_lt h.1, h.2.le⟩).le⟩

theorem ar_hl {c η : ℝ} {ω : S04.StripNoise} (h : chg η quantumStrip Complex.exp (hl c η ω) = st c ω) : ar η (hl c η ω) univ = arM η c ω univ := by
  rw [ar, Measure.map_apply Complex.continuous_exp.measurable MeasurableSet.univ, h]; rfl

/-- **Moments of the beads.** -/
theorem bead_mom : ∃ (q g : ℝ) (C : ℝ≥0∞), 0 < q ∧ q ≤ 1 / 8 ∧ g ∈ Ico (1 : ℝ) 2 ∧ C < ⊤ ∧ ∀ η ∈ Ioo g 2, ∀ c ∈ Icc (0 : ℝ) 1, ∀ p ∈ Ioc 0 q,
    ∫⁻ ω, ln η (hl c η ω) univ ^ p ∂S04.stripNoiseLaw ≤ C ∧ ∫⁻ ω, ar η (hl c η ω) univ ^ p ∂S04.stripNoiseLaw ≤ C := by
  obtain ⟨B, g, hg, hB⟩ := scale_bd
  obtain ⟨q, g₁, hq, hg₁, ⟨CA, hCA, a1⟩, -⟩ := P283.ar_moments P97.U4_2_whitney_of 1
  obtain ⟨g₂, hg₂, ⟨CB, hCB, b1⟩, -⟩ := P283.pack P149.local_chaos 1
  have hP : IsProbabilityMeasure S04.stripNoiseLaw := by unfold S04.stripNoiseLaw; infer_instance
  have hBt : ENNReal.ofReal B ^ (3 / 4 : ℝ) * CB < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hCB
  refine ⟨min q (1 / 8), max g (max g₁ g₂), 1 + (CA + ENNReal.ofReal B ^ (3 / 4 : ℝ) * CB), lt_min hq (by norm_num), min_le_right _ _,
    ⟨hg.1.trans (le_max_left _ _), max_lt hg.2 (max_lt hg₁.2 hg₂.2)⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.2 ⟨hCA, hBt⟩⟩, fun η hη c hc p hp => ⟨?_, ?_⟩⟩
  · have hη' : η ∈ Ioc g₂ 2 := ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2.le⟩
    have h34 : (0 : ℝ) ≤ 3 / 4 := by norm_num
    have e1 : ∀ ω, ln η (hl c η ω) univ ^ (3 / 4 : ℝ) ≤ ENNReal.ofReal B ^ (3 / 4 : ℝ) * leM η c ω univ ^ (3 / 4 : ℝ) := fun ω => by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ h34]
      refine ENNReal.rpow_le_rpow ?_ h34
      show ENNReal.ofReal (S04.boundaryScale η) * leM η c ω univ ≤ _
      gcongr
      exact hB η ⟨(le_max_left _ _).trans_lt hη.1, hη.2⟩
    have e2 : ∫⁻ ω, ln η (hl c η ω) univ ^ (3 / 4 : ℝ) ∂S04.stripNoiseLaw ≤ ENNReal.ofReal B ^ (3 / 4 : ℝ) * CB := by
      refine (lintegral_mono e1).trans ?_
      rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg h34 ENNReal.ofReal_ne_top).ne]
      exact mul_le_mul' le_rfl (b1 η hη' c hc)
    exact (mom_small hp.1.le (hp.2.trans ((min_le_right _ _).trans (show (1 / 8 : ℝ) ≤ 3 / 4 by norm_num)))).trans
      (add_le_add le_rfl (le_add_left e2))
  · refine (mom_small hp.1.le (hp.2.trans (min_le_left _ _))).trans (add_le_add le_rfl (le_add_right ?_))
    refine (le_of_eq (lintegral_congr_ae ?_)).trans (a1 η ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt hη.1, hη.2⟩ c hc)
    filter_upwards [P283.hl_chart] with ω h
    simp only [ar_hl (h c η)]

end CriticalFK.P433
