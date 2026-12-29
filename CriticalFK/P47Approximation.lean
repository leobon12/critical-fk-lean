import CriticalFK.P47MassProperties
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

theorem fractional_markov {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ≥0∞} (hm : Measurable X)
    {s δ C : ℝ} (hs : 0 < s) (hδ : 0 < δ) (hC : 0 ≤ C)
    (H : Moment P s X ≤ ENNReal.ofReal C) :
    P.real {ω | δ ≤ (X ω).toReal} ≤ C / δ ^ s := by
  have hd : 0 < δ ^ s := Real.rpow_pos_of_pos hδ s
  have hb : P {ω | δ ≤ (X ω).toReal} ≤ ENNReal.ofReal C / ENNReal.ofReal (δ ^ s) := by
    calc _ ≤ P {ω | ENNReal.ofReal (δ ^ s) ≤ X ω ^ s} := measure_mono fun ω hω => by
          rw [← ENNReal.ofReal_rpow_of_pos hδ]
          exact ENNReal.rpow_le_rpow
            ((ENNReal.ofReal_le_ofReal hω).trans ENNReal.ofReal_toReal_le) hs.le
         _ ≤ _ := (meas_ge_le_lintegral_div (hm.pow_const s).aemeasurable
            (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top).trans
              (ENNReal.div_le_div_right H _)
  have hfin : ENNReal.ofReal C / ENNReal.ofReal (δ ^ s) ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.mpr hd).ne'
  have := ENNReal.toReal_mono hfin hb
  simpa only [measureReal_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hC,
    ENNReal.toReal_ofReal hd.le] using this

theorem continuous_cutoff (K : ℝ) : ∃ χ : C(ℂ, ℝ),
    EqOn χ 1 (centralSlab K) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ points deletedPlane ∧ ∀ z, χ z ∈ Icc (0 : ℝ) 1 :=
  exists_continuousMap_one_of_isCompact_subset_isOpen
    (centralSlab_compact K) deletedPlane.isOpen (centralSlab_subset K)

theorem cutoff_error {μ : Measure ℂ} (hμ : LocalMeasure deletedPlane μ)
    (hfin : μ univ < ⊤) {g : ℂ → ℝ} (hg : Continuous g)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ z, ‖g z‖ ≤ B)
    {K : ℝ} {χ : C(ℂ, ℝ)} (hχ : EqOn χ 1 (centralSlab K))
    (hχ01 : ∀ z, χ z ∈ Icc (0 : ℝ) 1) :
    |(∫ z, g z ∂μ) - ∫ z, g z * χ z ∂μ| ≤ B * (μ (cylinderTail K)).toReal := by
  haveI : IsFiniteMeasure μ := ⟨hfin⟩
  have hi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable B (ae_of_all _ hbound)
  have hic : Integrable (fun z => g z * χ z) μ :=
    Integrable.of_bound (hg.mul χ.continuous).aestronglyMeasurable B (ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_eq_abs (χ z), abs_of_nonneg (hχ01 z).1]
      exact (mul_le_mul_of_nonneg_left (hχ01 z).2 (norm_nonneg _)).trans (by simpa using hbound z))
  rw [← integral_sub hi hic, ← Real.norm_eq_abs]
  have hm := measurableSet_cylinderTail K
  have he : ∀ᵐ z ∂μ, ‖g z - g z * χ z‖ ≤ (cylinderTail K).indicator (fun _ => B) z := by
    have hmem : ∀ᵐ z ∂μ, z ∈ points deletedPlane := by rw [ae_iff]; exact hμ.1
    filter_upwards [hmem] with z hz
    by_cases ht : z ∈ cylinderTail K
    · rw [indicator_of_mem ht, ← mul_one_sub, norm_mul, Real.norm_eq_abs (1 - χ z),
        abs_of_nonneg (sub_nonneg.mpr (hχ01 z).2)]
      exact (mul_le_mul_of_nonneg_left (by linarith [(hχ01 z).1] : 1 - χ z ≤ 1)
        (norm_nonneg _)).trans (by simpa using hbound z)
    · have hcent := (punctured_cover K hz).resolve_right ht
      have hx : χ z = 1 := hχ hcent
      simp [hx, ht]
  have hh := norm_integral_le_of_norm_le ((integrable_const B).indicator hm) he
  refine hh.trans_eq ?_
  rw [integral_indicator hm, integral_const]
  simp only [smul_eq_mul, measureReal_def, Measure.restrict_apply_univ, mul_comm]

theorem inMeasure_of_approximations {Ω ι : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {l : Filter ι}
    {Z : ι → Ω → ℝ} {L : Ω → ℝ}
    {ZK : ℝ → ι → Ω → ℝ} {LK : ℝ → Ω → ℝ}
    (hlocal : ∀ K, 2 ≤ K → TendstoInMeasure P (ZK K) l (LK K))
    (happrox : ∀ ε > 0, ∃ b : ℝ → ℝ, Tendsto b atTop (𝓝 0) ∧
      ∀ K, 2 ≤ K → ∀ᶠ i in l,
        P.real {ω | ε ≤ ‖Z i ω - ZK K i ω‖} ≤ b K ∧
        P.real {ω | ε ≤ ‖LK K ω - L ω‖} ≤ b K) :
    TendstoInMeasure P Z l L := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨b, hb, herror⟩ := happrox (ε / 3) hε3
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨K, hK, hbK⟩ := ((eventually_ge_atTop (2 : ℝ)).and
    (hb.eventually_lt_const (show (0 : ℝ) < δ / 4 by positivity))).exists
  have ht := (tendstoInMeasure_iff_measureReal_norm.1 (hlocal K hK)) _ hε3
  filter_upwards [herror K hK, ht.eventually_lt_const (show (0 : ℝ) < δ / 4 by positivity)]
    with i hi hl
  have hsub : {ω | ε ≤ ‖Z i ω - L ω‖} ⊆
      ({ω | ε / 3 ≤ ‖Z i ω - ZK K i ω‖} ∪
        {ω | ε / 3 ≤ ‖ZK K i ω - LK K ω‖}) ∪
        {ω | ε / 3 ≤ ‖LK K ω - L ω‖} := by
    intro ω hω
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_le] at hn
    have he : Z i ω - L ω = (Z i ω - ZK K i ω) +
        (ZK K i ω - LK K ω) + (LK K ω - L ω) := by ring
    have hh := (norm_add_le (Z i ω - ZK K i ω + (ZK K i ω - LK K ω))
      (LK K ω - L ω)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← he] at hh
    change ε ≤ ‖Z i ω - L ω‖ at hω
    linarith [hn.1.1, hn.1.2, hn.2]
  have hh := (measureReal_mono (μ := P) hsub).trans ((measureReal_union_le (μ := P) _ _).trans
    (add_le_add (measureReal_union_le (μ := P) _ _) le_rfl))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  linarith [hi.1, hi.2]

end CriticalFK.P47
