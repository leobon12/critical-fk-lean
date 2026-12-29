import CriticalFK.P32Germ
import MoT.Pf.S27_F3f
import CriticalFK.F04CauchySmallBall

/-! Immediate entrance into either half-line for the symmetric Cauchy process. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.LevyRegularity
open MoT.Lev MoT.Pf.S27_F3
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

lemma fallsSet_germ (hX : IsLevy X P) (hm : ∀ t, Measurable (X t)) (t : ℝ≥0) (ht : 0 < t) :
    MeasurableSet[augFilt X P t] {ω | path X ω ∈ fallsSet} := by
  obtain ⟨K, hK⟩ := ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (1 / 2 : ℝ≥0) < 1)).eventually_le_const ht).exists
  have hb : ∀ n : ℕ, (1 / 2 : ℝ≥0) ^ (n + K) ≤ (1 / 2) ^ K :=
    fun n => pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left K n)
  have he : {ω | path X ω ∈ fallsSet} =
      ⋂ n : ℕ, ⋃ q : ℚ≥0, ⋃ (_ : (q : ℝ≥0) ≤ (1 / 2) ^ (n + K)), {ω | X q ω < 0} := by
    ext ω
    simp only [fallsSet, mem_ofPred_eq, mem_iInter, mem_iUnion, path]
    refine ⟨fun h n => h (n + K), fun h n => ?_⟩
    obtain ⟨q, hq, hx⟩ := h n
    exact ⟨q, hq.trans (pow_le_pow_of_le_one (by positivity) (by norm_num)
      (Nat.le_add_right n K)), hx⟩
  rw [he]
  refine .iInter fun n => .iUnion fun q => .iUnion fun hq => ?_
  have hqt : (q : ℝ≥0) ≤ t := hq.trans ((hb n).trans hK)
  have hXq : Measurable[augFilt X P t] (X q) :=
    ((F04.Markov.natural_increment_filtration hX hm).adapted q).mono
      ((augFilt X P).mono hqt) le_rfl
  exact measurableSet_lt hXq measurable_const

lemma ae_falls_of_lower (hX : IsLevy X P) (hm : ∀ t, Measurable (X t))
    {c : ℝ≥0∞} (hc : 0 < c)
    (hprob : ∀ n : ℕ, c ≤ P {ω | X ((1 / 2) ^ n) ω < 0}) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ t ≤ ε, X t ω < 0 := by
  let E := {ω | path X ω ∈ fallsSet}
  have hEm : MeasurableSet E :=
    (Measurable.of_eval hm) measurableSet_fallsSet
  have hpos : 0 < P E := by
    have hle := le_measure_frequently
      (fun n => (measurableSet_lt (hm ((1 / 2) ^ n)) measurable_const).nullMeasurableSet) hprob
    refine hc.trans_le (hle.trans (measure_mono_ae ?_))
    filter_upwards [hX.cadlag] with ω hx hω
    apply mem_fallsSet hx
    intro ε hε
    have hl : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
      NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually_le_const hε)
    obtain ⟨n, hneg⟩ := mem_iUnion.1 (mem_iInter.1 hω N)
    obtain ⟨hn, hneg⟩ := mem_iUnion.1 hneg
    exact ⟨_, hN n hn, hneg⟩
  have hfull : P E = 1 := (germ_zero_one hX hm (fun t ht => fallsSet_germ hX hm t ht)).resolve_left
    (ne_of_gt hpos)
  have hae : ∀ᵐ ω ∂P, ω ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hfull
  filter_upwards [hae] with ω h ε hε
  exact exists_of_fallsSet h ε hε

end CriticalFK.P32.LevyRegularity
