import CriticalFK.P369Budgets

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

lemma cancel_scale_le {a b d : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞) :
    a * b ≤ a * d ↔ b ≤ d := by
  constructor
  · intro h
    have hh := mul_le_mul_right h a⁻¹
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul] using hh
  · exact fun h => mul_le_mul_right h a

lemma curveLength_scale {O : Window} {d e : P02.Distance O} {a : ℝ≥0∞}
    (hat : a ≠ ∞) (h : ∀ x y, d (x, y) = a * e (x, y))
    (γ : C(unitInterval, O)) : P02.curveLength d γ = a * P02.curveLength e γ := by
  have hd : d = P02.mulDistance a hat e := by ext p; exact h p.1 p.2
  rw [hd, P02.curveLength_mulDistance]

lemma upperAt_scale_iff {Ω O W} {E F : PassageData Ω O W} {ω η : Ω}
    {d e : P02.Distance O} {a : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞)
    (hd : ∀ x y, d (x, y) = a * e (x, y))
    (hb : ∀ p : PortInstruction O, p.IsOpen →
      upperPortBudget E ω p = a * upperPortBudget F η p) (C : ℝ≥0) :
    UpperAt E d C ω ↔ UpperAt F e C η := by
  rw [upperAt_iff_budget, upperAt_iff_budget]
  have hfin : ∀ γ, P02.curveLength d γ < ∞ ↔ P02.curveLength e γ < ∞ := by
    intro γ
    rw [curveLength_scale hat hd]
    constructor
    · intro h
      rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
      · exact h.2
      · exact (ha h).elim
      · simp [h]
    · exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hat)
  constructor
  · intro h γ hn hf p hp
    have hh := h γ hn ((hfin γ).mpr hf) p hp
    rw [hb p hp.1, curveLength_scale hat hd, mul_left_comm] at hh
    exact (cancel_scale_le ha hat).mp hh
  · intro h γ hn hf p hp
    rw [hb p hp.1, curveLength_scale hat hd, mul_left_comm]
    exact (cancel_scale_le ha hat).mpr (h γ hn ((hfin γ).mp hf) p hp)

lemma lowerAt_scale_iff {Ω O W} {E F : PassageData Ω O W} {ω η : Ω}
    {d e : P02.Distance O} {a : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞)
    (hd : ∀ x y, d (x, y) = a * e (x, y))
    (hb : ∀ K x y, IsCompact K →
      lowerProtectedBudget E ω K x y = a * lowerProtectedBudget F η K x y)
    (c : ℝ≥0) : LowerAt E d c ω ↔ LowerAt F e c η := by
  simp only [lowerAt_iff_budget, hd, mul_left_comm (c : ℝ≥0∞) a]
  constructor <;> intro h K hK x y
  · exact (cancel_scale_le ha hat).mp (by simpa only [hb K x y hK] using h K hK x y)
  · rw [hb K x y hK]
    exact (cancel_scale_le ha hat).mpr (h K hK x y)

lemma ae_transport_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (τ : Ω ≃ᵐ Ω) (hτ : μ.map τ ≪ μ ∧ μ ≪ μ.map τ) (p : Ω → Prop) :
    (∀ᵐ ω ∂μ, p (τ ω)) ↔ ∀ᵐ ω ∂μ, p ω := by
  rw [← τ.measurableEmbedding.ae_map_iff]
  exact ⟨fun h => hτ.2.ae_le h, fun h => hτ.1.ae_le h⟩

/-- Joint transport preserves comparisons and hence both extended optimal factors. -/
theorem U9_offset_of : S17.U9_offset := by
  intro Ω _ O W μ E D ξ hξ hpos htrans i
  obtain ⟨τ, hτ, hunits, hdata⟩ := htrans
  have ha : ENNReal.ofReal ((S18.weight ξ i)⁻¹) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _))).ne'
  have hU : ∀ C, Upper μ (E i) D C ↔ Upper μ (E 0) D C := by
    intro C
    change (∀ᵐ ω ∂μ, UpperAt (E i) (D ω) C ω) ↔ _
    have he : (∀ᵐ ω ∂μ, UpperAt (E i) (D ω) C ω) ↔
        ∀ᵐ ω ∂μ, UpperAt (E 0) (D (τ i ω)) C (τ i ω) := by
      apply Filter.eventually_congr
      filter_upwards [hdata] with ω hω
      exact upperAt_scale_iff ha ENNReal.ofReal_ne_top (hω i).1 (hω i).2.1 C
    exact he.trans (ae_transport_iff (τ i) (hτ i) (fun ω => UpperAt (E 0) (D ω) C ω))
  have hL : ∀ c, Lower μ (E i) D c ↔ Lower μ (E 0) D c := by
    intro c
    change (∀ᵐ ω ∂μ, LowerAt (E i) (D ω) c ω) ↔ _
    have he : (∀ᵐ ω ∂μ, LowerAt (E i) (D ω) c ω) ↔
        ∀ᵐ ω ∂μ, LowerAt (E 0) (D (τ i ω)) c (τ i ω) := by
      apply Filter.eventually_congr
      filter_upwards [hdata] with ω hω
      exact lowerAt_scale_iff ha ENNReal.ofReal_ne_top (hω i).1 (hω i).2.2 c
    exact he.trans (ae_transport_iff (τ i) (hτ i) (fun ω => LowerAt (E 0) (D ω) c ω))
  refine ⟨hU, hL, ?_, ?_⟩
  · congr 1
    funext a
    exact propext (by simp only [finiteUpper, hU])
  · congr 1
    funext a
    exact propext (by simp only [finiteLower, hL])

#print axioms U9_offset_of
end CriticalFK.P369
