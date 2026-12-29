import MoT.S24BRBD

/-! P433, part H: a property of almost every bead, stable under dilations and constants, holds for almost every tagged field
(as `S24BRB.ae_ok`, for any property); in particular the good events for length and area. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical
namespace CriticalFK.P433
open MoT MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t MoT.S24N9A MoT.S24BRB

theorem ae_tag {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) (v : ℝ) {p : HField → Prop}
    (h1 : ∀ᵐ h ∂beadMeasure γ a, ∀ s : ℝ, 0 < s → p (dl γ s h)) (hs : ∀ k u, p k → p (shift k u)) : ∀ᵐ G ∂freeH, p (tagFld γ a v G 0) := by
  have hd := S24N12.measurable_dilTag γ v
  obtain ⟨κ, hκ1, hκ2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) S24N12.measurable_ringNo
  have hκ2 : ∀ k, κ k = qLen γ k := fun k => hκ2 k (S24N12.ring_fin γ k)
  set M : Measure (HField × ℝ) := ((beadMeasure γ a) ⊗ₘ κ).restrict {q | 0 < q.2} with hM
  have mpos : MeasurableSet {q : HField × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have h2 : ∀ᵐ q ∂M, p (S24N12.dilTag γ v q) := by
    refine ae_restrict_of_ae ?_
    have h3 : ∀ᵐ q ∂(beadMeasure γ a) ⊗ₘ κ, ∀ s : ℝ, 0 < s → p (dl γ s q.1) := by
      obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
      refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun q hq => hN hq) ?_
      rw [Measure.compProd_apply (measurable_fst hNm)]
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with h hh
      rw [show Prod.mk h ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℝ) by ext x; simp [hh], measure_empty]
    exact h3.mono fun q hq => hq _ (Real.exp_pos _)
  have h5 : ∀ᵐ k ∂M.map (S24N12.dilTag γ v), p k := by
    rcases eq_or_ne M 0 with h0 | h0
    · rw [h0, Measure.map_zero]; exact ae_zero.symm ▸ Filter.eventually_bot
    have : NeZero M := ⟨h0⟩
    have e1 : ∀ᵐ q ∂M.toFinite, p (S24N12.dilTag γ v q) := by rw [ae_toFinite]; exact h2
    have e2 := S03F2.ae_law hd e1
    exact ((absolutelyContinuous_toFinite M).map hd).ae_le e2
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h5)
  have mI : Measurable (N.indicator (1 : HField → ℝ≥0∞)) := measurable_one.indicator hNm
  have h6 : lhs γ a v (N.indicator 1) = 0 := by
    have h7 : lhs γ a v (N.indicator 1) = ∫⁻ q, N.indicator 1 (S24N12.dilTag γ v q) ∂M := by
      have m5 : Measurable ({q : HField × ℝ | 0 < q.2}.indicator fun q => N.indicator (1 : HField → ℝ≥0∞) (S24N12.dilTag γ v q)) :=
        Measurable.indicator (mI.comp hd) mpos
      rw [hM, ← lintegral_indicator mpos, Measure.lintegral_compProd m5]
      refine lintegral_congr fun h => ?_
      rw [hκ2, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      by_cases ht : 0 < t
      · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), indicator_of_mem (show (h, t) ∈ {q : HField × ℝ | 0 < q.2} from ht)]
        exact congrArg _ (S24N12.dilTag_eq v h ht).symm
      · rw [indicator_of_notMem (show t ∉ Ioi 0 from ht), indicator_of_notMem (show (h, t) ∉ {q : HField × ℝ | 0 < q.2} from ht)]
    rw [h7, ← lintegral_map mI hd, lintegral_indicator_one hNm, hN0]
  obtain ⟨C, c0, -, hC⟩ := formula hγ ha
  rw [hC v _ mI, mul_eq_zero, mul_eq_zero] at h6
  have h8 : rhs γ a v (N.indicator 1) = 0 := by
    rcases h6 with (h6 | h6) | h6
    · exact absurd h6 c0.ne'
    · exact absurd h6 (by simpa using Real.exp_pos _)
    · exact h6
  have mt := S24N12.measurable_tagFld γ a v
  have m2 : Measurable fun q : ℝ × HField => N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v q.2 q.1) := mI.comp (mt.comp measurable_swap)
  have m1 : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u)) * ∫⁻ G, N.indicator 1 (tagFld γ a v G u) ∂freeH :=
    (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp ((γ / 2 - a) * u))).mul m2.lintegral_prod_right'
  have h9 := (lintegral_eq_zero_iff m1).1 h8
  obtain ⟨u, hu⟩ := h9.exists
  have hu : ∫⁻ G, N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v G u) ∂freeH = 0 := by
    rcases mul_eq_zero.1 hu with h | h
    · exact absurd h (by simpa using Real.exp_pos _)
    · exact h
  filter_upwards [(lintegral_eq_zero_iff (m2.comp measurable_prodMk_left)).1 hu] with G hG
  have hG' : tagFld γ a v G u ∉ N := fun h => by
    have : N.indicator (1 : HField → ℝ≥0∞) (tagFld γ a v G u) = 0 := hG
    rw [indicator_of_mem h] at this
    exact one_ne_zero this
  have hO : p (tagFld γ a v G u) := by by_contra h; exact hG' (hN h)
  have := hs _ (-u) hO
  rwa [tag_shift, add_neg_cancel] at this

theorem edge_good_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {k : HField} (H : Sk03.EdgeGood γ {0}ᶜ k) (u : ℝ) : Sk03.EdgeGood γ {0}ᶜ (shift k u) :=
  (Sk03.A2d_of hγ S03A6B.flat0 H (u := fun _ => u) continuousOn_const).1

theorem area_good_shift {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {k : HField} (H : Sk03.AreaGood γ k) (u : ℝ) : Sk03.AreaGood γ (shift k u) :=
  (S03A2M.area_add hγ H (u := fun _ => u) continuousOn_const).1

/-- The tagged field: good events, finite positive lengths and area. -/
theorem ae_tag_good {γ a : ℝ} (hγ : γ ∈ Ioo 0 2) (ha : 0 < a) : ∀ᵐ G ∂freeH,
    Sk03.EdgeGood γ {0}ᶜ (tagFld γ a 1 G 0) ∧ Sk03.AreaGood γ (tagFld γ a 1 G 0) ∧ Ok γ (tagFld γ a 1 G 0) := by
  have hf := (S03S2.fields hγ).2.2.2.2.2.2.1 a ha
  have h1 : ∀ᵐ h ∂beadMeasure γ a, ∀ s : ℝ, 0 < s → Sk03.EdgeGood γ {0}ᶜ (dl γ s h) ∧ Sk03.AreaGood γ (dl γ s h) := by
    filter_upwards [S08L.good_edge hγ S05M4.flat0 hf.2, S08L.good_area hγ hf.1] with h b2 b3 s hs
    exact ⟨(S03A4.edge_chart hγ S05M4.flat0 b2 (S05M4.chart_half hs)).2.2.1, (S03A4.area_chart hγ b3 (conf_mul_half hs)).1⟩
  filter_upwards [ae_tag hγ ha 1 (p := fun k => Sk03.EdgeGood γ {0}ᶜ k ∧ Sk03.AreaGood γ k) h1 fun k u h => ⟨edge_good_shift hγ h.1 u, area_good_shift hγ h.2 u⟩, ae_ok hγ ha 1] with G h2 h3
  exact ⟨h2.1, h2.2, h3⟩

end CriticalFK.P433
