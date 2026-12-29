import CriticalFK.P753Path
import CriticalFK.P753Mix

/-! Cadlag regularity and polarity of the critical cut for every split and every mixture of splits. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P753
open S05 S44 P471

theorem fixed_good (hend : CompletedEndpoint) (htail : CornerTailControl) (hcrit : CritMap_exists)
    (hreadout : S44.CriticalReadout_measurable) (htransport : Q13_transport) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), GoodPath (pathOf (labelSample c u w)) := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hvlim : Tendsto v atTop (𝓝 u) := hv'.2.2.2.2
  have hz0 : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hz : ∀ n, (s * v n, s * (1 - v n)) ∈ F04.positiveQuadrant :=
    fun n => ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
  have hq : ∀ n, 0 < s * (v n - u) := fun n => mul_pos hs (sub_pos.2 (hgood n).1)
  -- the law of the nearby paths
  have hm : ∀ n, AEMeasurable (fun w => pathOf (labelSample c (v n) w)) ((K 2 s).prod (levelLaw c)) :=
    fun n => fixed_readout_measurable hreadout htransport hs (hvs n) c
  have hlaw : ∀ n, ((K 2 s).prod (levelLaw c)).map (fun w => pathOf (labelSample c (v n) w)) =
      S07.cornerLaw (s * v n, s * (1 - v n)) := by
    intro n
    have hr := (hreadout _ (hz n)).2.1.comp_aemeasurable (hreadout _ (hz n)).1
    rw [← fixed_sample_map htransport hs (hvs n) c] at hr
    rw [← (hgood n).2.1, ← fixed_sample_map htransport hs (hvs n) c]
    exact (AEMeasurable.map_map_of_aemeasurable hr
      (measurable_labelSample htransport c (v n)).aemeasurable).symm
  have hreg : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw c),
      S07.CornerRegular (pathOf (labelSample c (v n) w)) := fun n =>
    fixed_sample_ae htransport hs (hvs n) c ((hgood n).2.2.mono fun _ h => h.1)
  have hpair : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw c), ∀ r t : ℝ≥0,
      (t : ℝ≥0∞) < (pathOf (labelSample c (v n) w)).1 →
      ¬ P143.PairBad (F04.Jumps.leftPath (pathOf (labelSample c (v n) w)).2).val
        (F04.Jumps.rightPath (pathOf (labelSample c (v n) w)).2).val r t := by
    intro n
    have h := P143.corner_good P149.L5_1_of.1 (P149.L5_1_of.2 _ (hz n)).1
    rw [← hlaw n] at h
    exact ae_of_ae_map (hm n) h
  have hfreq : ∀ k : ℕ, ∀ᵐ w ∂(K 2 s).prod (levelLaw c), ∃ᶠ n in atTop,
      pathOf (labelSample c (v n) w) ∉ cornerTailBad (1 / ((k : ℝ) + 1)) (2 * (s * (v n - u))) := by
    intro k
    have hzlim : Tendsto (fun n => (s * v n, s * (1 - v n))) atTop (𝓝 (s * u, s * (1 - u))) :=
      (hvlim.const_mul s).prodMk_nhds ((hvlim.const_sub 1).const_mul s)
    have hδ : Tendsto (fun n => 2 * (s * (v n - u))) atTop (𝓝 0) := by
      simpa using ((hvlim.sub_const u).const_mul s).const_mul 2
    have h := htail _ hz0 _ hz hzlim _ (fun n => mul_pos two_pos (hq n)) hδ
      (1 / ((k : ℝ) + 1)) (by positivity)
    refine ae_frequently_notMem (A := fun n => (fun w => pathOf (labelSample c (v n) w)) ⁻¹'
      cornerTailBad (1 / ((k : ℝ) + 1)) (2 * (s * (v n - u))))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun n => ?_)
    dsimp only
    rw [← hlaw n]
    exact Measure.le_map_apply (hm n) _
  filter_upwards [hend s u hs hu c,
    fixed_length_extensions hcrit hdense hpath happroach htransport hs hu c,
    fixed_completed_ae hcrit hdense hpath happroach htransport hs hu c,
    fixed_local_shift hcrit hdense hpath happroach htransport hs hu hv
      (fun n => ⟨(hgood n).1, (hgood n).2.2.mono fun _ h => h.1⟩) c,
    fixed_sequence_clock happroach htransport hv c, ae_all_iff.2 hreg, ae_all_iff.2 hpair,
    ae_all_iff.2 hfreq] with w hE hX hA hS hC hR hP hF
  let p := labelSample c u w
  change 0 < duration 2 p.1 p.2 ∧ duration 2 p.1 p.2 < ⊤ ∧
    Tendsto (completedLengths p) (𝓝[<] (duration 2 p.1 p.2).toNNReal) (𝓝 0) at hE
  obtain ⟨h0, h1, h2⟩ := hE
  have hcoe : ∀ t : ℝ≥0, (t : ℝ≥0∞) < duration 2 p.1 p.2 ↔ t < (duration 2 p.1 p.2).toNNReal := by
    intro t
    rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal h1.ne]
  -- the stored path is the killed path of completed lengths
  have hval : ∀ t : ℝ≥0, (pathOf p).2.val t = if (t : ℝ≥0∞) < duration 2 p.1 p.2 then completedLengths p t else 0 :=
    stored_eq_completed h1 hX hA h2
  have hTpos : 0 < (duration 2 p.1 p.2).toNNReal := ENNReal.toNNReal_pos h0.ne' h1.ne
  have hlast : ∀ a, S07.sideLeft (pathOf p) a (duration 2 p.1 p.2).toNNReal = 0 := by
    intro a
    have := P143.leftNeBot hTpos
    apply leftLim_eq_of_tendsto
    have hc : Continuous (S07.coordinate a) := by
      cases a
      · exact continuous_fst
      · exact continuous_snd
    have h3 := (hc.tendsto 0).comp h2
    have e : S07.coordinate a (0 : ℝ × ℝ) = 0 := by cases a <;> rfl
    rw [e] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change S07.coordinate a (completedLengths p t) = S07.coordinate a ((pathOf p).2.val t)
    rw [hval t, ite_eq_left ((hcoe t).2 ht)]
  refine goodPath_of_shifts (v := pathOf p) (vn := fun n => pathOf (labelSample c (v n) w))
    (q := fun n => s * (v n - u)) h0 h1 ?_ ?_ hq ?_ ?_ hF hR hP
  · change S07.sideLeft (pathOf p) .left (duration 2 p.1 p.2).toNNReal +
      S07.sideLeft (pathOf p) .right (duration 2 p.1 p.2).toNNReal = 0
    rw [hlast, hlast, add_zero]
  · intro t ht
    have ht' : ¬ (t : ℝ≥0∞) < duration 2 p.1 p.2 := not_lt.2 ht
    rw [hval t, ite_eq_right ht']
  · intro T hT
    exact eventually_lt_of_lt_liminf (hT.trans_le (duration_le_liminf hC))
  · intro T hT
    filter_upwards [hS T hT] with n hn t ht
    have ht' : (t : ℝ≥0∞) < duration 2 p.1 p.2 := (ENNReal.coe_le_coe.2 ht).trans_lt hT
    rw [hval t, ite_eq_left ht']
    exact hn t ht

theorem cutLaw_good (hend : CompletedEndpoint) (htail : CornerTailControl) (hcrit : CritMap_exists)
    (hreadout : S44.CriticalReadout_measurable) (htransport : Q13_transport) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ p ∂cutLaw z, GoodPath (pathOf p) := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hu : z.1 / (z.1 + z.2) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have e : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
    ext <;> field_simp <;> ring
  have hmap := fixed_sample_map htransport hs hu 0
  rw [e] at hmap
  have hr : AEMeasurable pathOf (cutLaw z) :=
    (hreadout z hz).2.1.comp_aemeasurable (hreadout z hz).1
  have := cutLaw_probability hz
  have h := fixed_good hend htail hcrit hreadout htransport hdense hpath happroach hs hu 0
  have hG := goodPath_nullMeasurable ((cutLaw z).map pathOf)
  rw [← hmap] at hr hG ⊢
  exact ae_map_of_nullMeasurable (measurable_labelSample htransport 0 _) hr
    (G := {v | GoodPath v}) hG h

/-- **Gap 4 of P471**: regularity and polarity for every mixture of splits. -/
theorem Gap4_of : CriticalFK.P471.Gap4 := by
  intro hend htail hcrit hreadout htransport hdense hpath happroach ρ hρ
  have := P474.cutMix_prob hρ
  have hm := cutMix_path_aemeasurable hcrit hρ
  have hN : NullMeasurableSet {p | GoodPath (pathOf p)} (ρ.bind cutLaw) := by
    have hG := goodPath_nullMeasurable ((cutMix ρ).map pathOf)
    obtain ⟨T, hT, hTm, he⟩ := hG.exists_measurable_subset_ae_eq
    refine (hm.nullMeasurable hTm).congr ?_
    exact (ae_of_ae_map hm he : ∀ᵐ p ∂cutMix ρ, _)
  have h := P474.ae_bind_of_nullMeasurable measurable_cutLaw hN (hρ.2.mono fun z hz =>
    cutLaw_good hend htail hcrit hreadout htransport hdense hpath happroach hz)
  exact h.mono fun p hp => ⟨GoodPath.regular hp, GoodPath.polar hp⟩

#print axioms Gap4_of
end CriticalFK.P753
