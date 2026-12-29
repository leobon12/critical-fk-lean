import CriticalFK.P755Limit

/-! Gap 6 of the plan P471: the law of the lengths at every split. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P755
open S05 S44 P471

theorem Gap6_of : P471.Gap6 := by
  intro htail hcrit hreadout htransport hdense hpath happroach hclock z hz
  let s := z.1 + z.2
  let u := z.1 / s
  have hs : 0 < s := add_pos hz.1 hz.2
  have hu : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hz.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hz.2)⟩
  have h1 : s * u = z.1 := mul_div_cancel₀ _ hs.ne'
  have h2 : s * (1 - u) = z.2 := by rw [mul_sub, h1, mul_one]; exact add_sub_cancel_left _ _
  have hzu : (s * u, s * (1 - u)) = z := Prod.ext h1 h2
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hv' := hv.2
  rw [ae_dirac_eq] at hv'
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 :=
    fun n => ⟨(hv'.2.2.2.1 n).1, (hv'.2.2.2.1 n).2.1⟩
  have hq : Tendsto (fun n => s * (v n - u)) atTop (𝓝 0) := by
    simpa using (hv'.2.2.2.2.sub_const u).const_mul s
  let zn : ℕ → ℝ × ℝ := fun n => (s * v n, s * (1 - v n))
  have hzn : ∀ n, zn n ∈ F04.positiveQuadrant := fun n =>
    ⟨mul_pos hs (hvs n).1, mul_pos hs (sub_pos.2 (hvs n).2)⟩
  have hstart : ∀ n, zn n = (z.1 + s * (v n - u), z.2 - s * (v n - u)) := by
    intro n
    refine Prod.ext ?_ ?_
    · change s * v n = z.1 + s * (v n - u); rw [← h1]; ring
    · change s * (1 - v n) = z.2 - s * (v n - u); rw [← h2]; ring
  have hlim : Tendsto zn atTop (𝓝 z) := by
    have ha := (tendsto_const_nhds (x := z.1)).add hq
    have hb := (tendsto_const_nhds (x := z.2)).sub hq
    rw [funext hstart]
    simpa using ha.prodMk_nhds hb
  let μ := (K 2 s).prod (levelLaw 0)
  have := K_probability hs
  have := P202.isProbability_gff Lib.N31_1Fin.dwin_adm 0
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure ((K 2 s).prod _))
  let X := fun (a : ℝ) (w : S05.D × Fld dWin) =>
    S07.branchPath (S07.cutReadout 2 (labelSample 0 a w))
  have hXm : ∀ a ∈ Ioo (0 : ℝ) 1, AEMeasurable (X a) μ := fun a ha =>
    fixed_readout_measurable hreadout htransport hs ha 0
  have hmap : ∀ a ∈ Ioo (0 : ℝ) 1, μ.map (X a) =
      (cutLaw (s * a, s * (1 - a))).map (fun p => S07.branchPath (S07.cutReadout 2 p)) := by
    intro a ha
    have hza : (s * a, s * (1 - a)) ∈ F04.positiveQuadrant :=
      ⟨mul_pos hs ha.1, mul_pos hs (sub_pos.2 ha.2)⟩
    have hr := (hreadout _ hza).2.1.comp_aemeasurable (hreadout _ hza).1
    rw [← fixed_sample_map htransport hs ha 0] at hr ⊢
    exact (AEMeasurable.map_map_of_aemeasurable hr
      (measurable_labelSample htransport 0 a).aemeasurable).symm
  have hregular : ∀ᵐ p ∂cutLaw z, S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p)) := by
    have h := hclock _ (splitLaw_dirac hz)
    rw [cutMix_dirac] at h
    exact h.mono fun p hp => hp.1
  have hregw : ∀ᵐ w ∂μ, S07.CornerRegular (X u w) :=
    fixed_sample_ae htransport hs hu 0 (R := fun p =>
      S07.CornerRegular (S07.branchPath (S07.cutReadout 2 p))) (by rw [hzu]; exact hregular)
  have hgoal : μ.map (X u) = S07.cornerLaw z := by
    refine limit_law htail (hXm u hu) (fun n => hXm _ (hvs n)) hz hzn (fun n => ?_) hlim
      (fun n => (hmap _ (hvs n)).trans (hgood n).2.1) hregw hq hstart ?_
    · rw [hstart n]; ring
    · filter_upwards [hregw, fixed_local_shift hcrit hdense hpath happroach htransport hs hu hv
        (fun n => ⟨(hgood n).1, (hgood n).2.2.mono fun _ h => h.1⟩) 0] with w hr hw S hS
      filter_upwards [hw S hS] with n hn t ht
      refine (hn t ht).trans ?_
      rw [show (X u w).2.val t = _ from
        stored_sample hr ((ENNReal.coe_le_coe.2 ht).trans_lt hS)]
  rw [← hgoal, hmap u hu, hzu]

#print axioms Gap6_of
end CriticalFK.P755
