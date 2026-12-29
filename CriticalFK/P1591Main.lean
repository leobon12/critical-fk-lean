import CriticalFK.P1591Area
import CriticalFK.P1591Plane
import CriticalFK.P1591Limit
import CriticalFK.P1193Plan
import CriticalFK.P1276Read
import CriticalFK.P910Regular
import CriticalFK.P662

/-! P1591: `P1193.Gap4`, the areas of the pieces add up to the area of the disk, in law, at EVERY split. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04 S48

/-- Every split, one level. -/
theorem above_all (h : ∀ c, ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), above c (u, 1 - u) = one c) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) : above c (u, 1 - u) = one c := by
  have hz : ((u, 1 - u) : ℝ × ℝ) ∈ positiveQuadrant := ⟨hu.1, sub_pos.2 hu.2⟩
  have := (corner_spec hz).1
  let y : ℕ → CornerPath → ℝ≥0∞ := fun k v => c / ENNReal.ofReal (((v.2.val (tick k)).1 + (v.2.val (tick k)).2) ^ 2)
  have my : ∀ k, Measurable (y k) := fun k => by
    have m : Measurable fun v : CornerPath => v.2.val (tick k) := (measurable_pi_apply (tick k)).comp (measurable_subtype_coe.comp measurable_snd)
    exact measurable_const.div ((m.fst.add m.snd).pow_const 2).ennreal_ofReal
  have e : ∀ k, ∫⁻ v in {v | (tick k : ℝ≥0∞) < v.1}, above c (v.2.val (tick k)) ∂cornerLaw (u, 1 - u) =
      ∫⁻ v, {v : CornerPath | (tick k : ℝ≥0∞) < v.1}.indicator (fun v => one (y k v)) v ∂cornerLaw (u, 1 - u) := fun k => by
    rw [lintegral_indicator (live_meas _)]
    refine lintegral_congr_ae ?_
    have h2 : ∀ᵐ v ∂(cornerLaw (u, 1 - u)).restrict {v | (tick k : ℝ≥0∞) < v.1}, v.2.val (tick k) ∈ positiveQuadrant := by
      rw [ae_restrict_iff' (live_meas _)]
      filter_upwards [(corner_spec hz).2.2.1] with v hv h' using hv.2.2.2.1 _ h'
    filter_upwards [place_ae hz (tick_pos k) (fine_meas c) (fine_plane h c), h2] with v hv hv2 using hv hv2
  have h3 := above_limit hz c
  simp only [e] at h3
  refine tendsto_nhds_unique h3 ?_
  have h4 : ∫⁻ _ : CornerPath, one c ∂cornerLaw (u, 1 - u) = one c := by rw [lintegral_const, measure_univ, mul_one]
  rw [← h4]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun k => (one_measurable.comp (my k)).indicator (live_meas _))
    (fun k => .of_forall fun v => (indicator_le_self _ _ v).trans prob_le_one) (by rw [lintegral_one]; exact measure_ne_top _ _) ?_
  filter_upwards [(corner_spec hz).2.2.1] with v hv
  have h5 : Tendsto (fun k => y k v) atTop (𝓝 c) := by
    have h6 := start_tendsto v
    rw [hv.1] at h6
    have h7 : Tendsto (fun k => ((v.2.val (tick k)).1 + (v.2.val (tick k)).2) ^ 2) atTop (𝓝 ((u + (1 - u)) ^ 2)) :=
      (((continuous_fst.tendsto _).comp h6).add ((continuous_snd.tendsto _).comp h6)).pow 2
    have h8 := ENNReal.Tendsto.const_div (a := c) (ENNReal.tendsto_ofReal h7) (.inr h1)
    rw [show (u + (1 - u)) ^ 2 = 1 by ring, ENNReal.ofReal_one, div_one] at h8
    exact h8
  refine (tail_tendsto h5 (area_atom h0 h1)).congr' ?_
  have h9 : Tendsto (fun k => (tick k : ℝ≥0∞)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_coe.2 tick_zero; rwa [ENNReal.coe_zero] at this
  filter_upwards [h9.eventually (gt_mem_nhds hv.2.1)] with k hk
  exact (indicator_of_mem (show v ∈ {v : CornerPath | (tick k : ℝ≥0∞) < v.1} from hk) (fun v => one (y k v))).symm

/-- The order by size does not change the law. -/
theorem by_size {v : CornerPath} (ht : v.1 < ⊤) (hv : v ∈ P660.RankSet) (c : ℝ≥0∞) :
    chance P1193.areaLaw (fun i => ENNReal.ofReal (jumpSize v (bySize v i) ^ 2)) c = prob c v := by
  obtain ⟨h1, h2, h3⟩ := P910.bySize_spec ht hv
  have hne : ∀ n, wt v (fun _ => True) n ≠ 0 ↔ (jumpEnumeration v n).isSome := fun n => by
    rw [wt_ne, Option.isSome_iff_exists]; exact exists_congr fun j => iff_of_eq (and_true _)
  have h4 : ∀ i, wt v (fun _ => True) (bySize v i) ≠ 0 := fun i => (hne _).2 (h2 i)
  refine over_equiv (Equiv.ofBijective (fun i => ⟨bySize v i.1, h4 i.1⟩) ⟨fun i j h => Subtype.ext (h1 (congrArg Subtype.val h)), ?_⟩)
    (fun i => wt_all v _) c
  rintro ⟨n, hn⟩
  obtain ⟨i, hi⟩ := h3 n ((hne n).1 hn)
  exact ⟨⟨i, by change ENNReal.ofReal _ ≠ 0; rw [← wt_all]; exact h4 i⟩, Subtype.ext hi⟩

theorem ranks_ae {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, v.1 < ⊤ ∧ v ∈ P660.RankSet := by
  filter_upwards [(corner_spec hz).2.2.1, P662.FanJumpSizes_of z hz] with v hv h
  refine ⟨hv.2.2.1, fun n m hn hm he => h.1 hn hm he, fun N => ?_⟩
  obtain ⟨n, hn, hN⟩ := h.2.exists_gt N
  exact ⟨n, hN.le, hn⟩

/-- **The areas of the pieces at every split.** -/
theorem Gap4_of : CriticalFK.P1193.Gap4 := by
  rintro ⟨Ω, _, _, T, hT, hF⟩ u hu
  have hz : ((u, 1 - u) : ℝ × ℝ) ∈ positiveQuadrant := ⟨hu.1, sub_pos.2 hu.2⟩
  have := (corner_spec hz).1
  intro μ F
  let F' : CornerPath × (ℕ → ℝ≥0∞) → ℝ≥0∞ := fun q => ∑' i, ENNReal.ofReal (jumpSize q.1 (P908.rankM q.1 i) ^ 2) * q.2 i
  have mF' : Measurable F' := Measurable.tsum fun i =>
    (((P1276.measurable_rankedSize i).comp measurable_fst).pow_const 2).ennreal_ofReal.mul ((measurable_pi_apply i).comp measurable_snd)
  have hr : ∀ᵐ q ∂μ, F q = F' q := by
    have h1 : ∀ᵐ q ∂μ, q.1 ∈ P660.RankSet := Measure.quasiMeasurePreserving_fst.ae ((ranks_ae hz).mono fun v hv => hv.2)
    filter_upwards [h1] with q hq
    exact tsum_congr fun i => by rw [P908.bySize_eq hq]
  have mF : AEMeasurable F μ := ⟨F', mF', hr⟩
  refine ⟨mF, ?_⟩
  have : IsProbabilityMeasure (μ.map F) := (Measure.isProbabilityMeasure_map_iff mF).2 inferInstance
  refine ext_tails fun c h0 h1 => ?_
  rw [Measure.map_congr hr, Measure.map_apply mF' measurableSet_Ioi, Measure.prod_apply (mF' measurableSet_Ioi)]
  refine Eq.trans ?_ (above_all (above_ae hT hF) hu h0 h1)
  refine lintegral_congr_ae ?_
  filter_upwards [ranks_ae hz] with v hv
  rw [← by_size hv.1 hv.2]
  simp only [P908.bySize_eq hv.2]
  rfl

#print axioms Gap4_of
end CriticalFK.P1591
