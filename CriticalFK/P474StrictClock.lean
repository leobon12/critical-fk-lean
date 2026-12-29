import CriticalFK.P474InversePrefixes

/-! Intrinsic clock recovery excludes flat intervals of the inverse clock.
This argument also handles the fallback in `lengthReadout` explicitly. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem intrinsic_active {v : CornerPath} (hv : IntrinsicClock v)
    (a : S07.Side) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < v.1) :
    ∃ u ∈ Ioc s t, sideJump v a u ≠ 0 := by
  by_contra! hn
  have hc : ∀ ε > 0, S07.positiveCount v a ε s = S07.positiveCount v a ε t := by
    intro ε hε
    unfold S07.positiveCount
    congr 2
    ext n
    constructor
    · rintro ⟨j, hj, ha, hs, hq⟩
      exact ⟨j, hj, ha, hs.trans hst.le, hq⟩
    · rintro ⟨j, hj, ha, hjt, hq⟩
      refine ⟨j, hj, ha, ?_, hq⟩
      by_contra! hsj
      rw [hn j.1 ⟨hsj, hjt⟩] at hq
      exact (hε.trans hq).false
  let δ : ℝ := ((t : ℝ) - s) / 3
  have hδ : 0 < δ := div_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hst)) (by norm_num)
  obtain ⟨n, hn⟩ := ((hv t ht a).2 δ hδ).exists
  have hs := (abs_lt.1 (hn s hst.le)).2
  have ht' := (abs_lt.1 (hn t le_rfl)).1
  rw [hc _ (by positivity)] at hs
  dsimp [δ] at hs ht'
  linarith [NNReal.coe_lt_coe.2 hst]

theorem cadlag_eq_const_on {z : S05.LengthPath} {s t : ℝ≥0} {c : S05.Split}
    (he : ∀ᵐ r : ℝ, s < r.toNNReal → r.toNNReal < t → z.val r.toNNReal = c)
    {u : ℝ≥0} (hu : u ∈ Ico s t) : z.val u = c := by
  refine tendsto_nhds_unique_of_frequently_eq (z.property.isRightContinuous u)
    tendsto_const_nhds ?_
  rw [frequently_nhdsWithin_iff, frequently_iff]
  intro U hU
  obtain ⟨v, hv, hUv⟩ :=
    (mem_nhdsGE_iff_exists_Ico_subset' (show u < u + 1 by simp)).1
      (mem_nhdsWithin_of_mem_nhds hU)
  have hmin : u < min v t := lt_min hv hu.2
  have hpos : 0 < volume (Ioo (u : ℝ) (min v t)) := by
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    exact sub_pos.2 (NNReal.coe_lt_coe.2 hmin)
  have hx : ∃ r ∈ Ioo (u : ℝ) (min v t), z.val r.toNNReal = c := by
    by_contra! hn
    apply hpos.ne'
    refine measure_mono_null (fun r hr => ?_) (ae_iff.1 he)
    have hr0 : 0 ≤ r := u.coe_nonneg.trans hr.1.le
    have hr1 : u < r.toNNReal := NNReal.coe_lt_coe.1 (by
      rw [Real.coe_toNNReal _ hr0]; exact hr.1)
    have hr2 : r.toNNReal < min v t := NNReal.coe_lt_coe.1 (by
      rw [Real.coe_toNNReal _ hr0]; exact hr.2)
    exact fun h => hn r hr (h (hu.1.trans_lt hr1) (hr2.trans_le (min_le_right _ _)))
  obtain ⟨r, hr, heq⟩ := hx
  have hr0 : 0 ≤ r := u.coe_nonneg.trans hr.1.le
  have hr1 : u < r.toNNReal := NNReal.coe_lt_coe.1 (by
    rw [Real.coe_toNNReal _ hr0]; exact hr.1)
  have hr2 : r.toNNReal < v := NNReal.coe_lt_coe.1 (by
    rw [Real.coe_toNNReal _ hr0]
    exact hr.2.trans_le (NNReal.coe_le_coe.2 (min_le_left _ _)))
  exact ⟨r.toNNReal, hUv ⟨hr1.le, hr2⟩, heq, hr1⟩

/-- The length path is constant while the inverse clock stands still. For the parameter 2 the path is the càdlàg version of the
raw splits, so the end of the interval is excluded. -/
theorem length_of_complete_eq {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry} {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < S05.duration γ d g) (he : S05.completeAt γ d g s = S05.completeAt γ d g t)
    {u : ℝ≥0} (hu : u ∈ Ico s t) :
    (S05.lengthReadout γ d g).val u = (S05.lengthReadout γ d g).val s := by
  have hst : s < t := hu.1.trans_lt hu.2
  have hc : ∀ r ∈ Ico s t, S05.rawSplit γ d g r = S05.splitAt γ d g (S05.completeAt γ d g s) := by
    intro r hr
    have hrT : (r : ℝ≥0∞) < S05.duration γ d g := (ENNReal.coe_lt_coe.2 hr.2).trans ht
    have htime : S05.completeAt γ d g r = S05.completeAt γ d g s :=
      le_antisymm ((P103.completeAt_mono γ d g hr.2.le ht).trans_eq he.symm)
        (P103.completeAt_mono γ d g hr.1 hrT)
    simp only [S05.rawSplit, hrT, ite_true, htime]
  by_cases hγ : γ = 2
  · subst hγ
    rw [S05.lengthReadout_two]
    by_cases h : ∃ z : S05.LengthPath, ∀ᵐ r : ℝ, 0 < r → z.val r.toNNReal = S05.rawSplit 2 d g r.toNNReal
    · obtain ⟨z, hz⟩ := h
      rw [S05.pathReadout_of hz]
      have hconst : ∀ᵐ r : ℝ, s < r.toNNReal → r.toNNReal < t →
          z.val r.toNNReal = S05.splitAt 2 d g (S05.completeAt 2 d g s) := by
        filter_upwards [hz] with r hr hs' ht'
        have hr0 : 0 < r := Real.toNNReal_pos.1 ((show 0 ≤ s from zero_le).trans_lt hs')
        exact (hr hr0).trans (hc _ ⟨hs'.le, ht'⟩)
      exact (cadlag_eq_const_on hconst hu).trans (cadlag_eq_const_on hconst ⟨le_rfl, hst⟩).symm
    · have he0 : S05.pathReadout 2 d g = S05.constantLengths 0 := by
        unfold S05.pathReadout
        exact dite_eq_right h
      rw [he0]
      rfl
  · rw [S05.lengthReadout_ne_two hγ]
    dsimp only
    split_ifs with h
    · exact (hc u hu).trans (hc s ⟨le_rfl, hst⟩).symm
    · rfl

theorem inverse_strict {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hc : IntrinsicClock (branchPath (cutReadout γ (d, g))))
    {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < S05.duration γ d g) :
    S05.completeAt γ d g s < S05.completeAt γ d g t := by
  refine lt_of_le_of_ne (P103.completeAt_mono γ d g hst.le ht) ?_
  intro he
  let v := branchPath (cutReadout γ (d, g))
  have hconst : ∀ u ∈ Ico s t, v.2.val u = v.2.val s := fun u hu => length_of_complete_eq ht he hu
  obtain ⟨w, hsw, hwt⟩ := exists_between hst
  obtain ⟨u, hu, hj⟩ := intrinsic_active hc .left hsw ((ENNReal.coe_lt_coe.2 hwt).trans ht)
  have huT : u < t := hu.2.trans_lt hwt
  haveI : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hu.1⟩
  have hl : sideLeft v .left u = sidePath v .left s := by
    apply leftLim_eq_of_tendsto
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu.1)] with r hr hsr
    exact (congrArg (coordinate .left) (hconst r ⟨hsr.le, hr.trans huT⟩)).symm
  apply hj
  change sideJump v .left u = 0
  rw [sideJump, hl]
  exact sub_eq_zero.2 (congrArg (coordinate .left) (hconst u ⟨hu.1.le, huT⟩))

/-- A level strictly below the last inverse time is already exceeded inside
the prefix, even if the raw recovered clock is not assumed monotone. -/
theorem clock_witness_before {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    (hc : IntrinsicClock (branchPath (cutReadout γ (d, g))))
    {t H : ℝ≥0} (ht : t < H) (hH : (H : ℝ≥0∞) < S05.duration γ d g) :
    ∃ r < S05.completeAt γ d g H, (t : ℝ) < S05.quantumClock γ d g r := by
  have hi := inverse_strict hc ht hH
  have htT := (ENNReal.coe_lt_coe.2 ht).trans hH
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 htT
  have hn : {r | (t : ℝ) < S05.quantumClock γ d g r}.Nonempty := by
    refine ⟨r, ?_⟩
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hr
    exact Real.lt_toNNReal_iff_coe_lt.1 hr
  obtain ⟨r, hr, hrt⟩ := exists_lt_of_csInf_lt hn hi
  exact ⟨r, hrt, hr⟩

namespace ClockPrefix
variable {d e : S05.MarkedD} {g h : S05.Geometry}
  {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (P : ClockPrefix d e g h s φ)
include P

theorem trunk_before (γ : ℝ)
    (hc : IntrinsicClock (branchPath (cutReadout γ (d, g))))
    {t H : ℝ≥0} (ht : t < H) (hH : (H : ℝ≥0∞) < S05.duration γ d g)
    (hs : S05.completeAt γ d g H ≤ s) :
    (S05.run γ d g).geometry.trunk t = (S05.run γ e h).geometry.trunk t := by
  obtain ⟨r, hr, hrt⟩ := clock_witness_before hc ht hH
  exact (P.restrict (hr.le.trans hs)).trunk γ hrt

theorem target_before (γ : ℝ)
    (hc : IntrinsicClock (branchPath (cutReadout γ (d, g))))
    {t H : ℝ≥0} (ht : t < H) (hH : (H : ℝ≥0∞) < S05.duration γ d g)
    (hs : S05.completeAt γ d g H ≤ s) :
    S05.targetComponent d g (S05.completeAt γ d g t) =
      S05.targetComponent e h (S05.completeAt γ e h t) := by
  obtain ⟨r, hr, hrt⟩ := clock_witness_before hc ht hH
  exact (P.restrict (hr.le.trans hs)).target_complete γ hrt

end ClockPrefix
end CriticalFK.P474
