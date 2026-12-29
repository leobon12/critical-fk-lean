import CriticalFK.P474IntrinsicDyadic
import CriticalFK.P474StrictClock

/-! Positive births continue to arbitrarily late raw times, using only the
intrinsic dyadic clock and a simple completed trunk of finite positive lifetime. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05 S07 P230

variable {d : MarkedD} {g : Geometry}

theorem intrinsic_positive_active {v : CornerPath} (hv : IntrinsicClock v)
    (a : Side) {s t : ℝ≥0} (hst : s < t) (ht : (t : ℝ≥0∞) < v.1) :
    ∃ u ∈ Ioc s t, 0 < sideJump v a u := by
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
      exact ((hε.trans hq).trans_le (hn j.1 ⟨hsj, hjt⟩)).false
  let δ : ℝ := ((t : ℝ) - s) / 3
  have hδ : 0 < δ := div_pos (sub_pos.2 (NNReal.coe_lt_coe.2 hst)) (by norm_num)
  obtain ⟨n, hn⟩ := ((hv t ht a).2 δ hδ).exists
  have hs := (abs_lt.1 (hn s hst.le)).2
  have ht' := (abs_lt.1 (hn t le_rfl)).1
  rw [hc _ (by positivity)] at hs
  dsimp [δ] at hs ht'
  linarith [NNReal.coe_lt_coe.2 hst]

theorem late_of_intrinsic (hd : P112.Marks d) (hg : P100.Fair g) (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    (h0 : 0 < duration 2 d g) (h1 : duration 2 d g < ⊤)
    (hT : CompletedSimpleTrunk (cutReadout 2 (d, g))) : Late d g := by
  intro s
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ≥0, (ζ : ℝ≥0∞) = duration 2 d g := ⟨_, ENNReal.coe_toNNReal h1.ne⟩
  have hζ0 : 0 < ζ := by rw [← hζ] at h0; exact ENNReal.coe_pos.1 h0
  -- the clock stays below a surviving time up to `s`
  obtain ⟨t, ht, hA⟩ : ∃ t : ℝ≥0, t < ζ ∧ ∀ u ≤ s, quantumClock 2 d g u ≤ t := by
    by_contra hn
    push Not at hn
    have hK : IsCompact (parentTrace d g '' Icc 0 s) :=
      isCompact_Icc.image (P103.parentTrace_continuous d hg.1)
    have hmem : ∀ t < ζ, completedTrunk (cutReadout 2 (d, g)) t ∈ parentTrace d g '' Icc 0 s := by
      intro t ht
      obtain ⟨u, hu, hA⟩ := hn t ht
      rw [completedTrunk_before _ _ (show (t : ℝ≥0∞) < duration 2 d g by
        rw [← hζ]; exact ENNReal.coe_lt_coe.2 ht)]
      exact ⟨completeAt 2 d g t, ⟨zero_le, (show completeAt 2 d g t ≤ u from csInf_le (OrderBot.bddBelow _) (show u ∈ {s | (t : ℝ) < quantumClock 2 d g s} from hA)).trans hu⟩, rfl⟩
    have hz : (cutReadout 2 (d, g)).exploration.lifetime.toNNReal = ζ := by
      show (duration 2 d g).toNNReal = ζ
      rw [← hζ, ENNReal.toNNReal_coe]
    have hc := hT.1
    rw [hz] at hc
    have hnb : (𝓝[<] ζ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hζ0⟩
    have hl : Tendsto (completedTrunk (cutReadout 2 (d, g))) (𝓝[<] ζ)
        (𝓝 (completedTrunk (cutReadout 2 (d, g)) ζ)) := by
      refine (hc ζ ⟨zero_le, le_rfl⟩).mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [self_mem_nhdsWithin] with t ht using ⟨zero_le, le_of_lt ht⟩
    have h2 := hK.isClosed.mem_of_tendsto hl
      (by filter_upwards [self_mem_nhdsWithin] with t ht using hmem t ht)
    rw [completedTrunk_after _ _ (show duration 2 d g ≤ ζ by rw [hζ])] at h2
    obtain ⟨u, -, hu⟩ := h2
    exact P112.trace_ne hd hg.1 u hu
  -- a positive jump after `t`
  obtain ⟨T, h2, h3⟩ := exists_between ht
  have hTd : (T : ℝ≥0∞) < duration 2 d g := by rw [← hζ]; exact ENNReal.coe_lt_coe.2 h3
  obtain ⟨u, hu, h6⟩ := intrinsic_positive_active hI .left h2 hTd
  have hu1 : (u : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 :=
    (ENNReal.coe_le_coe.2 hu.2).trans_lt hTd
  obtain ⟨n, hn, hq, -⟩ := jump_posi hM ⟨zero_le.trans_lt hu.1, hu1, h6.ne'⟩ h6
  refine ⟨n, hn, not_le.1 fun hle => hu.1.not_ge ?_⟩
  rw [← hq]
  exact Real.toNNReal_le_iff_le_coe.2 (hA _ hle)


theorem dyadic_clock_le (hk : DyadicKey d g) {s s' : ℝ≥0} (h : s ≤ s') (h0 : 0 < quantumClock 2 d g s') : quantumClock 2 d g s ≤ quantumClock 2 d g s' := by
  refine le_of_tendsto_of_tendsto (hk s) (hk s') ?_
  filter_upwards [(hk s').eventually (lt_mem_nhds h0)] with n hε
  let ε : ℝ := (1 / 2 : ℝ) ^ n
  have hε0 : 0 < ε := by positivity
  have hf : {n | n ∈ born (posi d g) (rawT d g) s' ∧ size d g n ∈ Ioc ε (2 * ε)}.Finite := by
    by_contra k
    have : cnt (size d g) (born (posi d g) (rawT d g) s') ε = 0 := by unfold cnt; rw [Set.Infinite.ncard k, Nat.cast_zero]
    rw [this, mul_zero] at hε; exact lt_irrefl _ hε
  exact mul_le_mul_of_nonneg_left (cnt_le (born_mono h) hf) (by positivity)

/-- The raw time of a cut is not after the raw time of the clock value of the cut. -/
theorem dyadic_raw_le_complete (hk : DyadicKey d g) {τ t : ℝ≥0} (h0 : 0 < quantumClock 2 d g τ) (ht : t = (quantumClock 2 d g τ).toNNReal)
    (hs : (t : ℝ≥0∞) < duration 2 d g) : τ ≤ completeAt 2 d g t := by
  obtain ⟨u, hu⟩ := lt_iSup_iff.1 (show (t : ℝ≥0∞) < ⨆ s, ENNReal.ofReal (quantumClock 2 d g s) from hs)
  have hu' : (t : ℝ) < quantumClock 2 d g u := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe] at hu; exact Real.lt_toNNReal_iff_coe_lt.1 hu
  refine le_csInf ⟨u, hu'⟩ fun s hs => ?_
  by_contra hlt
  rw [not_le] at hlt
  have h1 := dyadic_clock_le hk hlt.le h0
  have h2 : (t : ℝ) < quantumClock 2 d g s := hs
  rw [ht, Real.coe_toNNReal _ h0.le] at h2
  exact absurd (h2.trans_le h1) (lt_irrefl _)


end CriticalFK.P474
