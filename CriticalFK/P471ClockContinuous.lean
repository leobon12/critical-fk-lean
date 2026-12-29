import CriticalFK.P471ClockOrder

/-! A matched intrinsic clock has no gaps in its range and is continuous in raw time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07 P230
variable {d : MarkedD} {g : Geometry}

theorem positive_between (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g))))
    {a b : ℝ≥0} (hab : a < b) (hb : (b : ℝ≥0∞) < duration 2 d g) :
    ∃ n ∈ posi d g, qT d g n ∈ Ioc a b := by
  by_contra hn
  have he : {n | n ∈ posi d g ∧ qT d g n ≤ a} =
      {n | n ∈ posi d g ∧ qT d g n ≤ b} := by
    ext n
    constructor
    · exact fun h => ⟨h.1, h.2.trans hab.le⟩
    · intro h
      exact ⟨h.1, not_lt.1 fun ha => hn ⟨n, h.1, ha, h.2⟩⟩
  have ha := window_dyadic_tendsto hM hI ((ENNReal.coe_lt_coe.2 hab).trans hb)
  have hb' := window_dyadic_tendsto hM hI hb
  rw [he] at ha
  exact hab.ne (NNReal.coe_injective (tendsto_nhds_unique ha hb'))

theorem coe_qT (hM : MatchedJumps (cutReadout 2 (d, g)))
    {n : ℕ} (hn : n ∈ posi d g) :
    (qT d g n : ℝ) = quantumClock 2 d g (rawT d g n) :=
  Real.coe_toNNReal _ (positive_clock hM hn).le

theorem clock_lt_duration (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g)
    (s : ℝ≥0) : ENNReal.ofReal (quantumClock 2 d g s) < duration 2 d g := by
  obtain ⟨n, hn, hsn⟩ := hL s
  obtain ⟨a, c, -, -, -, hj, -⟩ := posi_jump hM hn
  apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ((dyadicKey_of hM hI hL).monotone hM hL hsn.le))
  exact hj.2.1

theorem clock_continuous (hM : MatchedJumps (cutReadout 2 (d, g)))
    (hI : IntrinsicClock (branchPath (cutReadout 2 (d, g)))) (hL : Late d g) :
    Continuous (quantumClock 2 d g) := by
  have hK := dyadicKey_of hM hI hL
  have hm := hK.monotone hM hL
  apply continuous_iff_continuousAt.2
  intro s
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun t => ha0.trans_le (hK.nonneg t)
    · have ha0 := not_lt.1 ha0
      let a' : ℝ≥0 := ⟨a, ha0⟩
      let q := (quantumClock 2 d g s).toNNReal
      have hq : (q : ℝ) = quantumClock 2 d g s := Real.coe_toNNReal _ (hK.nonneg s)
      have haq : a' < q := by exact_mod_cast (hq ▸ ha)
      obtain ⟨b, hab, hbq⟩ := exists_between haq
      have hbζ : (b : ℝ≥0∞) < duration 2 d g :=
        (ENNReal.coe_lt_coe.2 hbq).trans (clock_lt_duration hM hI hL s)
      obtain ⟨n, hn, hna, hnb⟩ := positive_between hM hI hab hbζ
      have hnq : quantumClock 2 d g (rawT d g n) < quantumClock 2 d g s := by
        rw [← coe_qT hM hn, ← hq]
        exact_mod_cast hnb.trans_lt hbq
      have hns : rawT d g n < s := lt_of_not_ge fun h => hnq.not_ge (hm h)
      filter_upwards [eventually_gt_nhds hns] with t ht
      exact (show a < quantumClock 2 d g (rawT d g n) by
        rw [← coe_qT hM hn]; exact_mod_cast hna).trans_le (hm ht.le)
  · intro b hb
    obtain ⟨r, hr, hrζ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (clock_lt_duration hM hI hL s)
    let q := (quantumClock 2 d g s).toNNReal
    have hq : (q : ℝ) = quantumClock 2 d g s := Real.coe_toNNReal _ (hK.nonneg s)
    have hqr : q < r := ENNReal.coe_lt_coe.1 hr
    have hb0 : 0 < b := (hK.nonneg s).trans_lt hb
    let b' : ℝ≥0 := ⟨b, hb0.le⟩
    have hqb : q < b' := by exact_mod_cast (hq ▸ hb)
    obtain ⟨u, hqu, hu⟩ := exists_between (lt_min hqr hqb)
    have huζ : (u : ℝ≥0∞) < duration 2 d g :=
      (ENNReal.coe_lt_coe.2 (hu.trans_le (min_le_left _ _))).trans hrζ
    obtain ⟨n, hn, hnq, hnu⟩ := positive_between hM hI hqu huζ
    have hsq : quantumClock 2 d g s < quantumClock 2 d g (rawT d g n) := by
      rw [← coe_qT hM hn, ← hq]
      exact_mod_cast hnq
    have hsn : s < rawT d g n := lt_of_not_ge fun h => hsq.not_ge (hm h)
    filter_upwards [eventually_lt_nhds hsn] with t ht
    apply (hm ht.le).trans_lt
    rw [← coe_qT hM hn]
    exact_mod_cast hnu.trans_lt (hu.trans_le (min_le_right _ _))

#print axioms clock_continuous
end CriticalFK.P471
