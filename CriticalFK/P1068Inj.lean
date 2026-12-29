import CriticalFK.P980Plan

/-! P980.Gap2: almost surely every child chart is injective on the boundary circle. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1068
open S07

/-- The labels with either orientation, over one half-open period, cover the circle. -/
theorem label_cover {ν : Measure ℂ} {l : ℝ} (hl : 0 < l) (H : S04.CircleLength ν l)
    {y : ℂ} (hy : y ∈ S04.boundaryCircle) (ε : Bool) {z : ℂ} (hz : z ∈ S04.boundaryCircle) :
    ∃ q ∈ Ico 0 l, S04.boundaryLabel ν y ((if ε then q else -q) / l) = z := by
  set τ := P91.cdf ν l y (S04.turn y z)
  have hτ : τ ∈ Icc (0 : ℝ) 1 :=
    P91.cdf_mem hl H ⟨(P91.turn_mem y z).1, (P91.turn_mem y z).2.le⟩
  have he : S04.boundaryLabel ν y τ = z := P91.label_cdf_turn hl H hy hz
  have h01 : S04.boundaryLabel ν y 1 = S04.boundaryLabel ν y 0 := by
    simpa using P91.label_add_one ν y 0
  cases ε with
  | true =>
    rcases eq_or_lt_of_le hτ.2 with h | h
    · exact ⟨0, ⟨le_rfl, hl⟩, by simp only [ite_true, zero_div]; rw [← h01, ← h, he]⟩
    · refine ⟨τ * l, ⟨mul_nonneg hτ.1 hl.le, by nlinarith⟩, ?_⟩
      simp only [ite_true]
      rw [mul_div_cancel_right₀ _ hl.ne', he]
  | false =>
    rcases eq_or_lt_of_le hτ.1 with h | h
    · exact ⟨0, ⟨le_rfl, hl⟩, by
        simp only [Bool.false_eq_true, ite_false, neg_zero, zero_div]; rw [h, he]⟩
    · refine ⟨(1 - τ) * l, ⟨mul_nonneg (by linarith [hτ.2]) hl.le, by nlinarith⟩, ?_⟩
      have e : (if false = true then (1 - τ) * l else -((1 - τ) * l)) / l = τ - 1 := by
        simp only [Bool.false_eq_true, ite_false]; field_simp; ring
      rw [e, ← P91.label_add_one, sub_add_cancel, he]

/-- One child: a diffuse boundary length of full support and a simple boundary
image make the chart injective on the circle. -/
theorem chart_injOn {d : S05.MarkedD} {g : S05.Geometry} (hd : P112.Marks d)
    (hg : P100.Fair g) {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hn : (S05.pinchRun 2 d g).offspring n = some ch) (hJ : JordanJump ch)
    (hG : P228.CircleGood (ch.disk.1.2.2 : Measure ℂ)) :
    InjOn ch.chart S04.boundaryCircle := by
  obtain ⟨raw, hr, hch⟩ := Option.map_eq_some_iff.1 hn
  have hy : ch.disk.2 ∈ S04.boundaryCircle := by
    rw [← hch]; exact (P112.pinch_run hd hg.1 hg.2 hr).2.2.1
  have hper : ch.perimeter = ((ch.disk.1.2.2 : Measure ℂ) univ).toReal := by
    rw [← hch]
    unfold S05.rawCut at hr
    dsimp only at hr
    split_ifs at hr
    all_goals (rw [← Option.some.inj hr]; rfl)
  have H : S04.CircleLength (ch.disk.1.2.2 : Measure ℂ) ch.perimeter := hper ▸ hG.length
  have hcov : ∀ z ∈ S04.boundaryCircle, ∃ q ∈ Ico 0 ch.perimeter, ch.prime q = z := by
    intro z hz
    obtain ⟨q, hq, e⟩ := label_cover hJ.1 H hy (ch.side != ch.positive) hz
    exact ⟨q, hq, (P474.offspring_prime hn q).trans e⟩
  intro z hz w hw e
  obtain ⟨q, hq, rfl⟩ := hcov z hz
  obtain ⟨r, hr, rfl⟩ := hcov w hw
  rw [hJ.2.2.2 hq hr e]

/-- **P980.Gap2.** -/
theorem Gap2_of : P980.Gap2 := by
  intro ht h z hz c
  have hcut := P474.cuttingLaw h hz
  have H := P228.ae_child P474.disk_limit hcut.1.1 hcut.2.1.2.2.2.1
    (hcut.2.2.mono fun _ hp => hp.2.2.2.2.1)
  rw [← (ht.2.2 z hz c).2] at H
  filter_upwards [ae_of_ae_map (ht.2.2 z hz c).1 H, P474.signed_good ht h hz c]
    with w hw hg n ch hn
  exact chart_injOn hg.1 hg.2.1 hn (hg.2.2.2.2.2.1 n ch hn).1 (hw n ch hn)

end CriticalFK.P1068
