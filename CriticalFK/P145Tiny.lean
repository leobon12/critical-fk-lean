import CriticalFK.P145Polarity
import CriticalFK.P145Exhaustion
import CriticalFK.S07StatementsLifetime
import Mathlib.Topology.Order.IntermediateValue

/-! Tiny-perimeter selections exhaust the corner. A continuous final segment
would hit a rational level, contradicting Cauchy point polarity. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P145
open S07

theorem exists_small_jump {v : CornerPath} (hv : CornerRegular v)
    {x : ℝ} (hx : 0 < x)
    (havoid : ∀ c : ℚ, (c : ℝ) ≠ x → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < v.1 → sidePath v .left t ≠ c)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t, IsJump v (t, .left) ∧ perimeter v t < δ := by
  by_contra hn
  have hT := P142.life_pos hv
  have hev : ∀ᶠ t in 𝓝[<] v.1.toNNReal, perimeter v t < δ :=
    hv.2.2.1.eventually_lt_const hδ
  obtain ⟨b, hb, htail⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 hev
  obtain ⟨s, hbs, hsT⟩ := exists_between (show b < v.1.toNNReal from hb)
  have hs0 : 0 < s := lt_of_le_of_lt (show 0 ≤ b from bot_le) hbs
  have hs := (P142.lt_life hv).2 hsT
  have hval : 0 < sidePath v .left s := P142.sidePath_pos hv hs
  obtain ⟨c, hc0, hcu⟩ := exists_rat_btwn (lt_min hval hx)
  have hc : (c : ℝ) < sidePath v .left s := hcu.trans_le (min_le_left _ _)
  have hcx : (c : ℝ) ≠ x := (hcu.trans_le (min_le_right _ _)).ne
  have hcont : ContinuousOn (sidePath v .left) (Icc s v.1.toNNReal) := by
    intro t ht
    have he : sideLeft v .left t = sidePath v .left t := by
      rcases ht.2.eq_or_lt with he | he
      · rw [he, P142.sideLeft_life hv, P142.sidePath_life hv]
      · apply (sub_eq_zero.1 ?_).symm
        by_contra hj
        exact hn ⟨t, ⟨hs0.trans_le ht.1, (P142.lt_life hv).2 he, hj⟩,
          htail ⟨hbs.trans_le ht.1, he⟩⟩
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_iff_continuous_left'_right'.2
    refine ⟨?_, (P142.cadlag_side v .left).isRightContinuous t⟩
    change Tendsto (sidePath v .left) (𝓝[<] t) (𝓝 (sidePath v .left t))
    rw [← he]
    exact (P142.cadlag_side v .left).tendsto_nhdsLT_leftLim t
  have hmem : (c : ℝ) ∈ Icc (sidePath v .left v.1.toNNReal) (sidePath v .left s) := by
    rw [P142.sidePath_life hv]
    exact ⟨hc0.le, hc.le⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hsT.le hcont hmem
  have htT : t < v.1.toNNReal := lt_of_le_of_ne ht.2 (by
    intro h
    rw [h, P142.sidePath_life hv] at he
    exact hc0.ne' he.symm)
  exact havoid c hcx t ((P142.lt_life hv).2 htT) he

/-- Clause four of L5.4a, with only the named L5.1 hypothesis. -/
theorem tiny_perimeter_exhaustion_of (h1 : S07.L5_1) :
    ∀ z ∈ F04.positiveQuadrant, ∀ δ η : ℝ, 0 < δ → 0 < η →
      ∃ q, AdmissibleTest q ∧ cornerLaw z {v | selectedStop q v < v.1 ∧
        perimeter v (selectedStop q v).toNNReal < δ} > 1 - ENNReal.ofReal η := by
  intro z hz δ η hδ hη
  have hQ := (h1.2 z hz).1
  letI := hQ.1
  have ha : ∀ᵐ v ∂cornerLaw z, ∀ c : ℚ, (c : ℝ) ≠ z.1 →
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → sidePath v .left t ≠ c := by
    apply ae_all_iff.2
    intro c
    by_cases hc : (c : ℝ) = z.1
    · exact Eventually.of_forall fun _ h => (h hc).elim
    · filter_upwards [corner_avoids_level h1.1 hQ hc] with v hv _
      exact hv
  apply smallTest_exhaustion (h1.2 z hz).2.1 ?_ hη
  filter_upwards [(h1.2 z hz).2.1, ha] with v hv ha
  exact exists_small_jump hv hz.1 ha hδ

#print axioms tiny_perimeter_exhaustion_of
end CriticalFK.P145
