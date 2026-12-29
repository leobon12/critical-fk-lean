import CriticalFK.P145Tiny
import CriticalFK.P184Time
import CriticalFK.P156Readout

/-! A path-only choice of a small jump after any finite list of jump labels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P493
open S07

theorem exists_jump_after {v : CornerPath} (hv : CornerRegular v)
    {x : ℝ} (hx : 0 < x)
    (havoid : ∀ c : ℚ, (c : ℝ) ≠ x → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < v.1 → sidePath v .left t ≠ c)
    {b : ℝ≥0} (hb : b < v.1.toNNReal) :
    ∃ t, b < t ∧ IsJump v (t, .left) := by
  by_contra hn
  obtain ⟨s, hbs, hsT⟩ := exists_between hb
  have hs0 : 0 < s := lt_of_le_of_lt (show 0 ≤ b from bot_le) hbs
  have hval : 0 < sidePath v .left s := P142.sidePath_pos hv ((P142.lt_life hv).2 hsT)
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
        exact hn ⟨t, hbs.trans_le ht.1,
          hs0.trans_le ht.1, (P142.lt_life hv).2 he, hj⟩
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

theorem exists_small_jump_label {v : CornerPath} (hv : CornerRegular v)
    {x : ℝ} (hx : 0 < x)
    (havoid : ∀ c : ℚ, (c : ℝ) ≠ x → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < v.1 → sidePath v .left t ≠ c)
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, m ≤ j ∧ 0 < jumpSize v j ∧ jumpSize v j < ε := by
  have hT := P142.life_pos hv
  have hev : ∀ᶠ u in 𝓝[<] v.1.toNNReal,
      u ≠ v.1.toNNReal → 0 < u → |sideJump v .left u| < ε :=
    (P184.small_jumps v .left v.1.toNNReal hε).filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hb, htail⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hT).1 hev
  let time : ℕ → ℝ≥0 := fun i => (jumpEnumeration v i).elim 0 Prod.fst
  have ht (i : ℕ) : time i < v.1.toNNReal := by
    cases he : jumpEnumeration v i with
    | none => simpa [time, he] using hT
    | some z =>
      have hz := (P142.isJumpEnumeration.2 v).1 z |>.mpr ⟨i, he⟩
      simpa [time, he] using (P142.lt_life hv).1 hz.2.1
  have hmax : (Finset.range m).sup time < v.1.toNNReal :=
    (Finset.sup_lt_iff hT).2 fun i _ => ht i
  obtain ⟨t, hbt, hj⟩ := exists_jump_after hv hx havoid (max_lt hb hmax)
  have htT := (P142.lt_life hv).1 hj.2.1
  obtain ⟨j, he⟩ := (P142.isJumpEnumeration.2 v).1 (t, .left) |>.mp hj
  have hm : m ≤ j := by
    by_contra hn
    have hle := Finset.le_sup (f := time) (Finset.mem_range.2 (Nat.lt_of_not_ge hn))
    have htime : time j = t := by simp [time, he]
    rw [htime] at hle
    exact (not_lt_of_ge (hle.trans (le_max_right _ _))) hbt
  refine ⟨j, hm, ?_, ?_⟩
  · simpa [jumpSize, he] using abs_pos.2 hj.2.2
  · have hs := htail ⟨(le_max_left _ _).trans_lt hbt, htT⟩ htT.ne hj.1
    simpa [jumpSize, he] using hs

#print axioms exists_small_jump_label
end CriticalFK.P493
