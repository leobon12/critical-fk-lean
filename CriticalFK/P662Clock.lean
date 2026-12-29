import CriticalFK.F04StableClock
import MoT.S32L4H

/-! Dense jumps of the half-stable clock, using its null closed range. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P662
open MoT.Lev MoT.Pf.S02_B3b

lemma clock_jump_between {x : ℝ≥0 → ℝ≥0} (hx : Path x)
    (hn : leb (closure (range x)) = 0) {a b : ℝ≥0} (hab : a < b) :
    ∃ t ∈ Ioo a b, Function.leftLim x t < x t := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  have hxc := hx.mono hac
  have hsub : ¬ Ioc (x a) (x c) ⊆ closure (range x) := by
    intro h
    have hle := measure_mono (μ := leb) h
    rw [hn, MoT.Pf.S02_B3.leb_Ioc] at hle
    have : x c - x a = 0 := by exact_mod_cast le_zero_iff.mp hle
    exact (tsub_pos_iff_lt.mpr hxc).ne' this
  obtain ⟨y, hy, hyn⟩ := not_subset.mp hsub
  let t := invR x y
  have hyt : y < x t := lt_of_le_of_ne (le_at_invR hx y)
    (fun he => hyn (he ▸ subset_closure (mem_range_self t)))
  have hat : a < t := by
    by_contra h
    exact (not_le_of_gt hy.1) (hyt.le.trans (hx.mono.monotone (not_lt.mp h)))
  have hyc : y < x c := hy.2.lt_of_ne (fun he => hyn (he ▸ subset_closure (mem_range_self c)))
  have htc : t ≤ c := csInf_le (OrderBot.bddBelow _) hyc
  have ht0 : 0 < t := (zero_le.trans_lt hat)
  haveI : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
  have hleft : Function.leftLim x t ≤ y := by
    apply le_of_tendsto (hx.mono.monotone.tendsto_leftLim t)
    filter_upwards [self_mem_nhdsWithin] with r hr using le_of_lt_invR hr
  exact ⟨t, ⟨hat, htc.trans_lt hcb⟩, hleft.trans_lt hyt⟩

lemma clock_jumps_infinite {x : ℝ≥0 → ℝ≥0} (hx : Path x)
    (hn : leb (closure (range x)) = 0) {T : ℝ≥0} (hT : 0 < T) :
    {t | t ∈ Ioo 0 T ∧ Function.leftLim x t < x t}.Infinite := by
  intro hf
  obtain ⟨t, ht, hj⟩ := clock_jump_between hx hn hT
  obtain ⟨s, hs, hmin⟩ := hf.exists_minimalFor id _ ⟨t, ht, hj⟩
  obtain ⟨u, hu, hju⟩ := clock_jump_between hx hn hs.1.1
  have hum : u ∈ {t | t ∈ Ioo 0 T ∧ Function.leftLim x t < x t} :=
    ⟨⟨hu.1, hu.2.trans hs.1.2⟩, hju⟩
  exact (not_le_of_gt hu.2) (hmin hum hu.2.le)

end CriticalFK.P662
