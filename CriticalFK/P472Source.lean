import CriticalFK.P472Clock
import CriticalFK.S44StatementsSource
import CriticalFK.P228Geometry

/-! P472, part 13: almost every sample is good (`Smp`), and **the completed trunk starts at the source** (`Q16_source`). -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 S44 S07
open P114 (Same)

theorem marks_meas : MeasurableSet {d : S05.MarkedD | P112.Marks d} :=
  (P91.measurableSet_circle.preimage measurable_fst.snd).inter ((P91.measurableSet_circle.preimage measurable_snd).inter
    (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)

theorem marks_J {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 z, P112.Marks d :=
  (P228.ae_parent limit4 hz).mono fun _ h => h.marks

/-- **Almost every sample is good**, for each random split. -/
theorem ae_smp (h1 : CritMap_exists) (h2 : Q13_trunk) (h3 : Q13_loops) (h4 : Q13_meet) (h5 : Q13_dense) (h6 : Q17_clock)
    {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) : ∀ᵐ p ∂cutMix ρ, ∃ h g₀, Smp h p.1 g₀ ∧ Same p.2 g₀ := by
  filter_upwards [ae_geo (ae_real h1 h2 h3 h4 h5) hρ, ae_disk marks_meas (fun z hz => marks_J hz) hρ, h6 ρ hρ] with p ⟨h, g₀, hc, hs⟩ hd hq
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run hs
  rw [e] at hq
  exact ⟨h, g₀, ⟨hc, hd, hq.2.2.1, hq.1, hq.2.2.2⟩, hs⟩

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

theorem Crit.clock_pos (C : Crit h g) {s : ℝ≥0} (hs : 0 < s) : 0 < g.clock s := by
  refine pos_iff_ne_zero.2 fun k => ?_
  obtain ⟨j, a, b, e, i1, i2⟩ := C.tour.pause 0 s hs (C.tour.clock.2.2.1.trans k.symm)
  obtain ⟨n, hn, T⟩ := C.tour.tours j a b e
  have h1 := T.still 0 ⟨i1, zero_le⟩
  rw [C.tour.clock.2.2.1] at h1
  have h2 := C.contact_mem hn
  rw [← h1, C.t_zero] at h2
  have h3 := C.fill_half hn.1 (C.ring_sub hn.1 h2)
  exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from h3)

namespace Smp
variable (S : Smp h d g)
include S

theorem pos_iff (s : ℝ≥0) : 0 < quantumClock 2 d g s ↔ 0 < s := by
  constructor
  · intro k
    refine pos_iff_ne_zero.2 fun e => ?_
    rw [e, P114.clock_zero] at k; exact lt_irrefl _ k
  · intro k
    refine lt_of_le_of_ne (S.nonneg s) fun e => ?_
    rw [← P114.clock_zero 2 d g, S.eq_iff, S.crit.tour.clock.2.2.1] at e
    exact (S.crit.clock_pos k).ne e

theorem complete_zero : completeAt 2 d g 0 = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  exact csInf_le (OrderBot.bddBelow _) (show ((0 : ℝ≥0) : ℝ) < quantumClock 2 d g ε from (S.pos_iff ε).2 hε)

theorem source : (cutReadout 2 (d, g)).exploration.geometry.trunk 0 = d.1.2 := by
  show parentTrace d g (completeAt 2 d g 0) = d.1.2
  rw [S.complete_zero, P112.trace_eq S.marks S.crit.gen.tame, S.crit.gen.full0]
  unfold P110.Mo
  have hm : P101.mid d.1.2 d.2 ≠ 0 := fun k => by
    have := P101.mid_norm d.1.2 d.2
    rw [k, norm_zero] at this; exact zero_ne_one this
  rw [mul_zero, zero_add, zero_add, mul_one, mul_div_cancel_right₀ _ hm]

end Smp

/-- **Q16, the source.** -/
theorem Q16_source_of (h1 : CriticalFK.S44.CritMap_exists) (h2 : CriticalFK.S44.Q13_trunk) (h3 : CriticalFK.S44.Q13_loops)
    (h4 : CriticalFK.S44.Q13_meet) (h5 : CriticalFK.S44.Q13_dense) (h6 : CriticalFK.S44.Q17_clock) : CriticalFK.S44.Q16_source := fun ρ hρ => by
  filter_upwards [ae_smp h1 h2 h3 h4 h5 h6 hρ] with p ⟨h, g₀, S, hs⟩
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_run hs
  rw [e]; exact S.source

end CriticalFK.P472
