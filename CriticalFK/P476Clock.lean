import CriticalFK.P149TrunkAvoidance
import CriticalFK.P114Match
import CriticalFK.P155Swap
import CriticalFK.S44Defs

/-! The inverse quantum clock skips the open tours. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P476
open S05

variable {h : Fld hWin} {g : Geometry} {d : MarkedD} {γ : ℝ}

theorem end_off (H : S44.IsTour h g) {n : ℕ} {a b : ℝ≥0}
    (he : g.excursion n = some (a,b)) : ¬ S44.InTour g b := by
  apply (H.zeroGap_iff b).1
  obtain ⟨k, -, hk⟩ := H.tours n a b he
  have hb := hk.gap b ⟨hk.lt.le, le_rfl⟩
  have hab : (0 : ℝ) ≤ b - a := sub_nonneg.2 hk.lt.le
  simpa [ZeroGap, min_eq_right hab] using hb.symm

theorem positive_off (H : S44.IsTour h g) {n : ℕ} {ch : PinchDisk S05.D}
    (hc : rawCut γ d g n = some ch) (hp : ch.positive = true) : ¬ S44.InTour g ch.time := by
  obtain ⟨-, rfl⟩ := P155.raw_time hc
  change decide (isPositiveBirth g _) = true at hp
  obtain ⟨j, a, b, he, et⟩ := of_decide_eq_true hp
  change ¬ S44.InTour g (birthTime d g (rationalPoint n)).toNNReal
  rw [et]
  exact end_off H he

theorem clock_in_tour (H : S44.IsTour h g) {j : ℕ} {a b s t : ℝ≥0}
    (he : g.excursion j = some (a,b)) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    quantumClock γ d g s = quantumClock γ d g t := by
  have eqc (ε : ℝ) : positiveCount (rawCut γ d g) 0 s ε = positiveCount (rawCut γ d g) 0 t ε := by
    unfold positiveCount
    congr 2
    ext n
    have iffTime (ch : PinchDisk S05.D) (hc : rawCut γ d g n = some ch) (hp : ch.positive = true) :
        ch.time ≤ s ↔ ch.time ≤ t := by
      have hoff := positive_off H hc hp
      constructor
      · intro hle
        by_contra hnle
        exact hoff ⟨j, a, b, he, ht.1.trans (lt_of_not_ge hnle), hle.trans_lt hs.2⟩
      · intro hle
        by_contra hnle
        exact hoff ⟨j, a, b, he, hs.1.trans (lt_of_not_ge hnle), hle.trans_lt ht.2⟩
    constructor
    · rintro ⟨ch, hc, hp, ⟨hlo, hle⟩, hper⟩
      exact ⟨ch, hc, hp, ⟨hlo, (iffTime ch hc hp).1 hle⟩, hper⟩
    · rintro ⟨ch, hc, hp, ⟨hlo, hle⟩, hper⟩
      exact ⟨ch, hc, hp, ⟨hlo, (iffTime ch hc hp).2 hle⟩, hper⟩
  unfold quantumClock recoveredClock
  congr 1
  funext k
  rw [eqc]

theorem complete_off (H : S44.IsTour h g) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < duration γ d g) : ¬ S44.InTour g (completeAt γ d g t) := by
  rintro ⟨j, a, b, he, hs⟩
  have hpos : 0 < completeAt γ d g t := (show 0 ≤ a from zero_le).trans_lt hs.1
  apply P149.inverse_not_locallyConstant (P114.clock_past ht) hpos
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  exact clock_in_tour H he hu hs

end CriticalFK.P476
