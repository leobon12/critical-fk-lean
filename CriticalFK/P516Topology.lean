import CriticalFK.I01StatementsRawBuffers
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P516
open S15 I01

/-- The selected extension really is the planar coordinate on its prescribed disk. -/
theorem planeExtension_eq (R : ℝ) (z : ℂ) (hz : ‖z‖ ≤ R) :
    planeExtension R (pt z) = z := by
  have hex : ∃ f : C(ST1.Sphere, ℂ), ∀ w : ℂ, ‖w‖ ≤ R → f (pt w) = w := by
    let K := Metric.closedBall (0 : ℂ) R
    let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let e : K → ST1.Sphere := fun w => pt w.val
    have he : Continuous e := OnePoint.continuous_coe.comp continuous_subtype_val
    have hi : Function.Injective e := fun a b h => Subtype.ext (OnePoint.coe_injective h)
    obtain ⟨f, hf⟩ := (⟨Subtype.val, continuous_subtype_val⟩ : C(K, ℂ)).exists_extension
      (he.isClosedEmbedding hi)
    refine ⟨f, fun w hw => ?_⟩
    exact congrArg (fun g : C(K, ℂ) => g ⟨w, by simpa [K] using hw⟩) hf
  unfold planeExtension
  rw [dite_eq_left hex]
  exact hex.choose_spec z hz

/-- A continuous scalar path contains a strict crossing between two levels. -/
theorem crossing_times (f : C(Time, ℝ)) {a b : Time} {u v : ℝ}
    (hab : a ≤ b) (ha : f a < u) (huv : u < v) (hb : v < f b) :
    ∃ s t : Time, a ≤ s ∧ s < t ∧ t ≤ b ∧ f s = u ∧ f t = v ∧
      ∀ r : Time, s < r → r < t → u < f r ∧ f r < v := by
  have hv : (Icc a b ∩ f ⁻¹' {v}).Nonempty := by
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hab f.continuous.continuousOn
      (show v ∈ Icc (f a) (f b) from ⟨(ha.trans huv).le, hb.le⟩)
    exact ⟨t, ht, he⟩
  obtain ⟨t, ht, hmin⟩ := ((isCompact_Icc : IsCompact (Icc a b)).inter_right
    (isClosed_singleton.preimage f.continuous)).exists_isLeast hv
  have htval : f t = v := ht.2
  have hu : (Icc a t ∩ f ⁻¹' {u}).Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht.1.1 f.continuous.continuousOn
      (show u ∈ Icc (f a) (f t) from ⟨ha.le, htval ▸ huv.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨s, hs, hmax⟩ := ((isCompact_Icc : IsCompact (Icc a t)).inter_right
    (isClosed_singleton.preimage f.continuous)).exists_isGreatest hu
  have hsval : f s = u := hs.2
  have hst : s < t := lt_of_le_of_ne hs.1.2 (by
    intro h; have := congrArg f h; rw [hsval, htval] at this; exact huv.ne this)
  refine ⟨s, t, hs.1.1, hst, ht.1.2, hsval, htval, fun r hsr hrt => ⟨?_, ?_⟩⟩
  · by_contra h
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc hrt.le f.continuous.continuousOn
      (show u ∈ Icc (f r) (f t) from ⟨not_lt.mp h, htval ▸ huv.le⟩)
    have := hmax ⟨⟨hs.1.1.trans (hsr.le.trans hq.1), hq.2⟩, he⟩
    exact (hsr.trans_le hq.1).not_ge this
  · by_contra h
    obtain ⟨q, hq, he⟩ := intermediate_value_Icc (hs.1.1.trans hsr.le)
      f.continuous.continuousOn
      (show v ∈ Icc (f a) (f r) from ⟨(ha.trans huv).le, not_lt.mp h⟩)
    have := hmin ⟨⟨hq.1, hq.2.trans (hrt.le.trans ht.1.2)⟩, he⟩
    exact (hq.2.trans_lt hrt).not_ge this

def subclock (s t : Time) (hst : s ≤ t) : C(Time, Time) where
  toFun r := ⟨(s : ℝ) + ((t : ℝ) - s) * r, by
    obtain ⟨hs0, hs1⟩ := s.property
    obtain ⟨ht0, ht1⟩ := t.property
    obtain ⟨hr0, hr1⟩ := r.property
    change (s : ℝ) ≤ t at hst
    constructor <;> nlinarith⟩
  continuous_toFun := (continuous_const.add
    (continuous_const.mul continuous_subtype_val)).subtype_mk _

theorem subclock_mono (s t : Time) (hst : s ≤ t) : Monotone (subclock s t hst) := by
  intro a b hab
  change (s : ℝ) + ((t : ℝ) - s) * a ≤ (s : ℝ) + ((t : ℝ) - s) * b
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (a : ℝ) ≤ b from hab)
    (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)))

@[simp] theorem subclock_zero (s t : Time) (hst : s ≤ t) :
    subclock s t hst ⟨0, by norm_num⟩ = s := by ext; simp [subclock]

@[simp] theorem subclock_one (s t : Time) (hst : s ≤ t) :
    subclock s t hst ⟨1, by norm_num⟩ = t := by ext; simp [subclock]

theorem subclock_interior (s t r : Time) (hst : s < t)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    s < subclock s t hst.le r ∧ subclock s t hst.le r < t := by
  change (s : ℝ) < t at hst
  change (s : ℝ) < (s : ℝ) + ((t : ℝ) - s) * r ∧
    (s : ℝ) + ((t : ℝ) - s) * r < t
  constructor <;> nlinarith

end CriticalFK.P516
