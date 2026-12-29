import CriticalFK.P474Prefixes
import CriticalFK.S44Bridge

/-! Positive births are endpoints of the open tour intervals, independently of
the enumeration and of the parametrization. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

def EndpointRegular (g : S05.Geometry) : Prop :=
  ∀ j a b, g.excursion j = some (a, b) →
    a < b ∧ ¬ S44.InTour g a ∧ ¬ S44.InTour g b

theorem tour_endpoints {h : HField} {g : S05.Geometry} (H : S44.IsTour h g) :
    EndpointRegular g := by
  intro j a b hj
  obtain ⟨n, _, hn⟩ := H.tours j a b hj
  refine ⟨hn.lt, (H.zeroGap_iff a).1 ?_, (H.zeroGap_iff b).1 ?_⟩
  · have ha := hn.gap a ⟨le_rfl, hn.lt.le⟩
    have hab : 0 ≤ (b : ℝ) - a := sub_nonneg.2 hn.lt.le
    simpa only [S05.ZeroGap, sub_eq_zero, sub_self, min_eq_left hab, Real.sqrt_zero, mul_zero, sub_zero]
      using ha.symm
  · have hb := hn.gap b ⟨hn.lt.le, le_rfl⟩
    have hab : 0 ≤ (b : ℝ) - a := sub_nonneg.2 hn.lt.le
    simpa only [S05.ZeroGap, sub_eq_zero, sub_self, min_eq_right hab, Real.sqrt_zero, mul_zero, sub_zero]
      using hb.symm

theorem positiveBirth_iff {g : S05.Geometry} (hg : EndpointRegular g) (s : ℝ≥0) :
    S05.isPositiveBirth g s ↔
      ¬ S44.InTour g s ∧ ∃ a < s, ∀ r ∈ Ioo a s, S44.InTour g r := by
  constructor
  · rintro ⟨j, a, b, hj, he⟩
    subst s
    exact ⟨(hg j a b hj).2.2, a, (hg j a b hj).1,
      fun r hr => ⟨j, a, b, hj, hr⟩⟩
  · rintro ⟨hs, a, ha, hp⟩
    obtain ⟨r, har, hrs⟩ := exists_between ha
    obtain ⟨j, b, d, hj, hbr, hrd⟩ := hp r ⟨har, hrs⟩
    have hds : d ≤ s := le_of_not_gt fun hsd =>
      hs ⟨j, b, d, hj, hbr.trans hrs, hsd⟩
    have hsd : s ≤ d := le_of_not_gt fun hds =>
      (hg j b d hj).2.2 (hp d ⟨har.trans hrd, hds⟩)
    exact ⟨j, b, d, hj, le_antisymm hsd hds⟩

theorem positiveBirth_prefix {g h : S05.Geometry} {s : ℝ≥0}
    {φ : ℝ≥0 → ℝ≥0}
    (hg : EndpointRegular g) (hh : EndpointRegular h)
    (hc : ContinuousOn φ (Icc 0 s)) (hm : StrictMonoOn φ (Icc 0 s))
    (h0 : φ 0 = 0) (hT : ∀ r ≤ s, S44.InTour g r ↔ S44.InTour h (φ r))
    {b : ℝ≥0} (hb : b ≤ s) :
    S05.isPositiveBirth g b ↔ S05.isPositiveBirth h (φ b) := by
  rw [positiveBirth_iff hg, positiveBirth_iff hh]
  constructor
  · rintro ⟨hn, a, hab, hp⟩
    have ha : a ≤ s := hab.le.trans hb
    refine ⟨fun ht => hn ((hT b hb).2 ht), φ a,
      hm ⟨zero_le, ha⟩ ⟨zero_le, hb⟩ hab, ?_⟩
    intro u hu
    have huI : u ∈ φ '' Icc 0 b := by
      rw [prefix_image hc hm h0 hb]
      exact ⟨zero_le, hu.2.le⟩
    obtain ⟨r, hr, rfl⟩ := huI
    have hrS : r ≤ s := hr.2.trans hb
    apply (hT r hrS).1
    exact hp r ⟨(hm.lt_iff_lt ⟨zero_le, ha⟩ ⟨hr.1, hrS⟩).1 hu.1,
      (hm.lt_iff_lt ⟨hr.1, hrS⟩ ⟨zero_le, hb⟩).1 hu.2⟩
  · rintro ⟨hn, u, hub, hp⟩
    have huI : u ∈ φ '' Icc 0 b := by
      rw [prefix_image hc hm h0 hb]
      exact ⟨zero_le, hub.le⟩
    obtain ⟨a, ha, rfl⟩ := huI
    have haS : a ≤ s := ha.2.trans hb
    have hab : a < b := (hm.lt_iff_lt ⟨ha.1, haS⟩ ⟨zero_le, hb⟩).1 hub
    refine ⟨fun ht => hn ((hT b hb).1 ht), a, hab, ?_⟩
    intro r hr
    have hrS : r ≤ s := hr.2.le.trans hb
    apply (hT r hrS).2
    exact hp (φ r) ⟨hm ⟨ha.1, haS⟩ ⟨zero_le, hrS⟩ hr.1,
      hm ⟨zero_le, hrS⟩ ⟨zero_le, hb⟩ hr.2⟩

end CriticalFK.P474
