import CriticalFK.P471Prefix
import CriticalFK.S44Bridge

/-! The open tour intervals are determined by the common geometric prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

theorem tour_endpoints {h : HField} {g : Geometry} (H : IsTour h g)
    {j : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) :
    a < b ∧ ¬ InTour g a ∧ ¬ InTour g b := by
  obtain ⟨n, -, hn⟩ := H.tours j a b hj
  refine ⟨hn.lt, (H.zeroGap_iff a).1 ?_, (H.zeroGap_iff b).1 ?_⟩
  · have he := hn.gap a ⟨le_rfl, hn.lt.le⟩
    have hab : (0 : ℝ) ≤ b - a := sub_nonneg.2 (show (a : ℝ) ≤ b from hn.lt.le)
    simpa [S05.ZeroGap, min_eq_left hab] using he.symm
  · have he := hn.gap b ⟨hn.lt.le, le_rfl⟩
    have hab : (0 : ℝ) ≤ b - a := sub_nonneg.2 (show (a : ℝ) ≤ b from hn.lt.le)
    simpa [S05.ZeroGap, min_eq_right hab] using he.symm

/-- The part of the tour geometry needed for the recovered clock is Borel. -/
structure Toured (g : Geometry) : Prop where
  fair : P100.Fair g
  endpoints : ∀ j a b, g.excursion j = some (a, b) →
    a < b ∧ ¬ InTour g a ∧ ¬ InTour g b

theorem toured_of_isTour {h : HField} {g : Geometry} (H : IsTour h g) : Toured g :=
  ⟨H.fine.fair, fun _ _ _ hj => tour_endpoints H hj⟩

/-- An interval of tour times bounded by free times is one recorded excursion. -/
theorem excursion_of_interval {g : Geometry} (H : Toured g)
    {a b : ℝ≥0} (hab : a < b) (ha : ¬ InTour g a) (hb : ¬ InTour g b)
    (hi : ∀ t ∈ Ioo a b, InTour g t) :
    ∃ j, g.excursion j = some (a, b) := by
  obtain ⟨t, hat, htb⟩ := exists_between hab
  obtain ⟨j, c, e, hj, hct, hte⟩ := hi t ⟨hat, htb⟩
  obtain ⟨hce, hc, he⟩ := H.endpoints _ _ _ hj
  have hac : a ≤ c := le_of_not_gt fun hca => ha ⟨j, c, e, hj, hca, hat.trans hte⟩
  have heb : e ≤ b := le_of_not_gt fun hbe => hb ⟨j, c, e, hj, hct.trans htb, hbe⟩
  have hca : c ≤ a := le_of_not_gt fun hac' => hc (hi c ⟨hac', hct.trans htb⟩)
  have hbe : b ≤ e := le_of_not_gt fun heb' => he (hi e ⟨hat.trans hte, heb'⟩)
  exact ⟨j, by simpa only [hca.antisymm hac, heb.antisymm hbe] using hj⟩

/-- A common prefix carries complete tour intervals to complete tour intervals. -/
theorem excursion_along_prefix {g g' : Geometry}
    (H : Toured g) (H' : Toured g') {φ : ℝ≥0 → ℝ≥0} {S : ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (he : ∀ r ≤ S, InTour g r ↔ InTour g' (φ r))
    {j : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) (hb : b ≤ S) :
    ∃ k, g'.excursion k = some (φ a, φ b) := by
  obtain ⟨hab, ha, hb'⟩ := H.endpoints _ _ _ hj
  have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc zero_le hb
  apply excursion_of_interval H' (hm (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)
  · exact fun h => ha ((he a (hab.le.trans hb)).2 h)
  · exact fun h => hb' ((he b hb).2 h)
  · intro t ht
    have ht' : t ∈ φ '' Ioo a b := by
      rw [(hc.mono hsub).image_Ioo_of_strictMonoOn hab.le (hm.mono hsub)]
      exact ht
    obtain ⟨r, hr, rfl⟩ := ht'
    exact (he r (hr.2.le.trans hb)).1 ⟨j, a, b, hj, hr⟩

theorem positive_along_prefix {g g' : Geometry}
    (H : Toured g) (H' : Toured g') {φ : ℝ≥0 → ℝ≥0} {S : ℝ≥0}
    (hc : ContinuousOn φ (Icc 0 S)) (hm : StrictMonoOn φ (Icc 0 S))
    (he : ∀ r ≤ S, InTour g r ↔ InTour g' (φ r))
    {r : ℝ≥0} (hr : r ≤ S) (hp : isPositiveBirth g r) :
    isPositiveBirth g' (φ r) := by
  obtain ⟨j, a, b, hj, hb⟩ := hp
  subst b
  obtain ⟨k, hk⟩ := excursion_along_prefix H H' hc hm he hj hr
  exact ⟨k, φ a, φ r, hk, rfl⟩

#print axioms positive_along_prefix
end CriticalFK.P471
