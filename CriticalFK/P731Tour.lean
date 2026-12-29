import CriticalFK.P468TourOrder

/-! The full path and the clock of the trunk: first visits, and rings already completed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P731
open S44 P468

/-- The first capacity time at which the trunk clock is `u` shows the trunk point. -/
theorem first_visit {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) (u : ℝ≥0) :
    ∃ t, g.clock t = u ∧ g.full t = trunkAt ψ u ∧ ∀ r, g.clock r = u → t ≤ r := by
  let A := {t | g.clock t = u}
  have hA : IsClosed A := isClosed_eq hg.clock.1 continuous_const
  have hb : BddBelow A := ⟨0, fun _ _ => zero_le⟩
  have hm : sInf A ∈ A := hA.csInf_mem (tour_clock_onto hg u) hb
  have hfree : ¬ InTour g (sInf A) := by
    rintro ⟨j, a, b, hj, ht⟩
    obtain ⟨n, _, hh⟩ := hg.tours j a b hj
    have ha : a ∈ A := by
      change g.clock a = u
      rw [hh.still a ⟨le_rfl, hh.lt.le⟩, ← hh.still (sInf A) ⟨ht.1.le, ht.2.le⟩]
      exact hm
    exact (csInf_le hb ha).not_gt ht.1
  refine ⟨sInf A, hm, ?_, fun r hr => csInf_le hb hr⟩
  rw [(hg.off _ hfree).1, hg.trunk]
  exact congrArg (trunkAt ψ) hm

/-- A point of a ring is not visited before the first contact of the trunk with this ring. -/
theorem contact_le_clock {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {n : ℕ} (hn : Met ψ n) {t : ℝ≥0} (ht : g.full t ∈ ring ψ n) :
    contact ψ n ≤ g.clock t := by
  by_cases hi : InTour g t
  · obtain ⟨j, a, b, hj, hab⟩ := hi
    obtain ⟨m, hm, hh⟩ := hg.tours j a b hj
    have hnm : n = m := by
      by_contra hne
      exact disjoint_left.1 (hd n m hn hm hne) ht
        (hh.onto ▸ mem_image_of_mem g.full ⟨hab.1.le, hab.2.le⟩)
    subst m
    exact (hh.still t ⟨hab.1.le, hab.2.le⟩).ge
  · rw [(hg.off _ hi).1, hg.trunk] at ht
    exact csInf_le ⟨0, fun _ _ => zero_le⟩ ht

/-- A ring with an earlier contact is complete. -/
theorem ring_done {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) {n : ℕ} (hn : Met ψ n)
    {T : ℝ≥0} (hT : contact ψ n < g.clock T) : ring ψ n ⊆ g.full '' Icc 0 T := by
  obtain ⟨j, ⟨a, b, -, hh⟩, -⟩ := hg.all n hn
  rw [← hh.onto]
  refine image_mono fun t ht => ⟨zero_le, ht.2.trans ?_⟩
  by_contra hlt
  have := hg.clock.2.1 (not_le.1 hlt).le
  rw [hh.still b ⟨hh.lt.le, le_rfl⟩] at this
  exact hT.not_ge this

/-- The trunk up to the present clock is in the past. -/
theorem trunk_done {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) {u T : ℝ≥0}
    (hu : u ≤ g.clock T) : trunkAt ψ u ∈ g.full '' Icc 0 T := by
  obtain ⟨t, h1, h2, h3⟩ := first_visit hg u
  refine ⟨t, ⟨zero_le, ?_⟩, h2⟩
  by_contra hlt
  exact hlt (h3 T (le_antisymm (h1 ▸ hg.clock.2.1 (not_le.1 hlt).le) hu))

end CriticalFK.P731
