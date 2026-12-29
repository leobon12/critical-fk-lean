import CriticalFK.P468TourOrder

/-! P730, part 2: the last capacity time at which the trunk is at a given place, and what the path visits before and after it. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P730
open S44 P468

/-- `u` is the last capacity time with trunk time `r`. -/
structure Last (g : S05.Geometry) (r u : ℝ≥0) : Prop where
  eq : g.clock u = r
  after : ∀ t, u < t → r < g.clock t

theorem exists_last {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g) (r : ℝ≥0) : ∃ u, Last g r u := by
  let A := {t | g.clock t = r}
  have hA : IsClosed A := isClosed_eq hg.clock.1 continuous_const
  have hn : A.Nonempty := tour_clock_onto hg r
  obtain ⟨T, hT⟩ := (hg.clock.2.2.2.eventually (eventually_gt_atTop r)).exists_forall_of_atTop
  have hb : BddAbove A := ⟨T, fun t ht => not_lt.1 fun h => (hT t h.le).ne' ht⟩
  have hm : sSup A ∈ A := hA.csSup_mem hn hb
  refine ⟨sSup A, hm, fun t ht => lt_of_le_of_ne ?_ fun h => ?_⟩
  · exact hm.symm.le.trans (hg.clock.2.1 ht.le)
  · exact (le_csSup hb h.symm).not_gt ht

theorem contact_le {ψ : HField} {n : ℕ} {c : ℝ≥0} (h : trunkAt ψ c ∈ ring ψ n) : contact ψ n ≤ c :=
  csInf_le ⟨0, fun _ _ => zero_le⟩ h

variable {ψ : HField} {g : S05.Geometry} {r u : ℝ≥0}

theorem Last.free (L : Last g r u) (hg : IsTour ψ g) : ¬ InTour g u := by
  rintro ⟨j, a, b, hj, ht⟩
  obtain ⟨n, -, hh⟩ := hg.tours j a b hj
  have h := L.after b ht.2
  rw [hh.still b ⟨hh.lt.le, le_rfl⟩, ← hh.still u ⟨ht.1.le, ht.2.le⟩, L.eq] at h
  exact lt_irrefl _ h

theorem Last.tip (L : Last g r u) (hg : IsTour ψ g) : g.full u = trunkAt ψ r := by
  rw [(hg.off u (L.free hg)).1, hg.trunk, L.eq]

/-- A loop which is met up to then is complete. -/
theorem Last.done (L : Last g r u) (hg : IsTour ψ g) {n : ℕ} (hn : Met ψ n) (hc : contact ψ n ≤ r) :
    ring ψ n ⊆ g.full '' Icc 0 u := by
  obtain ⟨j, ⟨a, b, -, hh⟩, -⟩ := hg.all n hn
  have hb : b ≤ u := not_lt.1 fun h => by
    have := L.after b h
    rw [hh.still b ⟨hh.lt.le, le_rfl⟩] at this
    exact this.not_ge hc
  rw [← hh.onto]
  exact image_mono fun t ht => ⟨zero_le, ht.2.trans hb⟩

theorem Last.past (L : Last g r u) (hg : IsTour ψ g) {t : ℝ≥0} (ht : t ≤ u) :
    (∃ c ≤ r, g.full t = trunkAt ψ c) ∨ ∃ n, Met ψ n ∧ contact ψ n ≤ r ∧ g.full t ∈ ring ψ n := by
  have hc : g.clock t ≤ r := L.eq ▸ hg.clock.2.1 ht
  by_cases hi : InTour g t
  · obtain ⟨j, a, b, hj, hi⟩ := hi
    obtain ⟨n, hn, hh⟩ := hg.tours j a b hj
    have hI : t ∈ Icc a b := ⟨hi.1.le, hi.2.le⟩
    exact Or.inr ⟨n, hn, hh.still t hI ▸ hc, hh.onto ▸ mem_image_of_mem _ hI⟩
  · exact Or.inl ⟨_, hc, by rw [(hg.off t hi).1, hg.trunk]⟩

theorem Last.future (L : Last g r u) (hg : IsTour ψ g) {t : ℝ≥0} (ht : u < t) :
    (∃ c, r < c ∧ g.full t = trunkAt ψ c) ∨ ∃ n, Met ψ n ∧ r < contact ψ n ∧ g.full t ∈ ring ψ n := by
  have hc := L.after t ht
  by_cases hi : InTour g t
  · obtain ⟨j, a, b, hj, hi⟩ := hi
    obtain ⟨n, hn, hh⟩ := hg.tours j a b hj
    have hI : t ∈ Icc a b := ⟨hi.1.le, hi.2.le⟩
    exact Or.inr ⟨n, hn, hh.still t hI ▸ hc, hh.onto ▸ mem_image_of_mem _ hI⟩
  · exact Or.inl ⟨_, hc, by rw [(hg.off t hi).1, hg.trunk]⟩

end CriticalFK.P730

#print axioms CriticalFK.P730.exists_last
#print axioms CriticalFK.P730.Last.future
