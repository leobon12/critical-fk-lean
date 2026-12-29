import CriticalFK.P468TourRange

/-! A tour starts at the first contact and has no earlier point on its open arc. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S44

def DisjointRings (ψ : HField) : Prop :=
  ∀ n m, Met ψ n → Met ψ m → n ≠ m → Disjoint (ring ψ n) (ring ψ m)

theorem tour_intersect {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {i j n m : ℕ} {a b c d t : ℝ≥0}
    (hi : g.excursion i = some (a, b)) (hj : g.excursion j = some (c, d))
    (hn : Met ψ n) (hm : Met ψ m) (ha : Tours ψ g n a b) (hc : Tours ψ g m c d)
    (hta : t ∈ Icc a b) (htc : t ∈ Icc c d) : i = j ∧ a = c ∧ b = d := by
  have hnm : n = m := by
    by_contra hne
    exact disjoint_left.1 (hd n m hn hm hne)
      (ha.onto ▸ mem_image_of_mem g.full hta) (hc.onto ▸ mem_image_of_mem g.full htc)
  subst m
  have hij := (hg.all n hn).unique ⟨a, b, hi, ha⟩ ⟨c, d, hj, hc⟩
  have hab := Prod.mk.inj (Option.some.inj ((hij ▸ hi).symm.trans hj))
  exact ⟨hij, hab.1, hab.2⟩

theorem tour_start_free {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {j n : ℕ} {a b : ℝ≥0}
    (hj : g.excursion j = some (a, b)) (hn : Met ψ n) (hh : Tours ψ g n a b) :
    ¬ InTour g a := by
  rintro ⟨i, c, d, hi, ht⟩
  obtain ⟨m, hm, hi'⟩ := hg.tours i c d hi
  have he := tour_intersect hg hd hj hi hn hm hh hi' ⟨le_rfl, hh.lt.le⟩ ⟨ht.1.le, ht.2.le⟩
  exact ht.1.ne he.2.1.symm

theorem tour_start {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {j n : ℕ} {a b : ℝ≥0}
    (hj : g.excursion j = some (a, b)) (hn : Met ψ n) (hh : Tours ψ g n a b) :
    g.full a = trunkAt ψ (contact ψ n) := by
  rw [(hg.off a (tour_start_free hg hd hj hn hh)).1, hg.trunk,
    hh.still a ⟨le_rfl, hh.lt.le⟩]

theorem clock_before_tour {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {j n : ℕ} {a b u : ℝ≥0}
    (hj : g.excursion j = some (a, b)) (hn : Met ψ n) (hh : Tours ψ g n a b)
    (hu : u < a) : g.clock u < contact ψ n := by
  have he := hh.still a ⟨le_rfl, hh.lt.le⟩
  have hle : g.clock u ≤ contact ψ n := he ▸ hg.clock.2.1 hu.le
  refine lt_of_le_of_ne hle ?_
  intro hu'
  obtain ⟨i, c, d, hi, hc, hd'⟩ := hg.pause u a hu (hu'.trans he.symm)
  obtain ⟨m, hm, hh'⟩ := hg.tours i c d hi
  have e := tour_intersect hg hd hj hi hn hm hh hh' ⟨le_rfl, hh.lt.le⟩ ⟨hc.trans hu.le, hd'⟩
  exact hu.not_ge (e.2.1.symm ▸ hc)

theorem tour_no_earlier_ring {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {j n : ℕ} {a b u : ℝ≥0}
    (hj : g.excursion j = some (a, b)) (hn : Met ψ n) (hh : Tours ψ g n a b)
    (hu : u < a) : g.full u ∉ ring ψ n := by
  intro hr
  by_cases ht : InTour g u
  · obtain ⟨i, c, d, hi, ht⟩ := ht
    obtain ⟨m, hm, hi'⟩ := hg.tours i c d hi
    have hnm : n = m := by
      by_contra hne
      exact disjoint_left.1 (hd n m hn hm hne) hr
        (hi'.onto ▸ mem_image_of_mem g.full ⟨ht.1.le, ht.2.le⟩)
    subst m
    have hij := (hg.all n hn).unique ⟨a, b, hj, hh⟩ ⟨c, d, hi, hi'⟩
    have hac := (Prod.mk.inj (Option.some.inj ((hij ▸ hj).symm.trans hi))).1
    exact hu.not_ge (hac.symm ▸ ht.1.le)
  · rw [(hg.off _ ht).1, hg.trunk] at hr
    have hc : contact ψ n ≤ g.clock u := csInf_le ⟨0, fun _ _ => zero_le⟩ hr
    exact (clock_before_tour hg hd hj hn hh hu).not_ge hc

theorem tour_past_disjoint {ψ : HField} {g : S05.Geometry} (hg : IsTour ψ g)
    (hd : DisjointRings ψ) {j n : ℕ} {a b : ℝ≥0}
    (hj : g.excursion j = some (a, b)) (hn : Met ψ n) (hh : Tours ψ g n a b) :
    Disjoint (g.full '' Ioo a b) (g.full '' Icc 0 a) := by
  apply disjoint_left.2
  rintro z ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
  rcases hu.2.eq_or_lt with rfl | hua
  · have hta := hh.once ⟨le_rfl, hh.lt⟩ ⟨ht.1.le, ht.2⟩ he
    exact ht.1.ne hta
  · exact tour_no_earlier_ring hg hd hj hn hh hua
      (he.symm ▸ (hh.onto ▸ mem_image_of_mem g.full ⟨ht.1.le, ht.2.le⟩))

end CriticalFK.P468

#print axioms CriticalFK.P468.tour_past_disjoint
