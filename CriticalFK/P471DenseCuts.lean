import CriticalFK.P471TourRaw
import CriticalFK.P471ClockOrder

/-! Dense contacts give infinitely many positive cuts just after a completed tour. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44 P230
variable {h : HField} {g : Geometry} {d : MarkedD}

theorem clock_after_tour (H : IsTour h g)
    {j : ℕ} {a b t : ℝ≥0} (hj : g.excursion j = some (a, b)) (ht : b < t) :
    g.clock b < g.clock t := by
  refine lt_of_le_of_ne (H.clock.2.1 ht.le) ?_
  intro he
  obtain ⟨n, hn, T⟩ := H.tours j a b hj
  have hab : g.clock a = g.clock b :=
    (T.still a ⟨le_rfl, T.lt.le⟩).trans (T.still b ⟨T.lt.le, le_rfl⟩).symm
  obtain ⟨i, c, e, hi, hca, hte⟩ := H.pause a t (T.lt.trans ht) (hab.trans he)
  exact (tour_endpoints H hj).2.2 ⟨i, c, e, hi, hca.trans_lt T.lt, ht.trans_le hte⟩

theorem cut_between_clocks (H : IsTour h g) (hcont : Continuous g.trunk)
    (hd : P112.Marks d)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v)
    {s t : ℝ≥0} (hst : g.clock s < g.clock t) :
    ∃ n ∈ posi d g, rawT d g n ∈ Ioo s t ∧ g.clock (rawT d g n) < g.clock t := by
  obtain ⟨n, hn, hc⟩ := hD _ _ hst
  obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := H.all n hn
  have hsa : s < a := by
    by_contra hsa
    have := H.clock.2.1 (not_lt.1 hsa)
    rw [T.still a ⟨le_rfl, T.lt.le⟩] at this
    exact hc.1.not_ge this
  have hbt : b < t := by
    by_contra hbt
    have := H.clock.2.1 (not_lt.1 hbt)
    rw [T.still b ⟨T.lt.le, le_rfl⟩] at this
    exact hc.2.not_ge this
  obtain ⟨i, ch, hi, he, hp⟩ := tour_raw_cut_of_trunk H hcont hd hj
  have ht' : rawT d g i = b := (raw_fields hi).2.1.symm.trans he
  refine ⟨i, ⟨ch, hi, hp⟩, ?_⟩
  rw [ht', T.still b ⟨T.lt.le, le_rfl⟩]
  exact ⟨⟨hsa.trans T.lt, hbt⟩, hc.2⟩

theorem late_of_dense (H : IsTour h g) (hcont : Continuous g.trunk) (hd : P112.Marks d)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v) :
    Late d g := by
  intro s
  obtain ⟨t, ht⟩ := (H.clock.2.2.2.eventually (eventually_gt_atTop (g.clock s))).exists
  obtain ⟨n, hn, htime, -⟩ := cut_between_clocks H hcont hd hD ht
  exact ⟨n, hn, htime.1⟩

theorem infinite_cuts_between_clocks (H : IsTour h g) (hcont : Continuous g.trunk)
    (hd : P112.Marks d)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v)
    {s t : ℝ≥0} (hst : g.clock s < g.clock t) :
    {n | n ∈ posi d g ∧ rawT d g n ∈ Icc s t}.Infinite := by
  intro hfin
  let A := {n | n ∈ posi d g ∧ rawT d g n ∈ Ioo s t ∧ g.clock (rawT d g n) < g.clock t}
  have hA : A.Finite := hfin.subset fun n hn => ⟨hn.1, Ioo_subset_Icc_self hn.2.1⟩
  have hne : A.Nonempty := cut_between_clocks H hcont hd hD hst
  obtain ⟨n, hn, hmax⟩ := Set.exists_max_image A (rawT d g) hA hne
  obtain ⟨m, hm, hmt, hmc⟩ := cut_between_clocks H hcont hd hD hn.2.2
  have hmA : m ∈ A := ⟨hm, ⟨hn.2.1.1.trans hmt.1, hmt.2⟩, hmc⟩
  exact hmt.1.not_ge (hmax m hmA)

theorem return_of_dense (H : IsTour h g) (hcont : Continuous g.trunk) (hd : P112.Marks d)
    (hD : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v)
    (hM : S07.MatchedJumps (S07.cutReadout 2 (d, g)))
    (hI : S07.IntrinsicClock (S07.branchPath (S07.cutReadout 2 (d, g))))
    {j : ℕ} {ch : PinchDisk S05.D} (hj : rawCut 2 d g j = some ch)
    (hp : ch.positive = true) :
    completeAt 2 d g (quantumClock 2 d g ch.time).toNNReal = ch.time := by
  have hL := late_of_dense H hcont hd hD
  have hK := dyadicKey_of hM hI hL
  have hp' : isPositiveBirth g ch.time := by
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hj
    exact of_decide_eq_true hp
  obtain ⟨i, a, b, hi, hb⟩ := hp'
  subst b
  apply complete_of_cuts hK hM hL
  intro t ht
  exact infinite_cuts_between_clocks H hcont hd hD (clock_after_tour H hi ht)

#print axioms return_of_dense
end CriticalFK.P471
