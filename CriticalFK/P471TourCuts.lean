import CriticalFK.P471RegionMap
import CriticalFK.P471Tours

/-! Every recorded tour cuts off its filling at its terminal raw time. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

structure TourRegions (h : HField) : Prop where
  open_fill : ∀ n, Met h n → IsOpen (filling h n)
  connected : ∀ n, Met h n → IsPreconnected (filling h n)
  nonempty : ∀ n, Met h n → (filling h n).Nonempty
  compact : ∀ n, Met h n → IsCompact (closure (filling h n))
  inside : ∀ n, Met h n → closure (filling h n) ⊆ IGBlueprint.H
  apart : ∀ n m, Met h n → Met h m → n ≠ m →
    Disjoint (closure (filling h n)) (closure (filling h m))
  off : ∀ n, Met h n → ∀ u, trunkAt h u ∉ filling h n

theorem tourRegions_of {h : HField}
    (hsub : ∀ n, S10.CellIndex dWin (loopLayer h) n →
      closure (points (S10.cell dWin (loopLayer h) n)) ⊆ IGBlueprint.D)
    (hdis : ∀ n m, S10.CellIndex dWin (loopLayer h) n →
      S10.CellIndex dWin (loopLayer h) m → n ≠ m →
      Disjoint (closure (points (S10.cell dWin (loopLayer h) n)))
        (closure (points (S10.cell dWin (loopLayer h) m))))
    (hoff : ∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ u,
      trunkAt h u ∉ filling h n) : TourRegions h := by
  have hf := fun n (hn : Met h n) => filling_facts hn.1 (hsub n hn.1)
  refine ⟨fun n hn => (hf n hn).1, fun n hn => (hf n hn).2.1,
    fun n hn => (hf n hn).2.2.1, fun n hn => (hf n hn).2.2.2.1,
    fun n hn => (hf n hn).2.2.2.2.1, ?_, fun n hn => hoff n hn.1⟩
  intro n m hn hm hne
  rw [(hf n hn).2.2.2.2.2, (hf m hm).2.2.2.2.2]
  refine disjoint_left.2 ?_
  rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have e := toHalf_bij.injOn (hsub m hm.1 hy) (hsub n hn.1 hx) he
  exact disjoint_left.1 (hdis n m hn.1 hm.1 hne) hx (e ▸ hy)

variable {h : HField} {g : Geometry}

theorem same_loop_index (H : IsTour h g) {n i j : ℕ} {a b a' b' : ℝ≥0}
    (hn : Met h n) (hi : g.excursion i = some (a, b))
    (hj : g.excursion j = some (a', b')) (Ti : Tours h g n a b) (Tj : Tours h g n a' b') :
    i = j := by
  obtain ⟨k, -, hk⟩ := H.all n hn
  exact (hk i ⟨a, b, hi, Ti⟩).trans (hk j ⟨a', b', hj, Tj⟩).symm

theorem full_off_filling (H : IsTour h g) (R : TourRegions h)
    {n : ℕ} (hn : Met h n) (t : ℝ≥0) : g.full t ∉ filling h n := by
  by_cases ht : InTour g t
  · obtain ⟨j, a, b, hj, ht⟩ := ht
    obtain ⟨m, hm, T⟩ := H.tours j a b hj
    have hm' : g.full t ∈ ring h m := T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
    by_cases e : m = n
    · subst m
      exact fun hx => hm'.2 (by rwa [(R.open_fill n hn).interior_eq])
    · exact fun hx => disjoint_left.1 (R.apart m n hm hn e)
        (frontier_subset_closure hm') (subset_closure hx)
  · rw [(H.off t ht).1, H.trunk]
    exact R.off n hn _

theorem tour_away_past (H : IsTour h g) (R : TourRegions h)
    {j n : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b))
    (hn : Met h n) (T : Tours h g n a b) :
    Disjoint (g.full '' Ioo a b) (g.full '' Icc 0 a) := by
  refine disjoint_left.2 ?_
  rintro z ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
  have htr : g.full t ∈ ring h n := T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self ht)
  by_cases hst : InTour g s
  · obtain ⟨i, a', b', hi, hsi⟩ := hst
    obtain ⟨m, hm, T'⟩ := H.tours i a' b' hi
    have hsr : g.full s ∈ ring h m := T'.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hsi)
    have emn : m = n := by
      by_contra en
      exact disjoint_left.1 (R.apart m n hm hn en)
        (frontier_subset_closure hsr) (he ▸ frontier_subset_closure htr)
    subst m
    have eij := same_loop_index H hn hi hj T' T
    subst i
    have eab := Option.some.inj (hi.symm.trans hj)
    have ea : a' = a := congrArg Prod.fst eab
    exact (ea ▸ hsi.1).not_ge hs.2
  · have he' : trunkAt h (g.clock s) = g.full t := by
      rw [← H.trunk, ← (H.off s hst).1]
      exact he
    have hcontact : contact h n ≤ g.clock s := csInf_le (OrderBot.bddBelow _)
      (show trunkAt h (g.clock s) ∈ ring h n by rw [he']; exact htr)
    have hca : g.clock a = contact h n := T.still a ⟨le_rfl, T.lt.le⟩
    have hsame : g.clock s = g.clock a :=
      (H.clock.2.1 hs.2).antisymm (hca ▸ hcontact)
    have hsa : g.full s = g.full a := by
      rw [(H.off s hst).1, (H.off a (tour_endpoints H hj).2.1).1, hsame]
    have eat := T.once ⟨le_rfl, T.lt⟩ ⟨ht.1.le, ht.2⟩ (hsa.symm.trans he)
    exact ht.1.ne eat

theorem tour_raw_cut (H : IsTour h g) (R : TourRegions h)
    {d : MarkedD} (hd : P112.Marks d)
    {j : ℕ} {a b : ℝ≥0} (hj : g.excursion j = some (a, b)) :
    ∃ i ch, rawCut 2 d g i = some ch ∧ ch.time = b ∧ ch.positive = true := by
  obtain ⟨n, hn, T⟩ := H.tours j a b hj
  have hg := H.fine.gen
  have hdiff : DifferentiableOn ℂ (P114.Ma d) IGBlueprint.H :=
    fun z hz => (P114.ma_diff hd (le_of_lt hz)).differentiableWithinAt
  obtain ⟨hopen, -, hcl, hfr⟩ := image_region QuantumZipper.isOpen_H isOpen_ball
    hdiff (P114.ma_bij hd) (R.open_fill n hn) (R.compact n hn) (R.inside n hn)
  have htrace : parentTrace d g = P114.Ma d ∘ g.full := funext (P114.ma_trace hd hg.tame)
  apply raw_of_loop hd hg hopen
    ((R.connected n hn).image _ (hdiff.continuousOn.mono (subset_closure.trans (R.inside n hn))))
    ((R.nonempty n hn).image _) ?_ ?_ T.lt ?_ ?_ ?_ ⟨j, a, b, hj, rfl⟩
  · rw [hcl]
    exact image_subset_iff.2 fun z hz => (P114.ma_bij hd).mapsTo (R.inside n hn hz)
  · intro t
    rw [htrace]
    rintro ⟨z, hz, he⟩
    exact full_off_filling H R hn t
      ((P114.ma_inj hd (show 0 ≤ z.im from
        (R.inside n hn (subset_closure hz) : 0 < z.im).le) (H.full.2 t) he) ▸ hz)
  · rw [hfr]
    change P114.Ma d '' ring h n = _
    rw [← T.onto, image_image, htrace]
    rfl
  · have him (A : Set ℝ≥0) : parentTrace d g '' A = P114.Ma d '' (g.full '' A) := by
      rw [image_image, htrace]
      rfl
    rw [him, him]
    refine disjoint_left.2 ?_
    rintro z ⟨x, ⟨t, ht, rfl⟩, rfl⟩ ⟨y, ⟨s, hs, rfl⟩, he⟩
    have e := P114.ma_inj hd (H.full.2 s) (H.full.2 t) he
    exact disjoint_left.1 (tour_away_past H R hj hn T) ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
  · intro s hs t ht he
    apply T.once hs ht
    rw [htrace] at he
    exact P114.ma_inj hd (H.full.2 s) (H.full.2 t) he

#print axioms tour_raw_cut
end CriticalFK.P471
