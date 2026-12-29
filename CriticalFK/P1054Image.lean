import CriticalFK.P1054Loops
import CriticalFK.P1054Law
import CriticalFK.P941Order

/-! P1054, part 3: at even levels the disk around the mark is the inside of the first loop. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1054
open S49 ST3 P889

/-- The first loop `L` of the sample `p`, whose disk is `σ`; `v` is the vertex of the disk. -/
structure First (R : Reader) (p : MDuo) (s : Side) (σ : List ℕ) (v : S44.Node) (L : Loop) (hp : p.2 ∈ H) : Prop where
  hv : S44.cell s p.1 σ = some v
  mark : (content s σ p).2 ∈ H
  occ : ∃ i : Occurrence (P719.view R p).2, occurrenceLoop i = L
  simple : L.IsSimple
  rim : L.trace = P612.diskChart p.2 hp '' (v.chart '' frontier half)
  around : S08.surroundsZero L
  sub : L.trace ⊆ pt '' points pWin
  chart : Boundary (cellIncl s σ p) L
  loops : (∀ i : Occurrence (P719.view R p).2, pt 0 ∉ (occurrenceLoop i).trace) →
    LoopsThrough (cellIncl s σ p) (ring 0) (pt '' inside L) (P719.view R p).2 (P719.view R (content s σ p)).2

variable {R : Reader} {p : MDuo} {s : Side} {σ : List ℕ} {v : S44.Node} {L : Loop} {hp : p.2 ∈ H}

theorem exists_first (hS : Sample R p) (he : Even σ.length) (hAt : p ∈ At s σ) : ∃ v L, First R p s σ v L hS.good.1 := by
  obtain ⟨i₀, ⟨hp, v, hv, ht⟩, h2, h1, hB, hl⟩ := even_cell hS he hAt
  exact ⟨v, _, hv, (P1008.content_good hS.cells hAt).1, ⟨i₀, rfl⟩, (P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2).1.1 i₀, ht, h2, h1, hB, hl⟩

theorem pole_off {L : Loop} (h : L.trace ⊆ pt '' points pWin) : pole ∉ L.trace := fun hh => by
  obtain ⟨z, -, e⟩ := h hh
  exact OnePoint.coe_ne_infty z e

theorem sub_disc {L : Loop} (h : L.trace ⊆ pt '' points pWin) : L.trace ⊆ disc := h.trans (image_mono fun z hz => by
  rw [P615.points_ringWin] at hz; exact mem_ball_zero_iff.2 hz.2)

/-- The closed disk of the tree is the closed inside of the loop. -/
theorem First.image (F : First R p s σ v L hp) (hAt : p ∈ At s σ) :
    P612.diskChart p.2 hp '' (v.chart '' closure half) = loopInterior L ∪ L.trace := by
  have hzero : cellIncl s σ p 0 = 0 := (P1007.cellIncl_map s σ p hAt).zero
  have h0 : pt 0 ∈ loopInterior L := F.around
  have T := P612.twoSides_loop F.simple (pole_off F.sub)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [← P1105.rootChart_ball F.mark] at hq
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hq
    rcases (mem_closedBall_zero_iff.1 hu).lt_or_eq with h | h
    · left
      rw [← P1008.cellIncl_sphere hp F.mark F.hv (mem_image_of_mem pt (mem_ball_zero_iff.2 h))]
      by_cases h1 : u = 0
      · rw [h1, hzero]; exact h0
      · have h2 : cellIncl s σ p u ∈ inside L := F.chart.image ▸ mem_image_of_mem _ ⟨norm_pos_iff.2 h1, h⟩
        exact h2.1
    · right
      rw [F.rim, ← P1105.rootChart_edge F.mark]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 h))))
  · rintro z (hz | hz)
    · have hin : ∀ u : ℂ, ‖u‖ < 1 → pt (cellIncl s σ p u) ∈ P612.diskChart p.2 hp '' (v.chart '' closure half) := fun u hu => by
        have hu' : pt u ∈ disc := mem_image_of_mem pt (mem_ball_zero_iff.2 hu)
        rw [P1008.cellIncl_sphere hp F.mark F.hv hu']
        exact mem_image_of_mem _ (mem_image_of_mem _ (subset_closure ((P612.rootChart_mem_half F.mark _).2 hu')))
      induction z using OnePoint.rec with
      | infty => exact (hz (Or.inr (mem_connectedComponentIn (pole_off F.sub)))).elim
      | coe a =>
        by_cases ha : a = 0
        · subst ha
          have := hin 0 (by simp)
          rwa [hzero] at this
        · have h1 : a ∈ inside L := ⟨hz, ha⟩
          rw [← F.chart.image] at h1
          obtain ⟨u, hu, rfl⟩ := h1
          exact hin u hu.2
    · rw [F.rim] at hz
      exact image_mono (image_mono frontier_subset_closure) hz

/-- No loop of the view surrounds it. -/
theorem First.depth (F : First R p s σ v L hp) (hS : Sample R p) (hAt : p ∈ At s σ) : ((P719.view R p).2, L) ∈ aroundAt 0 := by
  refine ⟨F.around, ?_⟩
  show S49.depth _ L = ((0 : ℕ) : ℕ∞)
  rw [Nat.cast_zero, S49.depth, encard_eq_zero, eq_empty_iff_forall_notMem]
  rintro k ⟨h1, h2⟩
  have hy : DiskLoops (P719.view R p).2 := P1008.pull_geometry hS.good.1 hS.good.2.1 hS.good.2.2
  have hsub : (occurrenceLoop k).trace ⊆ pt '' points pWin := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := hy.2 k hz
    refine ⟨u, ?_, rfl⟩
    rw [P615.points_ringWin]
    refine ⟨norm_pos_iff.2 ?_, mem_ball_zero_iff.1 hu⟩
    rintro rfl
    exact h1 (Or.inl hz)
  obtain ⟨_, v', hv', j, hj⟩ := hS.cover s σ hAt k ⟨hy.1.1 k, hsub, h1⟩
  obtain rfl := Option.some.inj (F.hv.symm.trans hv')
  have hcl : (occurrenceLoop j).trace ⊆ closure half := by
    obtain ⟨b, hb⟩ := cell_loops hS.cuts hS.splits (fun i => ⟨hS.good.2.1.1 i, (hS.good.2.2 i).trans subset_closure⟩) F.hv
    exact (hb j).2.1
  have h3 : (occurrenceLoop k).trace ⊆ loopInterior L ∪ L.trace := by
    rw [hj, ← F.image hAt]; exact image_mono (image_mono hcl)
  obtain ⟨i, hi⟩ := F.occ
  have hne : i ≠ k := by
    rintro rfl
    rw [hi] at h2; exact P941.not_self L h2
  have hd := hy.1.2 _ _ hne
  rw [hi] at hd
  have h4 : (occurrenceLoop k).trace ⊆ loopInterior L := fun z hz => (h3 hz).resolve_right fun h => disjoint_left.1 hd h hz
  exact P941.not_self L (h2.trans (P613.inner_subset_of_trace_inside (hy.1.1 k) (pole_off hsub) h4))

theorem back_eq {w z : ℂ} (hw : w ∈ H) (hz : z ∈ H) : P615.rootBack w z = P1007.diskCoord w z := by
  have h1 := P603.w_ne hw
  have h2 : z - star w ≠ 0 := fun h => by
    have h3 : z.im = -w.im := by rw [sub_eq_zero.1 h]; simp
    have h4 : 0 < z.im := hz
    have h5 : 0 < w.im := hw
    linarith
  have h3 : star w - z ≠ 0 := fun h => h2 (by rw [← neg_sub, h, neg_zero])
  show star w * (w - z) / (w * (star w - z)) = star w / w * ((z - w) / (z - star w))
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h1 h2)]
  ring

/-- The root of the disk. -/
theorem First.root (F : First R p s σ v L hp) : localCoord v.chart 0 ∈ H ∧ v.chart (pt 0) = pt (localCoord v.chart 0) ∧
    P615.incl s σ p 1 = cellIncl s σ p 1 ∧ rootH p.2 (P615.incl s σ p 1) = localCoord v.chart 0 := by
  have h0 : pt 0 ∈ frontier half := by
    rw [← P611.edge_range]; exact ⟨((0 : ℝ) : OnePoint ℝ), congrArg pt Complex.ofReal_zero⟩
  have h1 : v.chart (pt 0) ∈ half := by
    have h2 : P612.diskChart p.2 hp (v.chart (pt 0)) ∈ disc :=
      sub_disc F.sub (F.rim ▸ mem_image_of_mem _ (mem_image_of_mem _ h0))
    rw [← P612.diskChart_half hp] at h2
    exact (P612.diskChart p.2 hp).injective.mem_set_image.1 h2
  obtain ⟨z, hz, e⟩ := h1
  have e' : localCoord v.chart 0 = z := by show value (v.chart (pt 0)) = z; rw [← e]; rfl
  rw [e']
  have e1 : P615.incl s σ p 1 = P1007.diskCoord p.2 z := by
    simp only [P615.incl, F.hv, Option.elim_some, rootH_one, e']
    exact back_eq hp hz
  refine ⟨hz, e.symm, ?_, ?_⟩
  · rw [e1]
    simp only [cellIncl, dite_eq_left hp, dite_eq_left F.mark, F.hv, Option.elim_some, P612.rootChart_one F.mark]
    rw [← e, P1007.diskChart_pt hp hz]; rfl
  · rw [e1]; exact P1007.rootH_diskCoord hp hz

/-- **First half of `EvenStep`.** -/
theorem First.hole (F : First R p s σ v L hp) (hS : Sample R p) (hN : Nice (P719.view R p)) (hAt : p ∈ At s σ) :
    ∃ O, P615.Hole 0 (P719.view R p) L (P615.incl s σ p 1) O (P719.view R (content s σ p)) := by
  have hr := F.root.2.2.1
  have hz : P615.incl s σ p 1 ∈ flat L.trace := by
    rw [hr, ← F.chart.edge]; exact mem_image_of_mem _ (by show ‖(1 : ℂ)‖ = 1; simp)
  obtain ⟨O, I, h⟩ := hN.1 L _ F.occ (F.depth hS hAt) hz
  obtain ⟨b, hb, hI, hl, -⟩ := h.2.2.inner
  have hc : RingChart 0 (inside L) (flat L.trace) (P615.incl s σ p 1) (cellIncl s σ p) := by rw [hr]; exact F.chart
  have he := P612.inner_chart_unique F.simple (pole_off F.sub) F.around hb hc
  have e : I = P719.view R (content s σ p) := by
    apply Prod.ext
    · rw [hI]
      refine Eq.trans ?_ (P1007.cellIncl_field s σ p hAt).symm
      apply S03S2.chg_congr'
      rw [P615.points_ringWin]
      exact he.mono subset_union_left
    · exact P612.loopsBy_unique (P612.atInfinity_injOn (hb.inj.mono subset_union_left)) hl
        (P612.loopsBy_congr (P612.atInfinity_eqOn (he.symm.mono subset_union_left)) (F.loops hN.2))
  exact ⟨O, e ▸ h⟩

end CriticalFK.P1054
#print axioms CriticalFK.P1054.First.hole
