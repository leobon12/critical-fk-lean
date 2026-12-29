import CriticalFK.P650Geometry
import CriticalFK.P472Small
import CriticalFK.P472Source
import CriticalFK.P158Exact

/-! P1722, on one good sample: the pieces are disjoint, no image of a label lies in a piece, and finitely many pieces are large. The trace never
enters a region which it has cut off; the regions are components off the whole trace, a curve with an end, so they shrink (`P472.Crit.regions_small`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1722
open P650
open S05 (rawCut rationalPoint bornRegion parentTrace pinchChild PinchDisk)
open S07 (cutReadout branchPath cutIndex jumpEnumeration MatchedJumps)
open P156 (lj)
open P158 (lj_ne)

variable {h : HField} {d : S05.MarkedD} {g : S05.Geometry}

/-- **The trace never enters a region which it has cut off.** -/
theorem trace_off (C : P472.Crit h g) (hd : P112.Marks d) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) (t : ℝ≥0) :
    parentTrace d g t ∉ bornRegion d g (rationalPoint n) := fun ht => by
  refine (P112.comp_sub (C.region_whole hd hx) ht).2 ?_
  rw [C.path_range hd]; exact Or.inl ⟨t, rfl⟩

/-- A child of the branch: its region, its chart, its boundary loop. -/
theorem child_facts (S : P472.Smp h d g) {n : ℕ} {c : PinchDisk S05.D} (hc : (cutReadout 2 (d, g)).exploration.offspring n = some c) :
    (∃ x, rawCut 2 d g n = some x) ∧ P112.Cht (bornRegion d g (rationalPoint n)) c.chart ∧
      ∀ q, c.image q ∈ c.chart '' Metric.sphere 0 1 := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d g n).map (pinchChild 2 d g) = some c from hc)
  obtain ⟨-, hn, -, -, hch⟩ := P149.rawCut_component_data hx
  obtain ⟨-, -, i3, -⟩ := P112.pinch_run S.marks S.crit.gen.tame S.crit.gen.full0 hx
  have hCh := P114.comp_cht S.marks S.crit.gen.tame S.crit.gen.full0 (P149.bornRegion_component hn)
  refine ⟨⟨x, hx⟩, ?_, fun q => ⟨_, mem_sphere_zero_iff_norm.2 (P91.label_mem _ i3 _), rfl⟩⟩
  show P112.Cht _ x.chart
  rw [hch]; exact hCh

/-- The piece of a label is the child with the index `cutIndex`. -/
theorem pc_cut {w : Smp} {n : ℕ} {c : PinchDisk S05.D} (hc : pc w n = some c) :
    lj n (branchPath (br w)) ≠ 0 ∧ ∃ m, cutIndex (br w) n = some m ∧ (br w).exploration.offspring m = some c := by
  unfold pc at hc
  rcases hj : jumpEnumeration (path w) n with _ | j
  · rw [hj] at hc; exact absurd hc (by simp)
  · rw [hj] at hc
    have hc' : S07.jumpComponent (br w) j.1 j.2 = some c := hc
    refine ⟨(lj_ne _ _).2 ⟨j, hj⟩, ?_⟩
    unfold S07.jumpComponent at hc'
    split_ifs at hc' with hx
    refine ⟨Nat.find hx, ?_, hc'⟩
    unfold cutIndex
    rw [show jumpEnumeration (branchPath (br w)) n = some j from hj]
    exact dite_eq_left hx

/-- Every child is the piece of a label. -/
theorem pc_onto {w : Smp} (hM : MatchedJumps (br w)) {m : ℕ} {c : PinchDisk S05.D} (hc : (br w).exploration.offspring m = some c) :
    ∃ n, pc w n = some c := by
  obtain ⟨k, hk, hi⟩ := P158.child_label hM hc
  obtain ⟨j, hj⟩ := (lj_ne _ _).1 hk
  refine ⟨k, ?_⟩
  unfold cutIndex at hi
  rw [hj] at hi
  dsimp only at hi
  split_ifs at hi with hx
  have e : Nat.find hx = m := Option.some.inj hi
  unfold pc
  rw [show jumpEnumeration (path w) k = some j from hj]
  show S07.jumpComponent (br w) j.1 j.2 = some c
  unfold S07.jumpComponent
  rw [dite_eq_left hx, ← hc, ← e]

/-- The automorphism does not change the open piece. -/
theorem cht_ball {w : Smp} {n : ℕ} {c : PinchDisk S05.D} (hc : pc w n = some c) :
    cht w n '' Metric.ball 0 1 = c.chart '' Metric.ball 0 1 := by
  have e : cht w n = c.chart ∘ P157.mv (P650.unit c, dsk w n) := by unfold cht; rw [hc]
  have h := (P157.mv_onto (P650.unit c, dsk w n)).2.image_eq
  rw [P189.points_disk] at h
  rw [e, image_comp, h]

theorem cht_closed {w : Smp} {n : ℕ} {c : PinchDisk S05.D} (hc : pc w n = some c) :
    cht w n '' Metric.closedBall 0 1 ⊆ c.chart '' Metric.closedBall 0 1 := by
  have e : cht w n = c.chart ∘ P157.mv (P650.unit c, dsk w n) := by unfold cht; rw [hc]
  rw [e, image_comp]
  exact image_mono (P157.mv_closed _).image_subset

/-- **The first three clauses of `Placed`** on a good sample. -/
theorem placed_three {w : Smp} (S : P472.Smp h d g) (e : br w = cutReadout 2 (d, g)) :
    (∀ n m, n ≠ m → (pc w n).isSome → (pc w m).isSome → Disjoint (cht w n '' Metric.ball 0 1) (cht w m '' Metric.ball 0 1)) ∧
    (∀ n, (pc w n).isSome → ∀ u : S07.Occurrence (path w), S07.occurrenceImage (br w) u ∉ cht w n '' Metric.ball 0 1) ∧
    ∀ ε > 0, {n | (pc w n).isSome ∧ ε ≤ Metric.diam (cht w n '' Metric.closedBall 0 1)}.Finite := by
  have hM : MatchedJumps (br w) := e ▸ S.matched
  -- a piece and its region
  have key : ∀ n c, pc w n = some c → ∃ m, lj n (branchPath (br w)) ≠ 0 ∧ cutIndex (br w) n = some m ∧
      (∃ x, rawCut 2 d g m = some x) ∧ P112.Cht (bornRegion d g (rationalPoint m)) c.chart ∧
      cht w n '' Metric.ball 0 1 = bornRegion d g (rationalPoint m) := by
    intro n c hc
    obtain ⟨h1, m, h2, h3⟩ := pc_cut hc
    rw [e] at h3
    obtain ⟨h4, h5, -⟩ := child_facts S h3
    exact ⟨m, h1, h2, h4, h5, (cht_ball hc).trans h5.bij.image_eq⟩
  -- the boundary of a child is off all pieces
  have bd : ∀ m c, (br w).exploration.offspring m = some c → ∀ q, ∀ m', (∃ x, rawCut 2 d g m' = some x) →
      c.image q ∉ bornRegion d g (rationalPoint m') := by
    intro m c hc q m' ⟨y, hy⟩ hq
    rw [e] at hc
    obtain ⟨⟨x, hx⟩, hC, him⟩ := child_facts S hc
    have h1 := him q
    rw [P475.cht_circle hC] at h1
    have ho : IsOpen (bornRegion d g (rationalPoint m')) :=
      (S.crit.region_whole S.marks hy) |> P112.comp_open (isCompact_range (S.crit.path S.marks).continuous).isClosed
    by_cases hmm : m = m'
    · subst hmm
      rw [ho.frontier_eq] at h1; exact h1.2 hq
    · exact disjoint_left.1 ((P149.rawCut_regions_disjoint hy hx (Ne.symm hmm)).closure_right ho) hq (frontier_subset_closure h1)
  refine ⟨fun n m hnm hn hm => ?_, fun n hn u hu => ?_, fun ε hε => ?_⟩
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨i, a1, a2, ⟨x, a3⟩, -, a5⟩ := key n c hc
    obtain ⟨j, b1, b2, ⟨y, b3⟩, -, b5⟩ := key m c' hc'
    rw [a5, b5]
    refine P149.rawCut_regions_disjoint a3 b3 fun hij => hnm ?_
    subst hij
    exact P158.label_inj hM a1 b1 a2 b2
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨i, -, -, ⟨x, a3⟩, -, a5⟩ := key n c hc
    rw [a5] at hu
    have hsub : bornRegion d g (rationalPoint i) ⊆ IGBlueprint.D := fun z hz => (P112.comp_sub (S.crit.region_whole S.marks a3) hz).1
    have circ : ∀ z : ℂ, ‖z‖ = 1 → z ∉ bornRegion d g (rationalPoint i) := fun z hz k => by
      have := mem_ball_zero_iff.1 (hsub k)
      rw [hz] at this; exact lt_irrefl _ this
    have tr : ∀ t, (br w).exploration.geometry.trunk t ∉ bornRegion d g (rationalPoint i) := fun t => by
      rw [e]; exact trace_off S.crit S.marks a3 _
    have pt : ∀ a q, (br w).parent.point a q ∉ bornRegion d g (rationalPoint i) := fun a q => by
      rw [e]; exact circ _ (P91.label_mem _ S.marks.2.1 _)
    have tg : (br w).parent.chart (br w).parent.target ∉ bornRegion d g (rationalPoint i) := by
      rw [e]; exact circ _ S.marks.2.1
    unfold S07.occurrenceImage at hu
    dsimp only at hu
    split_ifs at hu with k1 k2 k3
    · exact pt _ _ hu
    · exact tg hu
    · split at hu
      · exact tr _ hu
      · rename_i c' hc'
        unfold S07.jumpComponent at hc'
        split_ifs at hc' with hx
        exact bd _ c' hc' _ i ⟨x, a3⟩ hu
    · exact tr _ hu
  · have hf := S.crit.regions_small S.marks (half_pos hε)
    let F : ℕ → ℕ := fun n => (cutIndex (br w) n).getD 0
    refine Set.Finite.of_finite_image (f := F) (hf.subset ?_) ?_
    · rintro _ ⟨n, ⟨hn, hd⟩, rfl⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨i, -, a2, a3, a4, -⟩ := key n c hc
      have hF : F n = i := by simp only [F, a2, Option.getD_some]
      rw [hF]
      refine ⟨a3, ?_⟩
      by_contra! k
      have h1 : cht w n '' Metric.closedBall 0 1 ⊆ closure (bornRegion d g (rationalPoint i)) := (cht_closed hc).trans a4.img.subset
      have h2 : Metric.diam (cht w n '' Metric.closedBall 0 1) ≤ ε / 2 := by
        refine Metric.diam_le_of_forall_dist_le (half_pos hε).le fun z hz y hy => ?_
        have h0 : (z, y) ∈ closure (bornRegion d g (rationalPoint i) ×ˢ bornRegion d g (rationalPoint i)) := by
          rw [closure_prod_eq]; exact ⟨h1 hz, h1 hy⟩
        exact closure_minimal (t := {p : ℂ × ℂ | dist p.1 p.2 ≤ ε / 2}) (fun p hp => k p.1 hp.1 p.2 hp.2)
          (isClosed_le continuous_dist continuous_const) h0
      linarith
    · rintro n ⟨hn, -⟩ m ⟨hm, -⟩ hnm
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨i, a1, a2, -⟩ := key n c hc
      obtain ⟨j, b1, b2, -⟩ := key m c' hc'
      have hij : i = j := by simpa only [F, a2, b2, Option.getD_some] using hnm
      subst hij
      exact P158.label_inj hM a1 b1 a2 b2

/-- **Full area**, from the area of the regions of the children. -/
theorem placed_rest {w : Smp} (hM : MatchedJumps (br w)) {U : ℕ → Set ℂ} (hU : P158.Cuts (br w) U)
    (h0 : P158.am w.1.1 (P158.Wh (br w) U)ᶜ = 0) :
    (w.1.1.1.2.1 : Measure ℂ) (Metric.ball 0 1 \ ⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1) = 0 := by
  have hs : (Metric.ball 0 1 \ ⋃ n ∈ {n | (pc w n).isSome}, cht w n '' Metric.ball 0 1) ⊆ (P158.Wh (br w) U)ᶜ := ?_
  · exact measure_mono_null hs h0
  intro z hz hW
  refine hz.2 ?_
  obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hW
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (show ((br w).exploration.offspring m).isSome from hm)
  obtain ⟨n, hn⟩ := pc_onto hM hc
  refine mem_iUnion₂.2 ⟨n, show (pc w n).isSome by rw [hn]; rfl, ?_⟩
  rw [cht_ball hn, ← P158.dball, (hU.1 m c hc).1.2.image_eq]
  exact hzm

end CriticalFK.P1722
