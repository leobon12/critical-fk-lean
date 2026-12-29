import CriticalFK.P1682Disc
import CriticalFK.P1678Final
import CriticalFK.P1630Plan

/-! P1682, plan for `P1630.Gap1` (no affine relation between the integers of a chart). Proved in `P1682Marks`, `P1682Elim`, `P1682Value`, `P1682Final`,
`P1682Disc`: the marks which cut rings leave a relation (at finite size, with `P1681.generic_ae`); one step of the elimination on the whole tree, for both sides;
every item has a limit, which reads the path and the source of its caller and things above; the caller which lies deepest is eliminated first; the
discrepancies vanish. A jump size is the sum of the sides after the jump minus the same before, so `P1645.PathGeneric` is enough for one path. The six pieces below
are independent of each other; they were tested on paper, not by a computation. -/
noncomputable section
open Set MeasureTheory Filter Topology CriticalFK.F07
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1682
open I01 P965 P1645

/-- One pair of fans (`P1682Gaps.FanOthers`): source and path at an address are free given length, paths and sources at finitely many addresses which are not
below it, on both sides. The other side is an independent factor of `S48.pairFanLaw` (`Measure.pi` over `Bool`), so one fan is enough. There extend the proof of
`P1678.node_free` (`known`, `ask_step`, `node_step`, `disk_step`, `Free.less`, `Free.image`): carry in `known` also the paths of all nodes which are not below
`a`. Nodes of smaller depth and all marks are in the condition of the last clause of `S48.IsFan`, which also makes nodes of one depth independent; the nodes of the
same depth as `a` are added by this independence, the deeper ones outside of the subtree of `a` one depth after the other (their kernel does not read the
subtree). Do not put target numbers of ancestors into the past: with them the statement is false. The size at `a` is measurable up to null sets by `P912.rankM`,
`P1679.sz_eq`. For the shape see `P1679.scaled_chain`. -/
def Gap1 : Prop := FanOthers

/-- The finite bound for maps with exactly n edges, for readings on BOTH sides (`P1682Gaps.TwoSides`). Follow `P1679.exact_bound`, where the whole other side is
the reservoir; here the reservoir is the disk of one caller `b` of length of the order of the scale (`Hole`), such that nothing at or below `b` is read. Given
the map outside of this disk, and the seeds, the readings are fixed (the children are ordered by their lengths, `P1160.capVal`, `P1645.step_lengths`) and
the disk is a critical disk of its length k (one-step branching `S48.FanBranch`, along the address of `b`); its volume takes a given value with
probability at most C/n, uniformly for k in the window (`P494.reservoir_limit` = `S09.ReservoirLocalLimit`, as in `P191.blue_side_bound`); and `P1161.size_probability`
bounds the probability of size n from below. ATTENTION: `P1160.Obs` contains the area of the cell; for a reading with areas on both sides the bound is false
(the areas have the sum n), so it is stated for `obs2` (paths and sources). The constant may depend on the addresses. -/
def Gap2 : Prop := TwoSides

/-- From one pair of fans to the limits of both kinds of extraction. Copy `P1679.lims_ac` and `P1679.chain_of` for `obs2` in place of `P1679.obs`: convergence of
`obs2` from `P1679.num_tendsto` (one address at a time); random size: the finite laws are equal, so the bound is trivial (`P1679.ext_of`); exact size: for
almost every sample there is a caller `b` below which nothing is read: a child number i of a root with i larger than all first letters of the addresses which are read, `A` included (all children have positive length, `P964.present`), and a window M,
so the sets `Hole M b` cover the sample space up to a null set, countably many; on each use `P1160.limit_null` with the constant of `TwoSides`. Then
`P1679.free_exists` (the pair of fans behind the free limit), `P1679.ac_marginal`, `P1679.ac_marginal_prod`, `P1679.perimeter_path`. The addresses `[]` and `[0]` are the
two roots (`P661.sideOf`). -/
def Gap3 : Prop := CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → FanOthers → TwoSides → BranchLaw

/-- Names of the coordinates (`P1682Gaps.Named`): every first coordinate of a chart is an item (sweep side, bridge number, ring slice, source of a birth, target
of a caller), different coordinates are different items. Bookkeeping with `SlotChartKey.schema`, `mosaicSchema`, `mosaicFirstValue`, `P1311.piece_at`, `P1311.ranked`
(which piece has a given rank), `readMosaicPiece`; bridge: `P1680.bridge_length`; ring: `P1682.face_length`, `P1682.Spot.ring_both`; `outerCount` is a difference of
floors in the right order by `MosaicPiece.Valid`. Mark keys: `c.key.marks = chartMarkKeys` from `Realized`; a key `(b, 0)` is the source of `b = poolBirth n`, which
is fresh (`P964.poolBirth_eq`, `P964.last_fresh`, `P1513.fresh_persist`), a key `(b, j+1)` the target of a caller `n` of a request; `n` can be fixed because there are
finitely many requests and birth and target number settle (`P964.chart_stable`). Different keys give different items since the key is a function of the item. -/
def Gap4 : Prop := Named

/-- Targets (`P1682Gaps.TargetPlace`): the index of the target of `n` in the rim of its birth is ± the first left length of `n`, plus multiples of rim and source of `n`, plus a
reading at the parent of `n`. If `n` is fresh, the original rim starts at the source (`I01.freshCaller`), so the index is the first left length plus 1. If not, `n` was cut off by a
bridge at a designated jump of its parent: a face child is fresh; the mosaic is complete, and a jump which is not designated lies in a piece whose cell contains the whole disk of `n`, against
`MosaicPiece.Apart` in `PiecesDisjoint` (`P872Owner`, `P874Trace`). Then the target slot is older than the pinch:
its place on the side of the parent is `length before - 1 - offset` as in `P965.Mark.born_left`, `born_right`; go up to the birth with `P1645.mark_seen`, `Seen.up`, `P1680.Parent.rim`
(use `Seen false`: no ring cut occurs between bridge children); reduction mod a rim is constant from some size on by `P1645.emod_fixed`. `birthMarkValue`, `targetPoolIndex`: `P964Pool`. -/
def Gap5 : Prop := TargetPlace

/-- Order of the cuts (`P1682Gaps.OwnFreeAe`): if in the side readings of one caller all equal values cancel except the starting ones, then all coefficients are 0.
Almost surely the values of one side at cuts at different times are different, not 0 and not the starting value (`P1645.PathGeneric` does not say this; use
`P1644.Set3`, `P1676.hit_none`, `P1676.rel_none`, and `value_ne`, `avoid_level` in the file `P1644Raw`, transferred with `P1644.exact_has`, `raw_has`), a jump moves one side only, and a mark is no jump time.
Take the item with a coefficient ≠ 0 which ends last. Two sweeps of a caller do not end at the same time and two requests with one jump are disjoint slices
(`MosaicPiece.Separate`; two bridges: `PiecesDisjoint`), so nothing cancels it: its coefficient is 0. For one ring take the slice which ends last: if it ends at a mark,
`markCoeff = 0` and `MarksSeparate` give 0; if at the end of the ring, the whole ring has this coefficient. The same for the central ring with `loopCoeff`.
At the end the starting values alone give `c left = d = c right`. -/
def Gap6 : Prop := OwnFreeAe

/-- **The assembly.** -/
theorem Gap1_plan (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) (h1 : CriticalFK.P1682.Gap1) (h2 : CriticalFK.P1682.Gap2)
    (h3 : CriticalFK.P1682.Gap3) (h4 : CriticalFK.P1682.Gap4) (h5 : CriticalFK.P1682.Gap5) (h6 : CriticalFK.P1682.Gap6) : CriticalFK.P1630.Gap1 := by
  intro Ω _ p hp c _ bound
  have pp := hp.prob
  have hE := extraction_of hp
  have hm := hp.limits
  have hM : LowMeasurable := P1675.Gap2_of
  have hB : BranchLaw := h3 hT hF h1 h2
  filter_upwards [spot_ae hT hF hp c.key.requests, elim_all hB (P1677.Gap4_of P1676.Gap3_of hM) hM hE hm c.key.requests, h4 Ω p hE hm c bound,
    h5 Ω p hE hm c.key.requests, h6 Ω p hE hm c.key.requests] with z a1 a2 a3 a4 a5 hz φ ψ k hφ
  have ha : eventuallyAdmissible p z.1 c.key.requests z.2 := hz.mono fun j hj => hj.2.1
  have S : Full p z.1 c.key.requests z.2 := ⟨a1 ha, a2, a4 ha, a5 ha⟩
  obtain ⟨it, hinj, hit⟩ := a3 hz
  have hP := S.spot.site.ready.base.scale
  -- the linear forms by coordinates
  have hlin : ∀ {N : ℕ} (φ : (Fin N → ℤ) →ₗ[ℤ] ℤ) (y : Fin N → ℤ), φ y = ∑ i, φ (Pi.single i 1) * y i := fun φ y => by
    conv_lhs => rw [← Finset.univ_sum_single y, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (Pi.single i (y i) : Fin _ → ℤ) = y i • Pi.single i 1 by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
  let l : List (ℤ × Item) := List.ofFn fun i => (φ (Pi.single i 1), it i)
  have hsum : ∀ j, (∀ i, P881.coordY p c z j i = (it i).num (p.finite j z.1) (p.scale j) c.key.requests z.2) →
      (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j z.1) (p.scale j) c.key.requests z.2 : ℝ) / p.scale j).sum = (φ (P881.coordY p c z j) : ℝ) / p.scale j := fun j hj => by
    rw [List.map_ofFn, List.sum_ofFn, hlin φ, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hj i]; push_cast; rfl
  have hev : ∀ᶠ j in atTop, ∀ i, P881.coordY p c z j i = (it i).num (p.finite j z.1) (p.scale j) c.key.requests z.2 := eventually_all.2 fun i => (hit i).2
  -- the rest is of smaller order
  have hrest : Tendsto (fun j => ((ψ (P881.coordE p c z j) + k : ℤ) : ℝ) / p.scale j) atTop (𝓝 0) := by
    have q1 : Tendsto (fun j => ∑ i, (ψ (Pi.single i 1) : ℝ) * ((P881.coordE p c z j i : ℝ) / p.scale j)) atTop (𝓝 (∑ i, (ψ (Pi.single i 1) : ℝ) * 0)) :=
      tendsto_finsetSum _ fun i _ => (disc_lim S.spot i).const_mul _
    have q2 := q1.add (tendsto_const_nhds (x := (k : ℝ)).div_atTop hP)
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at q2
    refine q2.congr fun j => ?_
    rw [hlin ψ]; push_cast
    rw [add_div, Finset.sum_div]
    simp only [mul_div_assoc]
  by_contra hno
  have hfr : ∃ᶠ j in atTop, φ (P881.coordY p c z j) + ψ (P881.coordE p c z j) + k = 0 := (not_eventually.1 hno).mono fun j hj => not_not.1 hj
  -- the whole form has a limit
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun j => (l.map fun q => (q.1 : ℝ) * (q.2.num (p.finite j z.1) (p.scale j) c.key.requests z.2 : ℝ) / p.scale j).sum) atTop (𝓝 L) := by
    refine form_lim S fun q hq => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact (hit i).1
  have hL0 : L = 0 := by
    have q1 := hL.add hrest
    rw [add_zero] at q1
    refine tendsto_nhds_unique_of_frequently_eq q1 tendsto_const_nhds ((hfr.and_eventually hev).mono fun j ⟨q2, q3⟩ => ?_)
    rw [hsum j q3, ← add_div, ← Int.cast_add, ← add_assoc, q2]; simp
  subst hL0
  have hnd : (l.map Prod.snd).Nodup := by
    rw [List.map_ofFn]; exact List.nodup_ofFn.2 hinj
  have hall := all_zero S hnd (fun q hq => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq; exact (hit i).1) hL
  refine hφ (LinearMap.ext fun y => ?_)
  rw [hlin φ]
  simp only [LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [show φ (Pi.single i 1) = 0 from hall _ (List.mem_ofFn.2 ⟨i, rfl⟩), zero_mul]

end CriticalFK.P1682
#print axioms CriticalFK.P1682.Gap1_plan
