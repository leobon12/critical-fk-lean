import CriticalFK.P472Real
import CriticalFK.P212Stay
import CriticalFK.P149TrunkAvoidance

/-! P472, part 10: **every loop is one recorded positive cut**, at the end of its tour, and its region is the filling. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 S44
open P114 (Ma)

/-! ### The chart of the half-plane -/

theorem toHalf_spec {w : ℂ} (hw : ‖w‖ < 1) : 0 < (toHalf w).im ∧ 1 - w ≠ 0 := by
  have h1 : 1 - w ≠ 0 := fun h => by rw [← sub_eq_zero.1 h] at hw; simp at hw
  refine ⟨?_, h1⟩
  have e : toHalf w = 2 * S04.uncayley w := by unfold toHalf S04.uncayley; ring
  rw [e]
  have h2 : 0 < (S04.uncayley w).im := P88.conf_uncayley.maps (P88.mem_disk.2 hw)
  simpa using h2

theorem toHalf_inj' : InjOn toHalf IGBlueprint.D := fun w hw w' hw' e => by
  have h1 := (toHalf_spec (mem_ball_zero_iff.1 hw)).2
  have h2 := (toHalf_spec (mem_ball_zero_iff.1 hw')).2
  unfold toHalf at e
  field_simp at e
  linear_combination e / 2

theorem toHalf_diff' : DifferentiableOn ℂ toHalf IGBlueprint.D := fun w hw => by
  have h1 := (toHalf_spec (mem_ball_zero_iff.1 hw)).2
  unfold toHalf
  exact (((differentiableAt_const _).mul ((differentiableAt_const _).add differentiableAt_id)).div
    ((differentiableAt_const _).sub differentiableAt_id) h1).differentiableWithinAt

theorem half_closure {A : Set ℂ} (hA : closure A ⊆ IGBlueprint.D) : closure (toHalf '' A) = toHalf '' closure A := by
  have hb : Bornology.IsBounded A := Metric.isBounded_ball.subset (subset_closure.trans hA)
  have hc : IsCompact (closure A) := hb.isCompact_closure
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hc.image_of_continuousOn (toHalf_diff'.continuousOn.mono hA)).isClosed) ?_
  exact (toHalf_diff'.continuousOn.mono hA).image_closure

variable {h : HField} {g : Geometry} {d : S05.MarkedD}

namespace Crit
variable (C : Crit h g)
include C

theorem fine : P100.Fine2 g := C.tour.fine
theorem gen : P106.Gen g := C.fine.gen
theorem fair : P100.Fair g := C.fine.fair

theorem index {n : ℕ} (hn : Met h n) : S10.CellIndex dWin (loopLayer h) n := hn.1

theorem fill_open {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : IsOpen (filling h n) :=
  QuantumZipper.CA.isOpen_image_of_injOn Metric.isOpen_ball toHalf_diff' toHalf_inj' (S10.cell dWin (loopLayer h) n).isOpen
    (subset_closure.trans (C.cell n hn).2.2)

theorem fill_conn {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : IsConnected (filling h n) :=
  (C.valid.2.2.1 n hn).image _ (toHalf_diff'.continuousOn.mono (subset_closure.trans (C.cell n hn).2.2))

theorem fill_closure {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    closure (filling h n) = toHalf '' closure (points (S10.cell dWin (loopLayer h) n)) := half_closure (C.cell n hn).2.2

theorem fill_half {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : closure (filling h n) ⊆ QuantumZipper.H := by
  rw [C.fill_closure hn]
  rintro _ ⟨w, hw, rfl⟩
  exact (toHalf_spec (mem_ball_zero_iff.1 ((C.cell n hn).2.2 hw))).1

theorem fill_compact {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : IsCompact (closure (filling h n)) := by
  rw [C.fill_closure hn]
  have hA := (C.cell n hn).2.2
  exact ((Metric.isBounded_ball.subset (subset_closure.trans hA)).isCompact_closure).image_of_continuousOn (toHalf_diff'.continuousOn.mono hA)

theorem fill_apart {n m : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) (hm : S10.CellIndex dWin (loopLayer h) m) (hnm : n ≠ m) :
    Disjoint (closure (filling h n)) (closure (filling h m)) := by
  rw [C.fill_closure hn, C.fill_closure hm]
  exact (C.apart n m hn hm hnm).image toHalf_inj' (C.cell n hn).2.2 (C.cell m hm).2.2

theorem ring_eq {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : ring h n = closure (filling h n) \ filling h n :=
  (C.fill_open hn).frontier_eq

theorem ring_sub {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : ring h n ⊆ closure (filling h n) := by
  rw [C.ring_eq hn]; exact sdiff_subset

theorem ring_apart {n m : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) (hm : S10.CellIndex dWin (loopLayer h) m) {z : ℂ}
    (h1 : z ∈ ring h n) (h2 : z ∈ ring h m) : n = m := by
  by_contra k
  exact disjoint_left.1 (C.fill_apart hn hm k) (C.ring_sub hn h1) (C.ring_sub hm h2)

/-- The path does not enter a filling. -/
theorem full_off {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) (u : ℝ≥0) : g.full u ∉ filling h n := by
  by_cases hu : InTour g u
  · obtain ⟨j, a, b, he, hab⟩ := hu
    obtain ⟨m, hm, T⟩ := C.tour.tours j a b he
    have h1 : g.full u ∈ ring h m := T.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)
    intro h2
    by_cases hnm : n = m
    · subst hnm; rw [C.ring_eq hn] at h1; exact h1.2 h2
    · exact disjoint_left.1 (C.fill_apart hn hm.1 hnm) (subset_closure h2) (C.ring_sub hm.1 h1)
  · rw [(C.tour.off u hu).1, C.tour.trunk]; exact C.off n hn _

theorem contact_mem {n : ℕ} (hn : Met h n) : trunkAt h (contact h n) ∈ ring h n := by
  have hc : IsClosed {u | trunkAt h u ∈ ring h n} := isClosed_frontier.preimage C.t_cont
  exact hc.csInf_mem hn.2 (OrderBot.bddBelow _)

/-- Contacts at one trunk time are contacts with one loop. -/
theorem contact_inj {n m : ℕ} (hn : Met h n) (hm : Met h m) (e : contact h n = contact h m) : n = m :=
  C.ring_apart hn.1 hm.1 (C.contact_mem hn) (e ▸ C.contact_mem hm)

/-- One excursion for each loop. -/
theorem index_eq {n j k : ℕ} {a b a' b' : ℝ≥0} (hn : Met h n) (e1 : g.excursion j = some (a, b)) (t1 : Tours h g n a b)
    (e2 : g.excursion k = some (a', b')) (t2 : Tours h g n a' b') : j = k ∧ a = a' ∧ b = b' := by
  obtain ⟨i, -, hi⟩ := C.tour.all n hn
  have h1 := hi j ⟨a, b, e1, t1⟩
  have h2 := hi k ⟨a', b', e2, t2⟩
  obtain rfl : j = k := h1.trans h2.symm
  have := Option.some.inj (e1.symm.trans e2)
  exact ⟨rfl, congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **The loop is new**: before the tour the path is not on it. -/
theorem fresh {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) {r : ℝ≥0} (hr : r < a) :
    g.full r ∉ ring h n := by
  intro hin
  by_cases hu : InTour g r
  · obtain ⟨k, a', b', he, hab⟩ := hu
    obtain ⟨m, hm, T'⟩ := C.tour.tours k a' b' he
    have h1 : g.full r ∈ ring h m := T'.onto ▸ mem_image_of_mem _ (Ioo_subset_Icc_self hab)
    obtain rfl := C.ring_apart hn.1 hm.1 hin h1
    obtain ⟨-, e1, -⟩ := C.index_eq hn e T he T'
    exact absurd (e1 ▸ hr) (not_lt.2 hab.1.le)
  · rw [(C.tour.off r hu).1, C.tour.trunk] at hin
    have h1 : contact h n ≤ g.clock r := csInf_le (OrderBot.bddBelow _) hin
    have h2 : g.clock r ≤ g.clock a := C.tour.clock.2.1 hr.le
    have h3 := T.still a ⟨le_rfl, T.lt.le⟩
    obtain ⟨k, a', b', he, i1, i2⟩ := C.tour.pause r a hr (le_antisymm h2 (h3 ▸ h1))
    obtain ⟨m, hm, T'⟩ := C.tour.tours k a' b' he
    have h4 := T'.still a ⟨i1.trans hr.le, i2⟩
    obtain rfl := C.contact_inj hn hm (h3.symm.trans h4)
    obtain ⟨-, e1, -⟩ := C.index_eq hn e T he T'
    exact absurd (e1 ▸ hr) (not_lt.2 i1)

theorem fresh_in {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) {r u : ℝ≥0} (hr : r < u)
    (hu : u ∈ Ico a b) : g.full r ≠ g.full u := by
  intro k
  rcases lt_or_ge r a with hra | hra
  · exact C.fresh hn e T hra (k ▸ T.onto ▸ mem_image_of_mem _ (Ico_subset_Icc_self hu))
  · exact absurd (T.once ⟨hra, hr.trans hu.2⟩ hu k) hr.ne

/-! ### The region of a loop -/

/-- The filling in the disk. -/
theorem region_open (hd : P112.Marks d) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : IsOpen (Ma d '' filling h n) :=
  QuantumZipper.CA.isOpen_image_of_injOn QuantumZipper.isOpen_H (fun z hz => (P114.ma_diff hd (le_of_lt hz)).differentiableWithinAt)
    (P114.ma_bij hd).injOn (C.fill_open hn) (subset_closure.trans (C.fill_half hn))

theorem region_conn (hd : P112.Marks d) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) : IsConnected (Ma d '' filling h n) :=
  (C.fill_conn hn).image _ fun z hz => (P114.ma_diff hd (le_of_lt (C.fill_half hn (subset_closure hz)))).continuousAt.continuousWithinAt

theorem region_closure (hd : P112.Marks d) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) :
    closure (Ma d '' filling h n) = Ma d '' closure (filling h n) := by
  have hc : ContinuousOn (Ma d) (closure (filling h n)) := fun z hz =>
    (P114.ma_diff hd (le_of_lt (C.fill_half hn hz))).continuousAt.continuousWithinAt
  exact Subset.antisymm (closure_minimal (image_mono subset_closure) ((C.fill_compact hn).image_of_continuousOn hc).isClosed) hc.image_closure

theorem region_off (hd : P112.Marks d) {n : ℕ} (hn : S10.CellIndex dWin (loopLayer h) n) (s : ℝ≥0) :
    Ma d '' filling h n ⊆ complementAt d g s := by
  rw [P114.compl_ma hd C.gen.tame]
  refine image_mono fun z hz => ⟨C.fill_half hn (subset_closure hz), ?_⟩
  rintro ⟨u, -, rfl⟩
  exact C.full_off hn u hz

/-- Before the end of the tour the filling is in the remaining domain. -/
theorem region_before (hd : P112.Marks d) {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) {s : ℝ≥0}
    (hs : s < b) : Ma d '' filling h n ⊆ targetComponent d g s := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hs T.lt)
  have hsu := (le_max_left _ _).trans_lt hu1
  have hau := (le_max_right _ _).trans_lt hu1
  have hr : g.full u ∈ ring h n := T.onto ▸ mem_image_of_mem _ ⟨hau.le, hu2.le⟩
  set P := Ma d (g.full u) with hP
  have hP1 : P ∈ complementAt d g s := by
    rw [P114.compl_ma hd C.gen.tame]
    refine mem_image_of_mem _ ⟨C.fill_half hn.1 (C.ring_sub hn.1 hr), ?_⟩
    rintro ⟨r, hrs, er⟩
    exact C.fresh_in hn e T (hrs.2.trans_lt hsu) ⟨hau.le, hu2⟩ er
  have hP2 : P ∈ closure (Ma d '' filling h n) := by
    rw [C.region_closure hd hn.1]; exact mem_image_of_mem _ (C.ring_sub hn.1 hr)
  have hc : IsConnected (insert P (Ma d '' filling h n)) := (C.region_conn hd hn.1).subset_closure (subset_insert _ _)
    (insert_subset hP2 subset_closure)
  have hsub : insert P (Ma d '' filling h n) ⊆ complementAt d g s := insert_subset hP1 (C.region_off hd hn.1 s)
  have hW : IsComp (complementAt d g s) (connectedComponentIn (complementAt d g s) P) := ⟨P, hP1, rfl⟩
  have hK : IsClosed (parentTrace d g '' Icc 0 s) := (isCompact_Icc.image (P103.parentTrace_continuous d C.gen.tame)).isClosed
  have hWo := P112.comp_open hK hW
  have h1 : P ∈ closure (targetComponent d g s) := by
    rw [hP, ← P114.ma_trace hd C.gen.tame]; exact P212.trace_stay hd C.gen hsu.le
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h1 _ hWo (mem_connectedComponentIn hP1)
  have hTW := P112.comp_eq hW (P112.target_spec hd C.gen.tame s).1 hw1 hw2
  rw [← hTW]
  exact (subset_insert _ _).trans (hc.isPreconnected.subset_connectedComponentIn (mem_insert _ _) hsub)

/-- At the end the filling is a component. -/
theorem region_comp (hd : P112.Marks d) {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (_ : g.excursion j = some (a, b)) (T : Tours h g n a b) {q : ℂ}
    (hq : q ∈ Ma d '' filling h n) : connectedComponentIn (complementAt d g b) q = Ma d '' filling h n := by
  refine Subset.antisymm ?_ ((C.region_conn hd hn.1).isPreconnected.subset_connectedComponentIn hq (C.region_off hd hn.1 b))
  have h1 : Disjoint (connectedComponentIn (complementAt d g b) q) (frontier (Ma d '' filling h n)) := by
    rw [disjoint_left]
    intro z hz hf
    have hz1 := connectedComponentIn_subset _ _ hz
    rw [(C.region_open hd hn.1).frontier_eq, C.region_closure hd hn.1] at hf
    obtain ⟨⟨w, hw, rfl⟩, hw2⟩ := hf
    have h2 : w ∈ ring h n := by rw [C.ring_eq hn.1]; exact ⟨hw, fun k => hw2 (mem_image_of_mem _ k)⟩
    rw [← T.onto] at h2
    obtain ⟨r, hr, rfl⟩ := h2
    exact hz1.2 ⟨r, ⟨zero_le, hr.2⟩, P114.ma_trace hd C.gen.tame r⟩
  refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset (C.region_open hd hn.1)
    ⟨q, mem_connectedComponentIn (C.region_off hd hn.1 b hq), hq⟩ ?_
  rintro z ⟨hz1, hz2⟩
  by_contra k
  exact disjoint_left.1 h1 hz2 (by rw [(C.region_open hd hn.1).frontier_eq]; exact ⟨hz1, k⟩)

/-- **The filling is cut off at the end of the tour.** -/
theorem born (hd : P112.Marks d) {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) {q : ℂ}
    (hq : q ∈ Ma d '' filling h n) : birthTime d g q = b ∧ bornRegion d g q = Ma d '' filling h n ∧ P100.Cuts d g q := by
  have hcomp := C.region_comp hd hn e T hq
  have hne : Ma d '' filling h n ≠ targetComponent d g b := by
    intro k
    obtain ⟨-, ε, hε, hr⟩ := P112.target_spec hd C.gen.tame b
    rw [← k] at hr
    have h1 : d.2 ∈ closure (Ma d '' filling h n) := by
      have h2 : Tendsto (fun r : ℝ => (r : ℂ) * d.2) (𝓝[<] 1) (𝓝 (((1 : ℝ) : ℂ) * d.2)) :=
        ((Complex.continuous_ofReal.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
      rw [Complex.ofReal_one, one_mul] at h2
      refine mem_closure_of_tendsto h2 ?_
      filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - ε) < 1 from max_lt one_pos (by linarith))] with r hr' using hr r hr'
    rw [C.region_closure hd hn.1] at h1
    obtain ⟨w, hw, ew⟩ := h1
    have := (P114.ma_bij hd).mapsTo (C.fill_half hn.1 hw)
    rw [ew] at this
    have h3 : ‖d.2‖ = 1 := hd.2.1
    rw [mem_ball_zero_iff, h3] at this
    exact lt_irrefl _ this
  have hoff : q ∉ targetComponent d g b := by
    intro k
    refine hne ?_
    rw [← hcomp]
    exact P112.comp_eq ⟨q, C.region_off hd hn.1 b hq, rfl⟩ (P112.target_spec hd C.gen.tame b).1
      (mem_connectedComponentIn (C.region_off hd hn.1 b hq)) k
  have h1 : birthTime d g q = b := by
    refine le_antisymm (iInf_le_of_le ⟨b, hoff⟩ le_rfl) (le_iInf fun s => ?_)
    by_contra k
    exact s.2 (C.region_before hd hn e T (ENNReal.coe_lt_coe.1 (not_le.1 k)) hq)
  have h2 : bornRegion d g q = Ma d '' filling h n := by unfold bornRegion; rw [h1, ENNReal.toNNReal_coe, hcomp]
  refine ⟨h1, h2, ?_, by rw [h1]; exact ENNReal.coe_lt_top, h2 ▸ hq, by rw [h1, h2, ENNReal.toNNReal_coe]; exact hne⟩
  exact (C.region_off hd hn.1 b hq).1

/-- **Every loop is a recorded positive cut.** -/
theorem loop_raw (γ : ℝ) (hd : P112.Marks d) {n j : ℕ} {a b : ℝ≥0} (hn : Met h n) (e : g.excursion j = some (a, b)) (T : Tours h g n a b) :
    ∃ m x, rawCut γ d g m = some x ∧ x.time = b ∧ x.positive = true ∧ bornRegion d g (rationalPoint m) = Ma d '' filling h n := by
  obtain ⟨q, hq⟩ := (C.region_conn hd hn.1).nonempty
  obtain ⟨h1, h2, h3⟩ := C.born hd hn e T hq
  have h4 := h3.raw hd C.fair γ
  have h5 := h3.probe hd C.fair
  rw [h2] at h5
  set m := firstProbe (bornRegion d g q) with hm
  obtain ⟨k1, k2, -⟩ := C.born hd hn e T (q := rationalPoint m) (by rw [hm, h2]; exact h5)
  refine ⟨m, _, h4, ?_, ?_, k2⟩
  · show (birthTime d g (rationalPoint m)).toNNReal = b
    rw [k1, ENNReal.toNNReal_coe]
  · show decide (isPositiveBirth g (birthTime d g (rationalPoint m)).toNNReal) = true
    rw [k1, ENNReal.toNNReal_coe]
    exact decide_eq_true ⟨j, a, b, e, rfl⟩

omit C in
/-- A recorded positive cut comes at the end of an excursion. -/
theorem raw_end {γ : ℝ} {m : ℕ} {x : PinchDisk S05.D} (hx : rawCut γ d g m = some x) (hp : x.positive = true) :
    ∃ j a, g.excursion j = some (a, x.time) := by
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  obtain ⟨j, a, b, he, et⟩ := of_decide_eq_true (show decide (isPositiveBirth g _) = true from hp)
  exact ⟨j, a, by rw [he]; exact congrArg (fun t => some (a, t)) et.symm⟩

end Crit
end CriticalFK.P472
