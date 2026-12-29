import CriticalFK.P464Reg
import CriticalFK.P202Fibre

/-! P464, part 2: the layer of the exploration is right continuous at each time without a loop: each label is constant for a short time
(`ev_label`), and so is the mean at each point (`ev_mean`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P464
open S05 S44
open S07 (geometricMarks CompletedPositive)

variable {c : ℝ} {x y : ℂ} {g : Geometry} {T t : ℝ≥0}

/-- What is not yet explored. -/
def Off (x y : ℂ) (g : Geometry) (t : ℝ≥0) : Set ℂ := IGBlueprint.D \ parentTrace (geometricMarks x y) g '' Icc 0 t

def Cmp (x y : ℂ) (g : Geometry) (t : ℝ≥0) (z : ℂ) : Set ℂ := connectedComponentIn (Off x y g t) z

/-- `CompletedSide`, for a set. -/
def Side (x y : ℂ) (g : Geometry) (t : ℝ≥0) (S : Set ℂ) (i : Bool) : Prop :=
  ∃ j a b, g.excursion j = some (a, b) ∧ b ≤ t ∧ frontier S = parentTrace (geometricMarks x y) g '' Icc a b ∧
    i = decide (g.driver ((a + b) / 2) - g.force ((a + b) / 2) < 0)

theorem side_iff {U : Window} {i : Bool} : CompletedSide x y g t U i ↔ Side x y g t (points U) i := Iff.rfl

theorem isOpen_D : IsOpen IGBlueprint.D := Metric.isOpen_ball
theorem D_frontier {z : ℂ} (hz : z ∈ IGBlueprint.D) : z ∉ frontier IGBlueprint.D := fun h => by
  rw [frontier, isOpen_D.interior_eq] at h; exact h.2 hz

theorem points_disk : points dWin = IGBlueprint.D := Lib.N27_1Fin.points_win isOpen_D

theorem off_eq (hf : Continuous (parentTrace (geometricMarks x y) g)) (A : S10.Layer)
    (hA : A.trace = closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 t)) :
    points dWin \ A.trace = Off x y g t := by
  have h1 : IsClosed (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 t) :=
    isClosed_frontier.union (isCompact_Icc.image hf).isClosed
  rw [hA, h1.closure_eq, points_disk]
  ext z
  exact and_congr_right fun hz => not_congr ⟨fun h => h.resolve_left (D_frontier hz), Or.inr⟩

theorem rev_trace : (revealedLayer c x y g t).trace =
    closure (frontier IGBlueprint.D ∪ parentTrace (geometricMarks x y) g '' Icc 0 t) := rfl

section
variable (R : Reg (geometricMarks x y) g)
include R

theorem off_open (t : ℝ≥0) : IsOpen (Off x y g t) := isOpen_D.sdiff (isCompact_Icc.image R.cont).isClosed

omit R in
theorem off_anti {s t : ℝ≥0} (h : s ≤ t) : Off x y g t ⊆ Off x y g s := fun _ hz =>
  ⟨hz.1, fun k => hz.2 (image_mono (Icc_subset_Icc_right h) k)⟩

omit R in
theorem cmp_anti {s t : ℝ≥0} (h : s ≤ t) (z : ℂ) : Cmp x y g t z ⊆ Cmp x y g s z := connectedComponentIn_mono _ (off_anti h)

theorem ev_off {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ Off x y g T) : ∀ᶠ t in 𝓝[≥] T, K ⊆ Off x y g t := by
  have h1 : ∀ᶠ r in 𝓝 T, parentTrace (geometricMarks x y) g r ∉ K :=
    R.cont.continuousAt.eventually (hK.isClosed.isOpen_compl.mem_nhds fun k => (h k).2 ⟨T, ⟨zero_le, le_rfl⟩, rfl⟩)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [inter_mem_nhdsWithin (Ici T) (Metric.ball_mem_nhds T hδ)] with t ht z hz
  refine ⟨(h hz).1, ?_⟩
  rintro ⟨r, hr, rfl⟩
  rcases le_or_gt r T with k | k
  · exact (h hz).2 ⟨r, ⟨zero_le, k⟩, rfl⟩
  · refine hb ?_ hz
    refine lt_of_le_of_lt ?_ (show dist t T < δ from ht.2)
    rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 k)),
      abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 ht.1))]
    exact sub_le_sub_right (NNReal.coe_le_coe.2 hr.2) _

theorem ev_cmp {z w : ℂ} (hz : z ∈ Off x y g T) (hw : w ∈ Cmp x y g T z) : ∀ᶠ t in 𝓝[≥] T, w ∈ Cmp x y g t z := by
  have ho : IsOpen (Cmp x y g T z) := (off_open R T).connectedComponentIn
  have hc : IsPathConnected (Cmp x y g T z) :=
    ho.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hz)
  obtain ⟨p, hp⟩ := hc.joinedIn z (mem_connectedComponentIn hz) w hw
  have hK : IsCompact (range p) := isCompact_range p.continuous
  filter_upwards [ev_off R hK (by rintro _ ⟨u, rfl⟩; exact connectedComponentIn_subset _ _ (hp u))] with t ht
  exact (isPreconnected_range p.continuous).subset_connectedComponentIn ⟨0, p.source⟩ ht ⟨1, p.target⟩

omit R in
theorem cmp_isComp {z : ℂ} (hz : z ∈ Off x y g t) :
    IsComp (IGBlueprint.D \ parentTrace (geometricMarks x y) g '' Icc 0 t) (Cmp x y g t z) := ⟨z, hz, rfl⟩

/-- A component whose frontier was explored before was a component before. -/
theorem cmp_same {s t : ℝ≥0} (h : s ≤ t) {z : ℂ} (hz : z ∈ Off x y g t)
    (hf : frontier (Cmp x y g t z) ⊆ parentTrace (geometricMarks x y) g '' Icc 0 s) : Cmp x y g t z = Cmp x y g s z := by
  refine (cmp_anti h z).antisymm ?_
  have ho : IsOpen (Cmp x y g t z) := (off_open R t).connectedComponentIn
  refine IsPreconnected.subset_of_closure_inter_subset isPreconnected_connectedComponentIn ho
    ⟨z, mem_connectedComponentIn (off_anti h hz), mem_connectedComponentIn hz⟩ fun w hw => ?_
  by_contra hwU
  exact (connectedComponentIn_subset _ _ hw.2).2 (hf ⟨hw.1, by rwa [ho.interior_eq]⟩)

omit R in
/-- A bounded open set with a small frontier is small. -/
theorem small_of_frontier {S : Set ℂ} (hS : Bornology.IsBounded S) {z p : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : Metric.ball z r ⊆ S) (hf : frontier S ⊆ Metric.ball p (r / 4)) : False := by
  have hm : z + (r / 2 : ℝ) ∈ S := hz (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hz0 : z ∈ S := hz (Metric.mem_ball_self hr)
  obtain ⟨q, hq, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := fun w : ℂ => w - p) hS ⟨z, hz0⟩
    (Differentiable.diffContOnCl (by fun_prop))
  have h0 := mem_ball_iff_norm.1 (hf hq)
  have h1 : ‖z - p‖ ≤ ‖q - p‖ := hmax (subset_closure hz0)
  have h2 : ‖z + (r / 2 : ℝ) - p‖ ≤ ‖q - p‖ := hmax (subset_closure hm)
  have h3 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h4 : ((r / 2 : ℝ) : ℂ) = (z + (r / 2 : ℝ) - p) - (z - p) := by ring
  have h5 := norm_sub_le (z + (r / 2 : ℝ) - p) (z - p)
  rw [← h4, h3] at h5
  linarith

/-- **The loops around a point do not change for a short time.** -/
theorem ev_side (h0 : ZeroGap g T) {z : ℂ} (hz : z ∈ Off x y g T) :
    ∀ᶠ t in 𝓝[≥] T, ∀ i, Side x y g t (Cmp x y g t z) i ↔ Side x y g T (Cmp x y g T z) i := by
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((off_open R T).mem_nhds hz)
  have h1 : ∀ᶠ s in 𝓝 T, parentTrace (geometricMarks x y) g s ∈ Metric.ball (parentTrace (geometricMarks x y) g T) (r / 4) :=
    R.cont.continuousAt.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.1 h1
  filter_upwards [ev_off R (isCompact_closedBall z r) hb, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T hδ)] with t ht hTt htδ i
  have hTt : T ≤ t := hTt
  have hzt : z ∈ Off x y g t := ht (Metric.mem_closedBall_self hr.le)
  constructor
  · rintro ⟨j, a, b, hj, hbt, hf, hi⟩
    have hbT : b ≤ T := by
      by_contra hbT
      have hbT := not_le.1 hbT
      have ha : T ≤ a := by
        by_contra ha
        exact (R.gap j a b hj).2 T ⟨not_le.1 ha, hbT⟩ h0
      refine small_of_frontier (S := Cmp x y g t z) (z := z) (r := r) (p := parentTrace (geometricMarks x y) g T) ?_ hr ?_ ?_
      · exact Metric.isBounded_ball.subset fun w hw => (connectedComponentIn_subset _ _ hw).1
      · exact (convex_ball z r).isPreconnected.subset_connectedComponentIn (Metric.mem_ball_self hr)
          (Metric.ball_subset_closedBall.trans ht)
      · rw [hf]
        rintro _ ⟨u, hu, rfl⟩
        refine hs ?_
        refine lt_of_le_of_lt ?_ (show dist t T < δ from htδ)
        rw [NNReal.dist_eq, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (ha.trans hu.1))),
          abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hTt))]
        exact sub_le_sub_right (NNReal.coe_le_coe.2 (hu.2.trans hbt)) _
    have e := cmp_same R hTt hzt (by rw [hf]; exact image_mono (Icc_subset_Icc zero_le hbT))
    exact ⟨j, a, b, hj, hbT, by rw [← e]; exact hf, hi⟩
  · rintro ⟨j, a, b, hj, hbT, hf, hi⟩
    have hav := R.away j a b hj T hbT _ (cmp_isComp hz) hf
    have e : Cmp x y g t z = Cmp x y g T z := by
      refine (cmp_anti hTt z).antisymm ?_
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) fun w hw =>
        ⟨(connectedComponentIn_subset _ _ hw).1, ?_⟩
      rintro ⟨u, hu, rfl⟩
      rcases le_or_gt b u with k | k
      · exact hav u k hw
      · exact (connectedComponentIn_subset _ _ hw).2 ⟨u, ⟨zero_le, k.le.trans hbT⟩, rfl⟩
    exact ⟨j, a, b, hj, hbT.trans hTt, by rw [e]; exact hf, hi⟩

/-- A completed region has one side only. -/
theorem side_unique {t : ℝ≥0} {S : Set ℂ} (h1 : Side x y g t S true) (h2 : Side x y g t S false) : False := by
  obtain ⟨j, a, b, hj, -, hf, hi⟩ := h1
  obtain ⟨j', a', b', hj', -, hf', hi'⟩ := h2
  obtain ⟨rfl, rfl⟩ := R.one j a b j' a' b' hj hj' (hf.symm.trans hf')
  rw [← hi] at hi'
  exact absurd hi' (by simp)

/-! ## Labels and means -/

theorem off_rev (t : ℝ≥0) : points dWin \ (revealedLayer c x y g t).trace = Off x y g t := off_eq R.cont _ rev_trace

theorem index_rev (t : ℝ≥0) (n : ℕ) : S10.CellIndex dWin (revealedLayer c x y g t) n ↔
    S10.rationalPoint n ∈ Off x y g t ∧ ∀ m < n, S10.rationalPoint m ∉ Cmp x y g t (S10.rationalPoint n) := by
  unfold S10.CellIndex S10.rawCell
  rw [off_rev R]; rfl

theorem cell_rev {t : ℝ≥0} {n : ℕ} (hn : S10.CellIndex dWin (revealedLayer c x y g t) n) :
    points (S10.cell dWin (revealedLayer c x y g t) n) = Cmp x y g t (S10.rationalPoint n) := by
  rw [P202.points_cell hn, off_rev R]; rfl

omit R in
/-- The label by a set. -/
def labOf (c : ℝ) (x y : ℂ) (g : Geometry) (t : ℝ≥0) (S : Set ℂ) : ℝ :=
  if Side x y g t S true then c - 2 * S10.heightGap else if Side x y g t S false then c + 2 * S10.heightGap else c

omit R in
theorem label_rev (t : ℝ≥0) (n : ℕ) : (revealedLayer c x y g t).label n =
    labOf c x y g t (points (S10.cell dWin (revealedLayer c x y g t) n)) := rfl

theorem lab_empty : labOf c x y g t ∅ = c := by
  have h : ∀ i, ¬ Side x y g t ∅ i := by
    rintro i ⟨j, a, b, hj, -, hf, -⟩
    rw [frontier_empty] at hf
    exact ((nonempty_Icc.2 (R.gap j a b hj).1.le).image _).ne_empty hf.symm
  unfold labOf
  rw [ite_eq_right (h _), ite_eq_right (h _)]

theorem ev_index (n : ℕ) : ∀ᶠ t in 𝓝[≥] T, S10.CellIndex dWin (revealedLayer c x y g t) n ↔
    S10.CellIndex dWin (revealedLayer c x y g T) n := by
  by_cases h : S10.rationalPoint n ∈ Off x y g T
  · have h1 : ∀ᶠ t in 𝓝[≥] T, ∀ m ∈ Finset.range n, (S10.rationalPoint m ∈ Cmp x y g t (S10.rationalPoint n) ↔
        S10.rationalPoint m ∈ Cmp x y g T (S10.rationalPoint n)) := by
      refine (Filter.eventually_all_finset _).2 fun m _ => ?_
      by_cases hm : S10.rationalPoint m ∈ Cmp x y g T (S10.rationalPoint n)
      · filter_upwards [ev_cmp R h hm] with t ht using ⟨fun _ => hm, fun _ => ht⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht using ⟨fun k => cmp_anti ht _ k, fun k => absurd k hm⟩
    filter_upwards [h1, ev_off R isCompact_singleton (singleton_subset_iff.2 h)] with t h1 h2
    rw [index_rev R, index_rev R]
    exact and_congr ⟨fun _ => h, fun _ => h2 rfl⟩ (forall₂_congr fun m hm => not_congr (h1 m (Finset.mem_range.2 hm)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [index_rev R, index_rev R]
    exact ⟨fun k => absurd (off_anti ht k.1) h, fun k => absurd k.1 h⟩

/-- **The labels are constant for a short time.** -/
theorem ev_label (h0 : ZeroGap g T) (n : ℕ) : ∀ᶠ t in 𝓝[≥] T,
    (revealedLayer c x y g t).label n = (revealedLayer c x y g T).label n := by
  by_cases h : S10.CellIndex dWin (revealedLayer c x y g T) n
  · filter_upwards [ev_index R (c := c) (T := T) n, ev_side R h0 ((index_rev R T n).1 h).1] with t h1 h2
    rw [label_rev, label_rev, cell_rev R h, cell_rev R (h1.2 h)]
    unfold labOf
    rw [h2 true, h2 false]
  · filter_upwards [ev_index R (c := c) (T := T) n] with t h1
    rw [label_rev, label_rev, P202.cell_of_not h, P202.cell_of_not (h1.not.2 h)]
    show labOf c x y g t ∅ = labOf c x y g T ∅
    rw [lab_empty R, lab_empty R]

theorem mean_off {t : ℝ≥0} {z : ℂ} (hz : z ∉ Off x y g t) : S10.layerMean dWin (revealedLayer c x y g t) z = 0 := by
  unfold S10.layerMean
  refine ite_eq_right ?_
  rintro ⟨n, hn⟩
  refine hz ?_
  have : z ∈ points (P202.offL dWin (revealedLayer c x y g t)) := P202.cell_le _ _ _ hn
  rwa [P202.points_offL, off_rev R] at this

/-- **The mean at a point is constant for a short time.** -/
theorem ev_mean (h0 : ZeroGap g T) (z : ℂ) : ∀ᶠ t in 𝓝[≥] T,
    S10.layerMean dWin (revealedLayer c x y g t) z = S10.layerMean dWin (revealedLayer c x y g T) z := by
  by_cases hz : z ∈ Off x y g T
  · obtain ⟨n, hn⟩ := P202.exists_cell (V := dWin) (A := revealedLayer c x y g T) (by rwa [off_rev R])
    have hi := P202.index_of_mem hn
    rw [cell_rev R hi] at hn
    filter_upwards [ev_index R (c := c) (T := T) n, ev_cmp R ((index_rev R T n).1 hi).1 hn, ev_label R (c := c) h0 n] with t h1 h2 h3
    rw [P202.layerMean_of_mem (n := n) (by rw [cell_rev R (h1.2 hi)]; exact h2),
      P202.layerMean_of_mem (n := n) (by rw [cell_rev R hi]; exact hn), h3]
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [mean_off R hz, mean_off R fun k => hz (off_anti ht k)]

omit R in
theorem abs_mean_le (t : ℝ≥0) (z : ℂ) : |S10.layerMean dWin (revealedLayer c x y g t) z| ≤ |c| + 2 * S10.heightGap := by
  have hp : 0 < S10.heightGap := S10.heightGap_pos
  unfold S10.layerMean
  split_ifs with h
  · rw [label_rev]; unfold labOf
    split_ifs
    · refine (abs_sub _ _).trans_eq ?_
      rw [abs_of_pos (show 0 < 2 * S10.heightGap by linarith)]
    · refine (abs_add_le _ _).trans_eq ?_
      rw [abs_of_pos (show 0 < 2 * S10.heightGap by linarith)]
    · linarith
  · rw [abs_zero]; positivity

end

end CriticalFK.P464
