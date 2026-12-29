import CriticalFK.P464Clock
import CriticalFK.P465Null

/-! P464, `Q13_grid`, 29: **the full path up to the time `t` determines the tours, the trunk and the revealed layers up to `t`**. Deterministic; the
loops are met at a dense set of trunk times, so a closed simple piece of the full path is a tour. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open S44
open P465 (Ex)

/-- A regular field with its exploration. -/
structure Sd (h : HField) (g : S05.Geometry) : Prop where
  nice : P465.Nice h
  tour : IsTour h g
  whole : Whole w1 (S44.line h)
  dense : ∀ u v : ℝ≥0, u < v → ∃ n, Met h n ∧ contact h n ∈ Ioo u v

variable {h h' : HField} {g g' : S05.Geometry} {a b r r' s t : ℝ≥0} {n : ℕ}

namespace Sd

/-- Between two trunk times there is a tour. -/
theorem between (S : Sd h g) (hc : g.clock r < g.clock r') : ∃ a b, Ex g a b ∧ r < a ∧ a < b ∧ b < r' ∧ g.full a = g.full b := by
  obtain ⟨n, hn, h1, h2⟩ := S.dense _ _ hc
  obtain ⟨j, ⟨a, b, hj, T⟩, -⟩ := S.tour.all n hn
  have m := S.tour.clock.2.1
  refine ⟨a, b, ⟨j, hj⟩, ?_, T.lt, ?_, T.closed⟩
  · by_contra k
    have := m (not_lt.1 k)
    rw [T.still a ⟨le_rfl, T.lt.le⟩] at this
    exact absurd h1 (not_lt.2 this)
  · by_contra k
    have := m (not_lt.1 k)
    rw [T.still b ⟨T.lt.le, le_rfl⟩] at this
    exact absurd h2 (not_lt.2 this)

/-- **A closed simple piece of the path is a tour.** -/
theorem closed_piece (S : Sd h g) (hr : r < r') (hc : g.full r = g.full r') (hi : InjOn g.full (Ico r r')) : Ex g r r' := by
  rcases (S.tour.clock.2.1 hr.le).lt_or_eq with k | k
  · obtain ⟨a, b, -, h1, h2, h3, h4⟩ := S.between k
    exact absurd (hi ⟨h1.le, h2.trans h3⟩ ⟨(h1.trans h2).le, h3⟩ h4) h2.ne
  · obtain ⟨j, a, b, hj, h1, h2⟩ := S.tour.pause r r' hr k
    obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
    have h3 : r' = b := by
      by_contra hne
      exact hr.ne (T.once ⟨h1, hr.trans_le h2⟩ ⟨h1.trans hr.le, lt_of_le_of_ne h2 hne⟩ hc)
    subst h3
    have h4 : r = a := T.once ⟨h1, hr⟩ ⟨le_rfl, T.lt⟩ (hc.trans T.closed.symm)
    subst h4
    exact ⟨j, hj⟩

/-- The paths agree up to `t`. -/
def Upto (g g' : S05.Geometry) (t : ℝ≥0) : Prop := ∀ r ≤ t, g.full r = g'.full r

theorem _root_.CriticalFK.P464.upto_symm (e : Sd.Upto g g' t) : Sd.Upto g' g t := fun r hr => (e r hr).symm

theorem ex_of (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hb : b ≤ t) (E : Ex g a b) : Ex g' a b := by
  obtain ⟨n, hn, T⟩ := P465.ex_tour S.tour E
  refine S'.closed_piece T.lt ?_ fun u hu v hv k => T.once hu hv ?_
  · rw [← e a (T.lt.le.trans hb), ← e b hb]; exact T.closed
  · rwa [e u (hu.2.le.trans hb), e v (hv.2.le.trans hb)]

theorem inTour_of (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hr : r ≤ t) (H : InTour g r) : InTour g' r := by
  obtain ⟨j, a, b, hj, hI⟩ := H
  obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
  rcases le_or_gt b t with hb | hb
  · obtain ⟨i, hi⟩ := S.ex_of S' e hb ⟨j, hj⟩
    exact ⟨i, a, b, hi, hI⟩
  · have hat : a < t := hI.1.trans_le hr
    rcases (S'.tour.clock.2.1 hat.le).lt_or_eq with k | k
    · obtain ⟨p, q, hE, h1, h2, h3, -⟩ := S'.between k
      obtain ⟨m, hm, T'⟩ := P465.ex_tour S.tour (S'.ex_of S (upto_symm e) h3.le hE)
      exact absurd (T.once ⟨h1.le, (h2.trans h3).trans hb⟩ ⟨(h1.trans h2).le, h3.trans hb⟩ T'.closed) h2.ne
    · obtain ⟨i, p, q, hi, h1, h2⟩ := S'.tour.pause a t hat k
      refine ⟨i, p, q, hi, h1.trans_lt hI.1, lt_of_le_of_ne (hr.trans h2) ?_⟩
      rintro rfl
      have hrt : r = t := le_antisymm hr h2
      subst hrt
      have hE := S'.ex_of S (upto_symm e) le_rfl ⟨i, hi⟩
      have hp : p < r := h1.trans_lt hI.1
      exact hI.2.ne (P465.ex_same S.nice S.tour hE ⟨j, hj⟩ ⟨hp.le, le_rfl⟩ (Ioo_subset_Icc_self hI)).2

theorem inTour_iff (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hr : r ≤ t) : InTour g r ↔ InTour g' r :=
  ⟨S.inTour_of S' e hr, S'.inTour_of S (upto_symm e) hr⟩

/-- The trunk up to its time at `t`, read from the path. -/
theorem trunk_set (S : Sd h g) (t : ℝ≥0) : trunkAt h '' Icc 0 (g.clock t) = g.full '' {r | r ≤ t ∧ ¬ InTour g r} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨r, h1, h2⟩ := P465.clock_onto S.nice S.tour u
    rcases le_or_gt r t with k | k
    · exact ⟨r, ⟨k, h1⟩, by rw [(S.tour.off r h1).1, S.tour.trunk, h2]⟩
    · have h3 : g.clock t = g.clock r := le_antisymm (S.tour.clock.2.1 k.le) (h2 ▸ hu.2)
      obtain ⟨j, a, b, hj, ha, hb⟩ := S.tour.pause t r k h3
      obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
      have h4 := P465.start_off S.nice S.tour ⟨j, hj⟩
      refine ⟨a, ⟨ha, h4⟩, ?_⟩
      rw [(S.tour.off a h4).1, S.tour.trunk, T.still a ⟨le_rfl, T.lt.le⟩, ← h2, T.still r ⟨ha.trans k.le, hb⟩]
  · rintro _ ⟨r, ⟨h1, h2⟩, rfl⟩
    exact ⟨g.clock r, ⟨zero_le, S.tour.clock.2.1 h1⟩, by rw [(S.tour.off r h2).1, S.tour.trunk]⟩

/-- **The path determines when the trunk reaches a capacity.** -/
theorem cap_iff (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (s : ℝ≥0) : kap h s ≤ g.clock t ↔ kap h' s ≤ g'.clock t := by
  obtain ⟨m, su, -⟩ := kap_spec S.nice S.whole
  obtain ⟨m', su', -⟩ := kap_spec S'.nice S'.whole
  obtain ⟨σ, h1⟩ := su (g.clock t)
  obtain ⟨σ', h2⟩ := su' (g'.clock t)
  have h3 : trunkAt h '' Icc 0 (kap h σ) = trunkAt h' '' Icc 0 (kap h' σ') := by
    rw [h1, h2, S.trunk_set, S'.trunk_set]
    have : {r | r ≤ t ∧ ¬ InTour g r} = {r | r ≤ t ∧ ¬ InTour g' r} := by
      ext r; exact and_congr_right fun hr => not_congr (S.inTour_iff S' e hr)
    rw [← this]
    exact image_congr fun r hr => e r hr.1
  have h4 := cap_eq S.nice S.whole S'.nice S'.whole h3
  rw [← h1, ← h2, ← h4, m.le_iff_le, m'.le_iff_le]

/-! ### The direction and the layers -/

theorem turn_same (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hb : b ≤ t) {m : ℕ} (hn : Met h n) (hm : Met h' m) (T : Tours h g n a b)
    (T' : Tours h' g' m a b) : turn h n = turn h' m := by
  have hEq : EqOn g.full g'.full (Icc a b) := fun r hr => e r (hr.2.trans hb)
  have h1 : ring h n = ring h' m := by rw [← T.onto, ← T'.onto]; exact image_congr hEq
  obtain ⟨f1, z, hz⟩ := S.nice.filling_eq hn T S.tour.full.1
  obtain ⟨f2, -⟩ := S'.nice.filling_eq hm T' S'.tour.full.1
  have hz' : z ∈ filling h' m := by rw [f2, ← h1, ← f1]; exact hz
  obtain ⟨θ, c1, e1, d1⟩ := T.winds z hz
  obtain ⟨θ', c2, e2, d2⟩ := T'.winds z hz'
  have h3 := P465.lift_change T.lt.le c1 c2 e1 fun r hr => by rw [hEq hr]; exact e2 r hr
  rw [d1, d2] at h3
  have h4 : (turn h n : ℝ) = turn h' m := mul_left_cancel₀ (by positivity) h3
  exact_mod_cast h4

/-- The side of a tour is its direction. -/
theorem side_iff (T : Tours h g n a b) : g.driver ((a + b) / 2) - g.force ((a + b) / 2) < 0 ↔ turn h n = -1 := by
  have hl : (a : ℝ) < b := T.lt
  have hm : (a + b) / 2 ∈ Icc a b := ⟨by rw [← NNReal.coe_le_coe]; push_cast; linarith, by rw [← NNReal.coe_le_coe]; push_cast; linarith⟩
  rw [T.gap _ hm]
  have hp : 0 < Real.sqrt (min ((((a + b) / 2 : ℝ≥0) : ℝ) - a) (b - ((a + b) / 2 : ℝ≥0))) :=
    Real.sqrt_pos.2 (lt_min (by push_cast; linarith) (by push_cast; linarith))
  set q := Real.sqrt (min ((((a + b) / 2 : ℝ≥0) : ℝ) - a) (b - ((a + b) / 2 : ℝ≥0)))
  rcases turn_eq h n with k | k
  · rw [k]
    refine iff_of_false (fun h0 => ?_) (by norm_num)
    push_cast at h0; linarith
  · rw [k]
    refine iff_of_true ?_ rfl
    push_cast; linarith

theorem side_of {x y : ℂ} (hd : GoodMarks x y) (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hr : r ≤ t) {U : Window} {i : Bool}
    (H : CompletedSide x y g r U i) : CompletedSide x y g' r U i := by
  obtain ⟨j, a, b, hj, hb, h1, h2⟩ := H
  obtain ⟨n, hn, T⟩ := S.tour.tours j a b hj
  obtain ⟨i', hi'⟩ := S.ex_of S' e (hb.trans hr) ⟨j, hj⟩
  obtain ⟨m, hm, T'⟩ := S'.tour.tours i' a b hi'
  refine ⟨i', a, b, hi', hb, h1.trans (image_congr fun s hs => ?_), h2.trans ?_⟩
  · rw [P465.trace_mo hd S.tour.full, P465.trace_mo hd S'.tour.full, e s (hs.2.trans (hb.trans hr))]
  · rw [decide_eq_decide, side_iff T, side_iff T', S.turn_same S' e (hb.trans hr) hn hm T T']

/-- **The path determines the revealed layers.** -/
theorem revealed_same {x y : ℂ} (hd : GoodMarks x y) (S : Sd h g) (S' : Sd h' g') (e : Upto g g' t) (hr : r ≤ t) (c : ℝ) :
    revealedLayer c x y g r = revealedLayer c x y g' r := by
  have h1 : exploredSet x y g r = exploredSet x y g' r := by
    refine TopologicalSpace.Closeds.ext ?_
    show closure _ = closure _
    congr 2
    exact image_congr fun s hs => by
      rw [P465.trace_mo hd S.tour.full, P465.trace_mo hd S'.tour.full, e s (hs.2.trans hr)]
  have h2 : ∀ (U : Window) (i : Bool), CompletedSide x y g r U i ↔ CompletedSide x y g' r U i := fun U i =>
    ⟨S.side_of hd S' e hr, S'.side_of hd S (upto_symm e) hr⟩
  unfold revealedLayer
  simp only [h1, h2]

end Sd
end CriticalFK.P464
