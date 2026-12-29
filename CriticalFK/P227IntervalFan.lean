import CriticalFK.P227Interval

/-! The interval of one arc, read with one additional target. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ComplexConjugate
namespace CriticalFK.P227
open S11

/-- The path to an arbitrary target of the circle. -/
def pathTo (e : CallerEndpoints) (h : Fld dWin) (y : ℂ) : Curve :=
  S10.branch dWin 0 (pt e.1) (pt y) h

theorem turn_injOn {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : S04.turn x y = S04.turn x z) : y = z := by
  rw [← P91.circleFrom_turn (x := x) (z := y) hx hy, h, P91.circleFrom_turn hx hz]

/-- The targets of an arc stay away from the end of the circle. -/
theorem uses_below {F : SphereMap} (hF : CallerMap F) {e : CallerEndpoints} {h : Fld dWin}
    (H : FanProp e h) (hn : NearMiss e h) {a : Curve} (haR : a.finish ∈ F '' disc) {j : ℕ}
    (hj : UsesAnchor ((fan0 e h j).map F) a) :
    ∃ r < 1, ∀ i, UsesAnchor ((fan0 e h i).map F) a → S04.turn e.1 (e.2 i) ≤ r := by
  have hd := H.disk
  obtain ⟨q, hq, hqa⟩ := visit_of_uses hF hd hj
  obtain ⟨u, hu, hua⟩ := haR
  obtain ⟨z, hz, rfl⟩ := hu
  have hz1 : ‖z‖ < 1 := by simpa [IGBlueprint.D] using hz
  have ht1 := (P91.turn_mem e.1 (e.2 j)).2
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt
    (lt_min (sub_pos.2 hz1) (sub_pos.2 ht1))
  have hm2 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) := by
    apply one_div_le_one_div_of_le <;> [positivity; linarith]
  have b1 := hm.trans_le (min_le_left _ _)
  have b2 := hm.trans_le (min_le_right _ _)
  obtain ⟨k, hk, hkd⟩ := hn m
  have hnk : ¬ UsesAnchor ((fan0 e h k).map F) a := fun hh => by
    obtain ⟨v, hv, hva⟩ := visit_of_uses hF hd hh
    have h1 : pt z = (fan0 e h k).run v := hF.inj (subset_closure (mem_image_of_mem _ hz))
      (hd.inside k (mem_image_of_mem _ hv)) (hua.trans hva)
    refine disjoint_left.1 hkd (mem_image_of_mem _ hv) (h1 ▸ mem_image_of_mem _ ?_)
    rw [mem_closedBall_zero_iff]; linarith
  refine ⟨S04.turn e.1 (e.2 k), (P91.turn_mem _ _).2, fun i hi => ?_⟩
  by_contra hlt
  exact hnk (uses_convex hF hd hj hi (by linarith) (not_le.1 hlt))

/-- **The interval of an arc.** -/
theorem arc_interval {F : SphereMap} (hF : CallerMap F) {e : CallerEndpoints} {h : Fld dWin}
    (H : FanProp e h) (hd : DenseList e) (hn : NearMiss e h) {a : Curve}
    (haR : a.finish ∈ F '' disc) (hu : ∃ j, UsesAnchor ((fan0 e h j).map F) a) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r < 1 ∧ ∀ y, FanProp (consList y e) h →
      (UsesAnchor ((pathTo e h y).map F) a ↔ l < S04.turn e.1 y ∧ S04.turn e.1 y < r) := by
  obtain ⟨j, hj⟩ := hu
  obtain ⟨r₀, hr₀, hr⟩ := uses_below hF H hn haR hj
  let S : Set ℝ := {t | ∃ i, UsesAnchor ((fan0 e h i).map F) a ∧ S04.turn e.1 (e.2 i) = t}
  have hS : S.Nonempty := ⟨_, j, hj, rfl⟩
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨i, -, rfl⟩; exact (P91.turn_mem _ _).1⟩
  have hSa : BddAbove S := ⟨r₀, by rintro _ ⟨i, hi, rfl⟩; exact hr i hi⟩
  -- a target near a using target, on each side
  have near : ∀ y, FanProp (consList y e) h → UsesAnchor ((pathTo e h y).map F) a →
      (∃ t ∈ S, t < S04.turn e.1 y) ∧ ∃ t ∈ S, S04.turn e.1 y < t := by
    intro y Hy hy
    have hdy := Hy.disk
    obtain ⟨O, hO, hO'⟩ := near_uses_map hF hdy 0 haR hy
    obtain ⟨⟨k, k1, k2⟩, ⟨k', k3, k4⟩⟩ := dense_sides hd (hdy.target 0) (hdy.ne 0) hO
    exact ⟨⟨_, ⟨k, hO' (k + 1) k1, rfl⟩, k2⟩, ⟨_, ⟨k', hO' (k' + 1) k3, rfl⟩, k4⟩⟩
  have hdj := H.disk
  have near' : (∃ t ∈ S, t < S04.turn e.1 (e.2 j)) := by
    obtain ⟨O, hO, hO'⟩ := near_uses_map hF hdj j haR hj
    obtain ⟨⟨k, k1, k2⟩, -⟩ := dense_sides hd (hdj.target j) (hdj.ne j) hO
    exact ⟨_, ⟨k, hO' k k1, rfl⟩, k2⟩
  refine ⟨sInf S, sSup S, le_csInf hS (by rintro _ ⟨i, -, rfl⟩; exact (P91.turn_mem _ _).1), ?_,
    (csSup_le hS (by rintro _ ⟨i, hi, rfl⟩; exact hr i hi)).trans_lt hr₀, fun y Hy => ⟨fun hy => ?_,
      fun hy => ?_⟩⟩
  · obtain ⟨t, ht, htt⟩ := near'
    exact (csInf_le hSb ht).trans_lt (htt.trans_le (le_csSup hSa ⟨j, hj, rfl⟩))
  · obtain ⟨⟨t, ht, h1⟩, ⟨t', ht', h2⟩⟩ := near y Hy hy
    exact ⟨(csInf_le hSb ht).trans_lt h1, h2.trans_le (le_csSup hSa ht')⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, h1⟩ := exists_lt_of_csInf_lt hS hy.1
    obtain ⟨_, ⟨k, hk, rfl⟩, h2⟩ := exists_lt_of_lt_csSup hS hy.2
    exact uses_convex (k := 0) (i := i + 1) (j := k + 1) hF Hy.disk hi hk h1 h2

/-- The common beginning, written as in `AnchorIntervalSpec`. -/
theorem between_source {F : SphereMap} (hF : CallerMap F) {x : ℂ} {y : ℕ → ℂ} {p : ℕ → Curve}
    (h : DiskFan x y p) (i : ℕ) (z : Sph) :
    ((p i).map F).between (F (pt x)) z = ((p i).map F).through {z} := by
  obtain ⟨-, -, -, -, -, hrun, h7⟩ :=
    N5_4.mapped_prefix_clock compact_cdisc (h.inside i) hF.cont hF.inj (h.nontrivial i)
  have h0 : ((p i).map F).run 0 = F (pt x) := by
    exact map_start hF h i
  unfold Curve.between Curve.through
  rw [← h0, P222.firstTime_run (map_simple hF h i) ⟨le_rfl, zero_le_one⟩]

end CriticalFK.P227
#print axioms CriticalFK.P227.arc_interval
