import CriticalFK.P2013Tends

/-! P2013: the clauses of `P1491.StartSets` for a sequence of inner explorations whose limit path has no jump at the cuts. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2013
open I01 S08 S09 P579 P1491

variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x o : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {e : PassageCase}

/-- The parts of the contour for the beginning and for the end. -/
abbrev early' (e : PassageCase) (s : ℝ) (X : S48.StepData) (c : ℝ) : S07.Side → Set ℝ :=
  start X.path (cutTime s e.regime.helperEta) ((e.regime.v : ℝ)/s) c
abbrev late' (e : PassageCase) (s : ℝ) (X : S48.StepData) : S07.Side → Set ℝ := finish X.path (cutTime s e.regime.helperOuter)

/-- A slot at the band of a tip has small depth. -/
theorem band_dep {n : ℕ+} {M : ST1.Decorated n} {G : DrawnTrace M} (D : Drew G) {u : ℕ} (hu : u ≤ G.trace.steps.length) {κ b : ℝ}
    (h0 : |(G.trace.path u 0 : ℝ)| ≤ b) (h1 : |(G.trace.path u 1 : ℝ)| ≤ b) {p : ST1.FlagSphere M.1.val} (hp : p ∈ G.frontier u (G.tipBand 0 κ)) :
    ∃ k < (G.state u).filling.1, p ∈ (G.state u).slotTrace k ∧ dep (G.state u).filling.1 k ≤ κ + b + 1 := by
  obtain ⟨k, ⟨-, k2, k3⟩, hp⟩ := mem_iUnion₂.1 hp
  refine ⟨k, k2, hp, ?_⟩
  have hf : ((G.state u).filling.1 : ℝ) = G.trace.perimeter + G.trace.path u 0 + G.trace.path u 1 := by exact_mod_cast D.fill hu
  have e0 : G.trace.height 0 = 0 := by simp [SegmentTrace.height, SegmentTrace.path]
  have e1 : G.trace.floor 0 = -((G.trace.perimeter : ℤ) - 1) := by simp [SegmentTrace.floor, SegmentTrace.path]
  have g0 := abs_le.1 h0
  have g1 := abs_le.1 h1
  unfold dep
  rw [min_le_iff, hf]
  simp only [DrawnTrace.tipBand, mem_ofPred_eq, SegmentTrace.height] at k3
  rw [show G.trace.path ((0:ℕ):ℤ) 0 = 0 from e0, e1] at k3
  rcases k3 with (k3 | k3) | (k3 | k3) <;> push_cast at k3 <;> have k3 := abs_le.1 k3
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

namespace Good
variable (K : Good e ρ G x o h s X view σ)
include K

theorem jump_time {U : Ultrafilter ℕ} {l} (F : Flow U ρ G x h s X view σ l) {j : ℕ} {c : S05.PinchDisk S05.D} {a : S07.Side}
    (hc : X.piece j = some c) (hJ : P489.IsJ X.branch c a) {q : ℚ} (hq : 0 < q) :
    c.time ≠ cutTime s q ∧ (c.time : ℝ≥0∞) < X.path.1 ∧
      Tendsto (fun n => (σ j n : ℝ) / F05.peelingTime ((G n).trace.perimeter)) U (𝓝 (c.time : ℝ)) :=
  ⟨fun h1 => K.quiet q hq a (h1 ▸ hJ.jump), hJ.jump.2.1, F.step_time hc⟩

theorem pieces_near {c : ℝ} (h0 : 0 < c) : Tends (fun n => pieces (G n) {u | u < helperInner e (ρ n) ∧ u < (G n).trace.steps.length}) h
    (view '' fill X (early' e s X c)) := by
  have hv : S07.CornerRegular X.path := K.tr.geometry.2.2.1.1
  have C := K.limits
  refine K.tends_pieces (fun n u hu => hu.2) fun {U l} F u hu => ?_
  have hcut := F.cut_ratio K.rho K.eta
  refine ⟨fun w hw => ?_, fun j c' a hc hJ hj => ?_⟩
  · have h1 : ∀ᶠ n in U, w n ≤ helperInner e (ρ n) := by
      filter_upwards [hu] with n hn
      rcases hw with rfl | rfl
      · exact hn.1.le
      · exact hn.1
    exact ⟨fun t p hm => ⟨(C.lev_lt hv h0 _).le.trans (P183.coordinate_mem F.label .right p hm.1).1, F.mid_le hm h1 hcut C.one _⟩,
      fun hL => (F.not_late h1 hcut ((ENNReal.coe_lt_coe.2 C.lt).trans C.live) hL).elim⟩
  · obtain ⟨g1, g2, g3⟩ := K.jump_time F hc hJ K.eta
    have h2 : c'.time ≤ cutTime s e.regime.helperEta := by
      refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto g3 hcut ?_)
      filter_upwards [hu, hj] with n h3 h4
      rw [h4]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h3.1.le) (P165.time_pos (F.one n)).le
    exact Icc_subset_Icc ((C.lev_lt hv h0 a).le.trans (Cuts.one_le a _)) (P183.after_lt_before _ a (lt_of_le_of_ne h2 g1)).le

theorem pieces_far : Tends (fun n => pieces (G n) (Ico (helperOuterCut e (ρ n)) (G n).trace.steps.length)) h
    (view '' fill X (late' e s X)) := by
  have hv : S07.CornerRegular X.path := K.tr.geometry.2.2.1.1
  have C := K.limits
  have h02 : 0 < e.regime.helperOuter := K.eta.trans K.valid.2.2.2.1
  refine K.tends_pieces (fun n u hu => hu.2) fun {U l} F u hu => ?_
  have hcut := F.cut_ratio K.rho h02
  refine ⟨fun w hw => ?_, fun j c' a hc hJ hj => ?_⟩
  · have h1 : ∀ᶠ n in U, helperOuterCut e (ρ n) ≤ w n := by
      filter_upwards [hu] with n hn
      rcases hw with rfl | rfl
      · exact hn.1
      · exact hn.1.trans (Nat.le_succ _)
    exact ⟨fun t p hm => ⟨F.mid_ge hm h1 hcut _, (P183.coordinate_mem F.label .right p hm.1).2.le⟩,
      fun _ => right_mem_Icc.2 (C.before_end hv _).2.le⟩
  · obtain ⟨g1, g2, g3⟩ := K.jump_time F hc hJ h02
    have h2 : cutTime s e.regime.helperOuter ≤ c'.time := by
      refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto hcut g3 ?_)
      filter_upwards [hu, hj] with n h3 h4
      rw [h4]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h3.1) (P165.time_pos (F.one n)).le
    exact Icc_subset_Icc ((P183.before_le_after _ _ _).trans (P183.after_lt_before _ a (lt_of_le_of_ne h2 (Ne.symm g1))).le)
      (P183.after_lt_end hv.2.1 a g2).le

theorem bands : ∀ᶠ n in atTop, ∀ p ∈ (G n).frontier 0 ((G n).tipBand 0 (2*((e.regime.v : ℝ)*unitPerimeter (ρ n)))) ∪
      (G n).frontier (helperInner e (ρ n)) ((G n).tipBand 0 (2*((e.regime.v : ℝ)*unitPerimeter (ρ n)))),
    ∃ i ≤ helperInner e (ρ n), ∃ k < ((G n).state i).filling.1, p ∈ ((G n).state i).slotTrace k ∧
      dep ((G n).state i).filling.1 k ≤ 41/10 * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) := by
  filter_upwards [K.nums, K.unit_large 1] with n hn h1 p hp
  have key : ∀ u ≤ helperInner e (ρ n), p ∈ (G n).frontier u ((G n).tipBand 0 (2*((e.regime.v : ℝ)*unitPerimeter (ρ n)))) → _ := fun u hu hp =>
    band_dep (K.drew n) ((hu.trans hn.1.cut).trans hn.1.long) (hn.1.osc u hu 0).le (hn.1.osc u hu 1).le hp
  rcases hp with hp | hp
  · obtain ⟨k, k1, k2, k3⟩ := key 0 (Nat.zero_le _) hp
    exact ⟨0, Nat.zero_le _, k, k1, k2, k3.trans (by linarith)⟩
  · obtain ⟨k, k1, k2, k3⟩ := key _ le_rfl hp
    exact ⟨_, le_rfl, k, k1, k2, k3.trans (by linarith)⟩

/-- A slot of the rim, read from the label and from the source. -/
theorem arc_dep : ∀ᶠ n in atTop, ∀ k < ((G n).state 0).filling.1,
    |dep ((G n).state 0).filling.1 k - cyc ((G n).state 0).filling.1 (o n) k| ≤ 1/10 * ((e.regime.v : ℝ) * unitPerimeter (ρ n)) := by
  filter_upwards [K.nums] with n hn k hk
  obtain ⟨δ, h1, h2⟩ := hn.1.off
  rw [(K.drew n).zero] at hk ⊢
  exact cyc_off hk hn.2 (h1.le.trans (by linarith)) h2

theorem arc_near' {c : ℝ} (h0 : 0 ≤ c) (h6 : c ≤ 6) : Tends (fun n => startArc e (unitPerimeter (ρ n)) (G n) (o n) c) h
    (view '' skel X (early' e s X (c + 1/10 + 1/5))) := by
  refine K.tends_shallow (κ := c + 1/10) (by linarith) (by linarith) ?_
  filter_upwards [K.arc_dep] with n hn p hp
  obtain ⟨k, ⟨k1, k2⟩, hp⟩ := mem_iUnion₂.1 hp
  have h1 := (abs_le.1 (hn k k1)).2
  have k2 : (cyc ((G n).state 0).filling.1 (o n) k : ℝ) ≤ c * (e.regime.v : ℝ) * unitPerimeter (ρ n) := k2
  exact ⟨0, Nat.zero_le _, k, k1, hp, by linarith⟩

theorem arc_deep {c : ℝ} : Tends (fun n => startBeyond e (unitPerimeter (ρ n)) (G n) (o n) c) h
    (view '' skel X (below X.path ((e.regime.v : ℝ)/s) (c - 1/10))) := by
  refine K.tends_deep ?_
  filter_upwards [K.arc_dep] with n hn p hp
  obtain ⟨k, ⟨k1, k2⟩, hp⟩ := mem_iUnion₂.1 hp
  have h1 := (abs_le.1 (hn k k1)).1
  have k2 : c * (e.regime.v : ℝ) * unitPerimeter (ρ n) < (cyc ((G n).state 0).filling.1 (o n) k : ℝ) := k2
  exact ⟨k, k1, hp, by linarith⟩

/-- The last polygon tends to the target. -/
theorem last_far : Tends (fun n => (G n).last.cell) h (view '' fill X (late' e s X)) := by
  have hv : S07.CornerRegular X.path := K.tr.geometry.2.2.1.1
  have : ∀ n, Nonempty (ST1.FlagSphere (M n).1.val) := fun n => ⟨(slotTrace_nonempty ((G n).state 0) 0).some⟩
  refine tends_of fun U hU q hq => ?_
  obtain ⟨l, F⟩ := K.flow hU
  refine ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨.right, mem_image_of_mem _ (right_mem_Icc.2 (K.limits.before_end hv _).2.le)⟩)), ?_⟩
  rw [show branchPoint X.branch .right (S07.contourEnd X.path .right) = _ from P183.point_end F.label .right]
  refine F.late_mid (i := fun n => (G n).trace.steps.length) (fun H hH => ?_) (Eventually.of_forall fun n => le_rfl)
    (hq.mono fun n hn => by rwa [(K.drew n).last] at hn)
  have h1 : (H : ℝ) < X.path.1.toReal := by
    have := (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top hv.2.1.ne).2 hH
    simpa using this
  filter_upwards [hU (K.tr.steps.eventually (lt_mem_nhds h1))] with n hn
  exact ((lt_div_iff₀ (P165.time_pos (K.one n))).1 hn).le

theorem near_all : Tends (fun n => nearStart e (ρ n) (unitPerimeter (ρ n)) (G n)) h (view '' fill X (early' e s X (41/10 + 1/5))) := by
  have h1 := K.pieces_near (c := 41/10 + 1/5) (by norm_num)
  have h2 := K.expose (fun n u hu => hu.2) h1
  have h3 := K.tends_shallow (κ := 41/10) (by norm_num) (by norm_num) K.bands
  have h4 : Tends _ h (view '' fill X (early' e s X (41/10 + 1/5))) := fun ε hε => by
    filter_upwards [h3 ε hε] with n hn p hp
    obtain ⟨u, hu, h5⟩ := hn p hp
    exact ⟨u, image_mono subset_union_left hu, h5⟩
  refine tends_mono (tends_union (tends_union h2 h1) h4) ?_
  filter_upwards [K.nums] with n hn
  have hA : Iio (helperInner e (ρ n)) = {u | u < helperInner e (ρ n) ∧ u < (G n).trace.steps.length} := by
    ext u; exact ⟨fun hu => ⟨hu, lt_of_lt_of_le hu (hn.1.cut.trans hn.1.long)⟩, fun hu => hu.1⟩
  unfold nearStart
  rw [hA]
  refine union_subset_union_left _ (union_subset_union_right _ ?_)
  exact iUnion₂_mono fun u _ => fun p hp => .inl (.inl hp)

theorem far_all : Tends (fun n => farStart e (ρ n) (G n)) h (view '' fill X (late' e s X)) := by
  have h1 := K.pieces_far
  have h2 := K.expose (fun n u hu => hu.2) h1
  refine tends_mono (tends_union h2 (tends_union h1 K.last_far)) (Eventually.of_forall fun n => ?_)
  refine union_subset_union_right _ (union_subset_union_left _ ?_)
  exact iUnion₂_mono fun u _ => fun p hp => .inl (.inl hp)

/-- The slot of the target tends to the target, and is far from the label. -/
theorem touch : ∀ ε > 0, ∀ᶠ n in atTop, ∃ b ∈ ((G n).state 0).arc (o n) {i | (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ i},
    ∃ u ∈ view '' fill X (late' e s X), dist (h n b) u < ε := by
  have hv : S07.CornerRegular X.path := K.tr.geometry.2.2.1.1
  have hne : ∀ n, Nonempty (ST1.FlagSphere (M n).1.val) := fun n => ⟨(slotTrace_nonempty ((G n).state 0) 0).some⟩
  have h1 : Tends (fun n => ((G n).state 0).slotTrace (x n)) h (view '' fill X (late' e s X)) := by
    refine tends_of fun U hU q hq => ?_
    obtain ⟨l, F⟩ := K.flow hU
    obtain ⟨a, r, r0, r1, h2, h3⟩ := F.slot_coord F.mid_zero (Eventually.of_forall fun n => Nat.zero_le _) (k := x) (q := q) (by
      filter_upwards [hq, F.word] with n g1 g2
      exact ⟨by rw [(K.drew n).zero]; exact g2.2.1, g1⟩)
    rw [show stateCoordinate X.path (continuumSide a) 0 true = 1 from (P183.no_duration_zero _ _).2] at r1
    have h4 : S07.contourHeight X.path (continuumSide a) r = 0 := by
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (P183.height_nonneg hv _ r0)
      obtain ⟨n, ⟨c, -, c2, -, -, c5⟩, g2⟩ := ((h3 ε hε).and F.word).exists
      have g3 : c.left + 1 = x n := by
        have : lft (G n).trace (x n) 0 = (x n : ℤ) - 1 := by simp [lft, SegmentTrace.path]
        rw [this] at c2; omega
      have g4 : (occOf c (x n)).height = 0 := by
        unfold occOf
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        dsimp only; omega
      rw [g4, Nat.cast_zero, zero_div, zero_sub, abs_neg] at c5
      linarith [(abs_lt.1 c5).2]
    rw [P183.height_le_one _ _ r1] at h4
    have h5 : r = 0 := (mul_eq_zero.1 h4).resolve_right (P183.sidePath_pos hv _ (by rw [ENNReal.coe_zero]; exact hv.1)).ne'
    subst h5
    rw [show branchPoint X.branch (continuumSide a) 0 = _ from P183.point_zero F.label _, ← P183.point_end F.label .right] at h2
    exact ⟨_, mem_image_of_mem _ (.inl (mem_iUnion.2 ⟨.right, mem_image_of_mem _ (right_mem_Icc.2 (K.limits.before_end hv _).2.le)⟩)), h2⟩
  have h6 : ∀ᶠ n in atTop, 9*(e.regime.D : ℝ)*unitPerimeter (ρ n) - (e.regime.v : ℝ)/5*unitPerimeter (ρ n) ≤ dep ((G n).state 0).filling.1 (x n) := by
    refine Filter.mem_iff_ultrafilter.2 fun U hU => ?_
    obtain ⟨l, F⟩ := K.flow hU
    change ∀ᶠ n in (U : Filter ℕ), _
    filter_upwards [F.long_sides (F.ultra (K.nums.mono fun n hn => hn.1)), F.word, F.lens] with n g1 g2 g3
    obtain ⟨c, c1, c2, c3, c4, -⟩ := g3 0 (Nat.zero_le _)
    obtain ⟨l1, l2⟩ := g1 0 (Nat.zero_le _) c c1
    have e0 : ∀ a, (G n).trace.path ((0:ℕ):ℤ) a = 0 := fun a => by simp [SegmentTrace.path]
    unfold lft at c2; unfold rgt at c3
    rw [e0, add_zero] at c2 c3
    have c2' : (c.left : ℝ) = x n - 1 := by exact_mod_cast c2
    have c3' : (c.right : ℝ) = (G n).trace.perimeter - 1 - x n := by exact_mod_cast c3
    rw [(K.drew n).zero]
    unfold dep
    refine le_min ?_ ?_ <;> linarith
  intro ε hε
  filter_upwards [h1 ε hε, h6, K.arc_dep, K.tr.target, K.unit_large 0] with n g1 g2 g3 g4 g5
  obtain ⟨b, hb⟩ := slotTrace_nonempty ((G n).state 0) (x n)
  have hx : x n < ((G n).state 0).filling.1 := by rw [(K.drew n).zero]; exact g4.2
  obtain ⟨u, hu, h7⟩ := g1 b hb
  refine ⟨b, mem_iUnion₂.2 ⟨x n, ⟨hx, ?_⟩, hb⟩, u, hu, h7⟩
  change (e.regime.D : ℝ) * unitPerimeter (ρ n) ≤ (cyc ((G n).state 0).filling.1 (o n) (x n) : ℝ)
  have h8 := (abs_le.1 (g3 _ hx)).2
  obtain ⟨v0, vD, -⟩ := P1930.reals K.valid
  have hP : 0 < unitPerimeter (ρ n) := pos_of_mul_pos_right g5 v0.le
  have := mul_lt_mul_of_pos_right vD hP
  linarith

end Good
end CriticalFK.P2013
