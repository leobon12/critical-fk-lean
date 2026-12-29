import CriticalFK.P1975Track

/-! P1975: **`P1944.Family` from `Nodes`**: the pieces at the addresses below a birth are the pieces of the rays; a new piece of a ray is found by following
its target down the addresses until it is the first target. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open S07 P1854 P1944
open S48 (Rim lowest bySize)
open P1946 (clk Passed)
open P1943 (height)

variable {z : Germ} {τ : Tape} {B r : List ℕ} {s : ℝ≥0}

/-- **New pieces, in heights.** -/
theorem new_iff (N : Nodes (z,τ)) {k : ℕ} {t : ℝ≥0} {a : Side} {c : S05.PinchDisk S05.D} (hc : jumpComponent (rayAt z τ B k) t a = some c) :
    NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c ↔ c.positive = true ∨
      ¬ sidePath (branchPath (rayAt z τ B k)) a t < S48.lowest (branchPath (rayAt z τ B k)) a t := by
  obtain ⟨n, h1, h2, h3⟩ := P1864.component_spec hc
  unfold NewPiece
  by_cases hp : c.positive = true
  · simp [hp]
  · have := rim_empty ((N.rays B).start k) h1 (by simpa using hp) h3
    refine or_congr Iff.rfl ?_
    rw [← h2]
    exact this

theorem same_const {c c' : S05.PinchDisk S05.D} (h1 : c.positive = c'.positive) (h2 : c.side = c'.side) : S44.cutConst 0 c = S44.cutConst 0 c' := by
  unfold S44.cutConst; rw [h1, h2]

/-- **One piece at an address.** -/
theorem Trk.cell (T : Trk z τ B r s) (N : Nodes (z,τ)) {i : ℕ} {j : ℝ≥0 × Side} {c : S05.PinchDisk S05.D}
    (hj : jumpEnumeration (P650.path (smp z τ (B ++ r))) (bySize (P650.path (smp z τ (B ++ r))) i) = some j) (hc : piece (smp z τ (B ++ r)) i = some c) :
    ∃ c', jumpComponent (rayAt z τ B ((gift z τ (B ++ r)).first τ.1)) (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j.1) j.2 = some c' ∧
      S10.childDomain c' = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧ S44.cutConst 0 c' = S44.cutConst 0 c ∧
      (NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' ↔ Fresh z τ B r i) := by
  obtain ⟨j', c₁, e1, e2, e3, -, e5, -, e7⟩ := exists_piece (N.step (B ++ r)) i
  obtain rfl : j' = j := Option.some.inj (e1.symm.trans hj)
  obtain rfl : c₁ = c := Option.some.inj (e2.symm.trans hc)
  have hc0 : jumpComponent (P650.br (smp z τ (B ++ r))) j'.1 j'.2 = some c₁ := by
    have := hc; unfold piece P650.pc at this; rw [hj] at this; exact this
  obtain ⟨c', a1, a2, a3, a4⟩ := (T.main N).parts j'.1 j'.2 c₁ e7 hc0
  have a1' : jumpComponent (rayAt z τ B ((gift z τ (B ++ r)).first τ.1)) (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j'.1) j'.2 = some c' := a1
  obtain ⟨n, b1, b2, b3⟩ := P1864.component_spec a1'
  have hsd : c'.side = c₁.side := b3.trans e3.symm
  have hps : c'.positive = c₁.positive := by
    obtain ⟨a, c1, -, -, c4⟩ := ((N.rays B).start ((gift z τ (B ++ r)).first τ.1)).matched.1 n c' b1
    obtain rfl : a = j'.2 := P230.toBool_inj (c1.trans b3)
    rw [Bool.eq_iff_iff, c4, e5, b2]
    have := P1946.jump (T.main N) T.inv_pos j'.2 e7.1
    change 0 < sideJump (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) j'.2 _ ↔ _
    rw [this]
    exact mul_pos_iff_of_pos_left T.inv_pos
  refine ⟨c', a1', ?_, same_const hps hsd, ?_⟩
  · have h1 : rel z τ B (r ++ [i]) '' Metric.ball 0 1 = rel z τ B r '' (P650.cht (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i) '' Metric.ball 0 1) := by
      rw [image_image, rel_snoc]
      exact image_congr fun x hx => congrArg _ (step_eq (N.step (B ++ r)) (Metric.ball_subset_closedBall hx))
    rw [h1, P1946.cht_ball hc, ← a4, image_id]; rfl
  · rw [new_iff N a1', hps, ← T.window_iff N e7.1, e5]
    have ebirth : (gift z τ (B ++ r)).rim.birth = B := T.birth
    unfold Fresh P1854.Born
    rw [gift_snoc]
    show _ ↔ _ ∧ ((gift z τ (B ++ r)).rim.child (P650.path (smp z τ (B ++ r))) i (B ++ r ++ [i])).birth = B ++ r ++ [i]
    unfold S48.Rim.child
    rw [hj]
    dsimp only
    by_cases hp : 0 < sideJump (P650.path (smp z τ (B ++ r))) j'.2 j'.1
    · rw [ite_eq_left hp]; simp [hp, ebirth, Rim.whole]
    · rw [ite_eq_right hp]
      rcases P1946.pass_cases (gift z τ (B ++ r)).rim (P650.path (smp z τ (B ++ r))) j' (B ++ r ++ [i]) with ⟨h1, P⟩ | ⟨h1, P⟩
      · simp only [hp, h1, false_or, not_true, false_iff, not_and]
        intro _ h
        rw [P.birth, ebirth] at h
        have := congrArg List.length h; simp at this
      · rw [P]; simp [h1, ebirth, Rim.whole]

/-- Addresses on the rim of a birth are reached. -/
theorem trk_all (N : Nodes (z,τ)) (hB : P1854.Born z τ B) (r : List ℕ) (h : (gift z τ (B ++ r)).rim.birth = B) : ∃ s, Trk z τ B r s := by
  induction r using List.reverseRecOn with
  | nil => exact ⟨0, trk_nil N hB⟩
  | append_singleton r i ih =>
    obtain ⟨s, T⟩ := ih (family_prefix h)
    obtain ⟨j, c, e1, e2, -, -, e5, -, e7⟩ := exists_piece (N.step (B ++ r)) i
    have hne : B ≠ B ++ r ++ [i] := fun h => by have := congrArg List.length h; simp at this
    have e : (gift z τ (B ++ (r ++ [i]))).rim = if 0 < sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1 then Rim.whole (B ++ r ++ [i])
        else (gift z τ (B ++ r)).rim.pass (P650.path (smp z τ (B ++ r))) j.1 j.2 (B ++ r ++ [i]) := by
      rw [← List.append_assoc, gift_snoc]
      show (gift z τ (B ++ r)).rim.child _ _ _ = _
      unfold S48.Rim.child
      rw [e1]
    by_cases hp : 0 < sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1
    · rw [ite_eq_left hp] at e; rw [e] at h; exact absurd h.symm hne
    · rw [ite_eq_right hp] at e
      rcases P1946.pass_cases (gift z τ (B ++ r)).rim (P650.path (smp z τ (B ++ r))) j (B ++ r ++ [i]) with ⟨-, P⟩ | ⟨-, P⟩
      · rw [← e] at P
        exact ⟨_, T.next N e1 (lt_of_le_of_ne (not_lt.1 hp) e7.2.2) P⟩
      · rw [P] at e; rw [e] at h; exact absurd h.symm hne

theorem down_of (N : Nodes (z,τ)) (hB : P1854.Born z τ B) : ∀ r i c, Fresh z τ B r i → piece (smp z τ (B ++ r)) i = some c → ∃ j k c',
    (rayAt z τ B j).exploration.offspring k = some c' ∧ NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' ∧
      S10.childDomain c' = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧ S44.cutConst 0 c' = S44.cutConst 0 c := by
  intro r i c hF hc
  obtain ⟨s, T⟩ := trk_all N hB r hF.1
  obtain ⟨j, c₁, e1, -⟩ := exists_piece (N.step (B ++ r)) i
  obtain ⟨c', a1, a2, a3, a4⟩ := T.cell N e1 hc
  obtain ⟨n, b1, -⟩ := P1864.component_spec a1
  exact ⟨_, n, c', b1, a4.2 hF, a2, a3⟩

/-! ### Up -/

/-- What is to be found for a piece of a ray. -/
def Found (z : Germ) (τ : Tape) (B : List ℕ) (c' : S05.PinchDisk S05.D) : Prop := ∃ r i c, Fresh z τ B r i ∧ piece (smp z τ (B ++ r)) i = some c ∧
  S10.childDomain c' = rel z τ B (r ++ [i]) '' Metric.ball 0 1 ∧ S44.cutConst 0 c' = S44.cutConst 0 c

/-- A piece of the branch to the first target. -/
theorem Trk.found_first (T : Trk z τ B r s) (N : Nodes (z,τ)) {t : ℝ≥0} {a : Side} {c' : S05.PinchDisk S05.D} (hs : s < t)
    (hJ : IsJump (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) (t,a))
    (hc : jumpComponent (rayAt z τ B ((gift z τ (B ++ r)).first τ.1)) t a = some c') (hn : NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c') : Found z τ B c' := by
  obtain ⟨u, rfl, hu⟩ := (P1946.later_iff (T.main N) T.inv_pos a).1 ⟨hJ, hs⟩
  obtain ⟨n, hn'⟩ := ((P142.isJumpEnumeration.2 _).1 (u,a)).1 hu
  obtain ⟨i, rfl⟩ := P660.bySize_onto (N.step (B ++ r)).regular.2.1 (N.rank (B ++ r)).1 (n := n) (Option.isSome_iff_exists.2 ⟨_, hn'⟩)
  obtain ⟨j, c, e1, e2, -⟩ := exists_piece (N.step (B ++ r)) i
  obtain rfl : j = (u,a) := Option.some.inj (e1.symm.trans hn')
  obtain ⟨c₂, a1, a2, a3, a4⟩ := T.cell N e1 e2
  obtain rfl : c₂ = c' := Option.some.inj (a1.symm.trans hc)
  exact ⟨r, i, c, a4.1 hn, e2, a2, a3⟩

/-- The heights over which the first branch jumps, in units of the birth. -/
theorem Trk.height_own (T : Trk z τ B r s) (g k : ℕ) (a : Side) :
    (gift z τ (B ++ r)).rim.rate⁻¹ * height ((gift z τ (B ++ r)).place τ.1 g) ((gift z τ (B ++ r)).place τ.1 k) a = height (τ.1 B (g+1)) (τ.1 B (k+1)) a := by
  have h1 := T.own (τ.1 B (g+1)); have h2 := T.own (τ.1 B (k+1))
  rw [T.place, T.place]
  cases a <;> simp only [height, mul_sub, h1, h2] <;> ring

/-- The closing point of a piece, on a rim on which the target has the position y. -/
def closing (v : CornerPath) (t : ℝ≥0) (y : ℝ) : Side → ℝ | .left => y - sideLeft v .left t | .right => y + sidePath v .right t

/-- **At the fork the other branch cuts off a piece of the old rim.** -/
theorem fork_side {v v' : CornerPath} {t : ℝ≥0} {a : Side} {x y ρ : ℝ} (ht : 0 < t) (hp : 0 < sidePath v a t) (h0 : ∀ b q, 0 ≤ sidePath v b q)
    (hinc : ∀ q < t, sidePath v' .left q - x = sidePath v .left q - y ∧ sidePath v' .right q + x = sidePath v .right q + y)
    (hl : sidePath v' .left t = x - closing v t y a)
    (hr : sidePath v' .right t = ρ - x + closing v t y a)
    (hρ : ρ = sideLeft v a t - sidePath v a t) :
    ∃ b, b ≠ a ∧ sidePath v' b t < S48.lowest v' b t := by
  cases a
  · refine ⟨.right, by simp, lt_of_lt_of_le (b := y - x) ?_ (le_csInf ⟨_, 0, ht, rfl⟩ ?_)⟩
    · rw [hr, hρ]; dsimp only [closing]; linarith
    · rintro _ ⟨q, hq, rfl⟩
      linarith [(hinc q hq).2, h0 .right q]
  · refine ⟨.left, by simp, lt_of_lt_of_le (b := x - y) ?_ (le_csInf ⟨_, 0, ht, rfl⟩ ?_)⟩
    · rw [hl]; dsimp only [closing]; linarith
    · rintro _ ⟨q, hq, rfl⟩
      linarith [(hinc q hq).1, h0 .left q]

theorem found (N : Nodes (z,τ)) (m : ℕ) : ∀ r s, Trk z τ B r s → ∀ k, (gift z τ (B ++ r)).Left τ.1 k → k - (gift z τ (B ++ r)).first τ.1 ≤ m →
    ∀ t a c', s < t → IsJump (branchPath (rayAt z τ B k)) (t,a) → jumpComponent (rayAt z τ B k) t a = some c' →
      NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' → Found z τ B c' := by
  induction m with
  | zero =>
    intro r s T k hk hm t a c' hs hJ hc hn
    obtain rfl : k = (gift z τ (B ++ r)).first τ.1 := le_antisymm (by omega) (first_le hk)
    exact T.found_first N hs hJ hc hn
  | succ m ih =>
    intro r s T k hk hm t a c' hs hJ hc hn
    by_cases hkg : k = (gift z τ (B ++ r)).first τ.1
    · subst hkg; exact T.found_first N hs hJ hc hn
    set g := (gift z τ (B ++ r)).first τ.1 with hg
    obtain ⟨⟨u, b⟩, hu, m1, m2⟩ := N.met (B ++ r) k hk hkg
    have F := N.step (B ++ r)
    set v := P650.path (smp z τ (B ++ r)) with hv
    set ρ := (gift z τ (B ++ r)).rim.rate⁻¹ with hρ
    have hρ0 : 0 < ρ := T.inv_pos
    have hh : ρ * height (smp z τ (B ++ r)).1.2.1 ((gift z τ (B ++ r)).place τ.1 k) b = height (τ.1 B (g+1)) (τ.1 B (k+1)) b := T.height_own g k b
    have k1 := T.left_iff.1 hk
    have k2 := T.left_iff.1 (first_left N (B ++ r))
    have hJ0 : IsJump (branchPath (rayAt z τ B g)) (clk ρ s u,b) := (P1946.jump_iff (T.main N) T.inv_pos b hu.1).2 hu
    have sd : ∀ a q, sidePath (branchPath (rayAt z τ B g)) a (clk ρ s q) = ρ * sidePath v a q := P1946.side (T.main N)
    have p1 : sidePath (branchPath (rayAt z τ B g)) b (clk ρ s u) < height (τ.1 B (g+1)) (τ.1 B (k+1)) b := by
      rw [sd, ← hh]; exact mul_lt_mul_of_pos_left m1 hρ0
    have p2 : height (τ.1 B (g+1)) (τ.1 B (k+1)) b < S48.lowest (branchPath (rayAt z τ B g)) b (clk ρ s u) := by
      obtain ⟨l1, l2⟩ := T.lowest N hu.1
      have h3 := mul_lt_mul_of_pos_left m2 hρ0
      rw [hh] at h3
      cases b
      · rw [l1]; exact lt_min (by simp only [height]; linarith [k1.1]) h3
      · rw [l2]; exact lt_min (by simp only [height]; linarith [k1.2]) h3
    obtain ⟨A1, A2⟩ := (N.rays B).pair g k (Ne.symm hkg) b _ hJ0 p1 p2
    rcases lt_trichotomy t (clk ρ s u) with hlt | heq | hgt
    · -- before the fork
      obtain ⟨c'', b1, b2, b3, b4⟩ := A2 t hlt a c' hJ hc
      obtain ⟨-, -, -, s1⟩ := P1864.component_spec hc
      obtain ⟨-, -, -, s2⟩ := P1864.component_spec b1
      have hd : S10.childDomain c'' = S10.childDomain c' := by unfold S10.childDomain; rw [b2]
      have hn' : NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c'' := by unfold NewPiece at hn ⊢; rw [hd, b3]; exact hn
      obtain ⟨r', i, c, f1, f2, f3, f4⟩ := T.found_first N hs b4 b1 hn'
      exact ⟨r', i, c, f1, f2, by rw [← hd]; exact f3, (same_const b3.symm (s1.trans s2.symm)).trans f4⟩
    all_goals
      -- the child
      have hneg : sideJump v b u < 0 := by
        have h1 := P1946.lowest_left (P1946.path_ok F) b hu.1
        unfold sideJump
        have h2 : sidePath v b u < S48.lowest v b u := m1.trans m2
        linarith
      obtain ⟨n, hn'⟩ := ((P142.isJumpEnumeration.2 _).1 (u,b)).1 hu
      obtain ⟨i, rfl⟩ := P660.bySize_onto F.regular.2.1 (N.rank (B ++ r)).1 (n := n) (Option.isSome_iff_exists.2 ⟨_, hn'⟩)
      have hw := (T.window_iff N (j := (u,b)) hu.1).2 (p1.trans p2)
      have P : Passed (gift z τ (B ++ r)).rim (gift z τ (B ++ (r ++ [i]))).rim v (u,b) := by
        have e : (gift z τ (B ++ (r ++ [i]))).rim = (gift z τ (B ++ r)).rim.pass v u b (B ++ r ++ [i]) := by
          rw [← List.append_assoc, gift_snoc]
          show (gift z τ (B ++ r)).rim.child _ _ _ = _
          unfold S48.Rim.child
          rw [hn']; exact ite_eq_right hneg.not_gt
        rw [e]
        rcases P1946.pass_cases (gift z τ (B ++ r)).rim v (u,b) (B ++ r ++ [i]) with ⟨-, P⟩ | ⟨h, -⟩
        · exact P
        · exact absurd hw h
      have T' := T.next N hn' hneg P
      have e0 := T.own (τ.1 B (g + 1))
      rw [hg, ← T.begin N, ← hg] at e0
      have hk' : (gift z τ (B ++ (r ++ [i]))).Left τ.1 k := by
        rw [T'.left_iff, P.lo, P.hi, mem_Ioo, max_lt_iff, lt_min_iff, T.back, T.back]
        rw [sd] at p1
        have p3 := mul_lt_mul_of_pos_left m2 hρ0
        rw [hh] at p3
        clear hJ0 A1 A2
        cases b
        · dsimp only [height] at p1 p3 ⊢
          rw [mul_sub, mul_sub]
          exact ⟨⟨k1.1, by linarith⟩, k1.2, by linarith⟩
        · dsimp only [height] at p1 p3 ⊢
          rw [mul_add, mul_add]
          exact ⟨⟨k1.1, by linarith⟩, k1.2, by linarith⟩
    · subst heq
      exfalso
      have Sk := (N.rays B).start k
      have Sg := (N.rays B).start g
      have i1 : sidePath (branchPath (rayAt z τ B k)) .left 0 = τ.1 B (k+1) := Sk.init .left
      have i2 : sidePath (branchPath (rayAt z τ B k)) .right 0 = 1 - τ.1 B (k+1) := Sk.init .right
      have i3 : sidePath (branchPath (rayAt z τ B g)) .left 0 = τ.1 B (g+1) := Sg.init .left
      have i4 : sidePath (branchPath (rayAt z τ B g)) .right 0 = 1 - τ.1 B (g+1) := Sg.init .right
      obtain ⟨v1, v2⟩ := T'.value N hk'
      have o1 := T'.own (τ.1 B (k+1))
      rw [T'.place] at v1 v2
      have lf : ∀ a, sideLeft (branchPath (rayAt z τ B g)) a (clk ρ s u) = ρ * sideLeft v a u := fun a => P1946.left (T.main N) T.inv_pos a hu.1
      have er : (gift z τ (B ++ (r ++ [i]))).rim.rate⁻¹ = ρ * |sideJump v b u| := by rw [P.rate, inv_div, hρ]; ring
      have eo := P.origin
      rw [T.back] at eo
      have hpos : 0 < sidePath (branchPath (rayAt z τ B g)) b (clk ρ s u) := by
        have := Sg.regular.2.2.2.1 _ hJ0.2.1
        cases b
        exacts [this.1, this.2]
      obtain ⟨b', hb', hlow⟩ := fork_side (v := branchPath (rayAt z τ B g)) (v' := branchPath (rayAt z τ B k)) (x := τ.1 B (k+1)) (y := τ.1 B (g+1))
        (ρ := (gift z τ (B ++ (r ++ [i]))).rim.rate⁻¹) hJ0.1 hpos (side_nn Sg) (fun q hq => by
          have h1 : sidePath (branchPath (rayAt z τ B k)) .left q - sidePath (branchPath (rayAt z τ B k)) .left 0 =
            sidePath (branchPath (rayAt z τ B g)) .left q - sidePath (branchPath (rayAt z τ B g)) .left 0 := A1 q hq .left
          have h2 : sidePath (branchPath (rayAt z τ B k)) .right q - sidePath (branchPath (rayAt z τ B k)) .right 0 =
            sidePath (branchPath (rayAt z τ B g)) .right q - sidePath (branchPath (rayAt z τ B g)) .right 0 := A1 q hq .right
          rw [i1, i3] at h1; rw [i2, i4] at h2
          exact ⟨h1, by linarith⟩) (by
          rw [v1, o1, eo]
          clear hJ0 A1 A2 hpos m1 m2 hh p1 p2 hw P hu hneg
          cases b <;> dsimp only [closing] <;> first | rw [lf, mul_sub] | rw [sd, mul_add]
          all_goals linarith) (by
          rw [v2, mul_sub, o1, eo, mul_one]
          clear hJ0 A1 A2 hpos m1 m2 hh p1 p2 hw P hu hneg
          cases b <;> dsimp only [closing] <;> first | rw [lf, mul_sub] | rw [sd, mul_add]
          all_goals linarith) (by
          rw [er, lf, sd, abs_of_neg hneg]; unfold sideJump; ring)
      have hjn : sideJump (branchPath (rayAt z τ B k)) b' (clk ρ s u) < 0 := by
        have := low_left Sk b' hJ0.1
        unfold sideJump
        change S48.lowest (branchPath (rayAt z τ B k)) b' _ ≤ sideLeft (branchPath (rayAt z τ B k)) b' _ at this
        linarith
      have hab : a = b' := by
        by_contra hne
        have h7 := Sk.regular.2.2.2.2.2.2 (clk ρ s u)
        have h8 := hJ.2.2
        cases a <;> cases b'
        · exact hne rfl
        · exact h7.elim (fun h => h8 h) fun h => hjn.ne h
        · exact h7.elim (fun h => hjn.ne h) fun h => h8 h
        · exact hne rfl
      subst hab
      rcases (new_iff N hc).1 hn with h | h
      · obtain ⟨n', b1, b2, b3⟩ := P1864.component_spec hc
        obtain ⟨a', c1, -, -, c4⟩ := Sk.matched.1 n' c' b1
        obtain rfl : a' = a := P230.toBool_inj (c1.trans b3)
        rw [b2] at c4
        exact absurd (c4.1 h) hjn.not_gt
      · exact h hlow
    · refine ih _ _ T' k hk' ?_ t a c' hgt hJ hc hn
      have h1 := first_left N (B ++ (r ++ [i]))
      obtain ⟨-, h2, h3⟩ := T.child_left N P h1
      have h4 := first_le h2
      have h5 : g < (gift z τ (B ++ (r ++ [i]))).first τ.1 := lt_of_le_of_ne h4 (Ne.symm h3)
      omega

theorem up_of (N : Nodes (z,τ)) (hB : P1854.Born z τ B) : ∀ j k c', (rayAt z τ B j).exploration.offspring k = some c' →
    NewPiece (birthDisk (gift z τ B).disk (τ.1 B 0)).2 c' → Found z τ B c' := by
  intro j k c' hk hn
  have M := ((N.rays B).start j).matched
  obtain ⟨a, a1, a2, -⟩ := M.1 k c' hk
  have hl : (gift z τ (B ++ [])).Left τ.1 j := by
    rw [(trk_nil N hB).left_iff, List.append_nil, born_whole hB]; exact N.unit _ _
  exact found N _ [] 0 (trk_nil N hB) j hl le_rfl c'.time a c' a2.1 a2 (P474.jumpComponent_of_offspring M hk a1.symm) hn

theorem family_of (N : Nodes (z,τ)) (hB : P1854.Born z τ B) : Family z τ B := ⟨down_of N hB, up_of N hB⟩

end CriticalFK.P1975
