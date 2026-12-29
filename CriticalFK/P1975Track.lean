import CriticalFK.P1975Defs
import CriticalFK.P1946Pass

/-! P1975: **the invariant**: below a birth B the rays to ALL targets which are left at `B ++ r` go on as the rays of the address; start and one step
(compare `P1946.pass_track`, which speaks of the callers of a scene). Lengths count in units of the whole rim of B. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open S07 P1854 P1944
open S48 (Rim lowest bySize)
open P1946 (Sides clk Passed)

variable {z : Germ} {τ : Tape} {B r : List ℕ} {s : ℝ≥0}

structure Trk (z : Germ) (τ : Tape) (B r : List ℕ) (s : ℝ≥0) : Prop where
  birth : (gift z τ (B ++ r)).rim.birth = B
  rate : 0 < (gift z τ (B ++ r)).rim.rate
  follows : ∀ j, (gift z τ (B ++ r)).Left τ.1 j → Follows (gift z τ (B ++ r)).rim.rate⁻¹ (rel z τ B r) id s
    (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 j)) (rayAt z τ B j)
  sides : Sides (fun j => branchPath (rayAt z τ B j)) (fun j => τ.1 B (j+1)) 1 (gift z τ (B ++ r)).rim s

theorem exists_left (N : Nodes (z,τ)) (a : List ℕ) : ∃ j, (gift z τ a).Left τ.1 j := by
  obtain ⟨h1, h2, h3⟩ := P1946.gift_window z τ a
  exact N.dense _ _ _ h1 h2 h3

theorem first_left (N : Nodes (z,τ)) (a : List ℕ) : (gift z τ a).Left τ.1 ((gift z τ a).first τ.1) := by
  have h : ∃ j, τ.1 (gift z τ a).rim.birth (j+1) ∈ Ioo (gift z τ a).rim.lo (gift z τ a).rim.hi := exists_left N a
  have e : (gift z τ a).first τ.1 = Nat.find h := dite_eq_left h
  unfold Gift.Left
  rw [e]; exact Nat.find_spec h

theorem first_le {a : List ℕ} {j : ℕ} (hj : (gift z τ a).Left τ.1 j) : (gift z τ a).first τ.1 ≤ j := by
  have h : ∃ j, τ.1 (gift z τ a).rim.birth (j+1) ∈ Ioo (gift z τ a).rim.lo (gift z τ a).rim.hi := ⟨j, hj⟩
  have e : (gift z τ a).first τ.1 = Nat.find h := dite_eq_left h
  rw [e]; exact Nat.find_min' h hj

theorem gift_congr {a b : List ℕ} (h : a = b) : gift z τ a = gift z τ b := by rw [h]

/-- **The start.** -/
theorem trk_nil (N : Nodes (z,τ)) (hB : Born z τ B) : Trk z τ B [] 0 := by
  have w : (gift z τ B).rim = Rim.whole B := born_whole hB
  have hl : ∀ j, (gift z τ B).Left τ.1 j := fun j => by unfold Gift.Left; rw [w]; exact N.unit _ _
  have hs : (gift z τ B).start τ.1 B = birthDisk (gift z τ B).disk (τ.1 B 0) := ite_eq_left hB
  have hp : ∀ j, (gift z τ B).place τ.1 j = τ.1 B (j+1) := fun j => by
    unfold Gift.place; rw [w]; simp [Rim.own, Rim.whole]
  have R : ∀ j, RayFacts (birthDisk (gift z τ B).disk (τ.1 B 0)) (gift z τ B).field (τ.1 B (j+1)) (gift z τ B).size := fun j => by
    have := N.ray B j (hl j)
    change RayFacts ((gift z τ B).start τ.1 B) (gift z τ B).field ((gift z τ B).place τ.1 j) (gift z τ B).size at this
    rwa [hs, hp] at this
  have b1 : ∀ j, sidePath (branchPath (rayAt z τ B j)) .left 0 = τ.1 B (j+1) := fun j => (R j).begins.1
  have b2 : ∀ j, sidePath (branchPath (rayAt z τ B j)) .right 0 = 1 - τ.1 B (j+1) := fun j => (R j).begins.2
  have I0 : Iic (0:ℝ≥0) = {0} := by ext t; simp
  refine ⟨?_, ?_, fun j hj => ?_, ?_⟩
  · rw [List.append_nil]; exact hB
  · rw [List.append_nil, w]; exact one_pos
  · rw [List.append_nil, hs, hp, w, rel_nil]
    have e : ∀ u : ℝ≥0, 0 + Real.toNNReal (1:ℝ)⁻¹ * u = u := fun u => by simp
    show Follows (1:ℝ)⁻¹ id id 0 (rayAt z τ B j) (rayAt z τ B j)
    refine ⟨by simp, fun a u => by rw [e]; simp, fun u a _ => by rw [e], fun u a c hu hc => ⟨c, by rw [e]; exact hc, ?_, ?_, rfl⟩⟩
    · obtain ⟨_, -, h, -⟩ := (R j).units.parts u a c hu hc; exact h
    · obtain ⟨_, -, h, -⟩ := (R j).units.parts u a c hu hc; exact h
  · rw [List.append_nil, w]
    refine ⟨fun i k _ _ t ht => ?_, fun i _ => ?_, fun i _ => ?_⟩
    · obtain rfl : t = 0 := le_antisymm ht zero_le
      simp only [b1, b2]
      constructor <;> ring
    · rw [I0, image_singleton, b1]; simp [Rim.whole]
    · rw [I0, image_singleton, b2]; simp [Rim.whole]

section
variable (T : Trk z τ B r s)
include T

theorem Trk.left_iff {j : ℕ} : (gift z τ (B ++ r)).Left τ.1 j ↔ τ.1 B (j+1) ∈ Ioo (gift z τ (B ++ r)).rim.lo (gift z τ (B ++ r)).rim.hi := by
  unfold Gift.Left; rw [T.birth]
theorem Trk.place (j : ℕ) : (gift z τ (B ++ r)).place τ.1 j = (gift z τ (B ++ r)).rim.own (τ.1 B (j+1)) := by
  unfold Gift.place; rw [T.birth]
theorem Trk.inv_pos : 0 < (gift z τ (B ++ r)).rim.rate⁻¹ := _root_.inv_pos.2 T.rate
theorem Trk.unit : (1:ℝ) = (gift z τ (B ++ r)).rim.rate⁻¹ * (gift z τ (B ++ r)).rim.rate := (inv_mul_cancel₀ T.rate.ne').symm

/-- The branch to the first target. -/
theorem Trk.main (N : Nodes (z,τ)) : Follows (gift z τ (B ++ r)).rim.rate⁻¹ (rel z τ B r) id s (P650.br (smp z τ (B ++ r)))
    (rayAt z τ B ((gift z τ (B ++ r)).first τ.1)) := T.follows _ (first_left N _)

theorem Trk.begin (N : Nodes (z,τ)) : sidePath (P650.path (smp z τ (B ++ r))) .left 0 =
    (gift z τ (B ++ r)).rim.own (τ.1 B ((gift z τ (B ++ r)).first τ.1 + 1)) := (N.step (B ++ r)).target.trans (T.place _)

theorem Trk.own (y : ℝ) : (gift z τ (B ++ r)).rim.rate⁻¹ * (gift z τ (B ++ r)).rim.own y = y - (gift z τ (B ++ r)).rim.origin := by
  have := P1946.own_mul T.unit y; rwa [one_mul, one_mul] at this
theorem Trk.back (q : ℝ) : (gift z τ (B ++ r)).rim.back q = (gift z τ (B ++ r)).rim.rate⁻¹ * q + (gift z τ (B ++ r)).rim.origin := by
  have := P1946.back_mul T.rate T.unit q; rwa [one_mul, one_mul] at this

/-- Values of the sides at the time of the address. -/
theorem Trk.value (N : Nodes (z,τ)) {j : ℕ} (hj : (gift z τ (B ++ r)).Left τ.1 j) :
    sidePath (branchPath (rayAt z τ B j)) .left s = (gift z τ (B ++ r)).rim.rate⁻¹ * (gift z τ (B ++ r)).place τ.1 j ∧
    sidePath (branchPath (rayAt z τ B j)) .right s = (gift z τ (B ++ r)).rim.rate⁻¹ * (1 - (gift z τ (B ++ r)).place τ.1 j) := by
  obtain ⟨b1, b2⟩ := (N.ray (B ++ r) j hj).begins
  have h1 := P1946.side (T.follows j hj) .left 0
  have h2 := P1946.side (T.follows j hj) .right 0
  rw [P1946.clk_zero] at h1 h2
  exact ⟨h1.trans (congrArg _ b1), h2.trans (congrArg _ b2)⟩

theorem Trk.place_unit (N : Nodes (z,τ)) {j : ℕ} (hj : (gift z τ (B ++ r)).Left τ.1 j) : (gift z τ (B ++ r)).place τ.1 j ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := T.value N hj
  have hk := T.left_iff.1 hj
  have m1 := (T.sides.left j hk).1 (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  have m2 := (T.sides.right j hk).1 (mem_image_of_mem _ (mem_Iic.2 le_rfl))
  rw [h1] at m1; rw [h2] at m2
  have p1 : (0:ℝ) < 1 * (τ.1 B (j+1) - (gift z τ (B ++ r)).rim.lo) := by linarith [hk.1]
  have p2 : (0:ℝ) < 1 * ((gift z τ (B ++ r)).rim.hi - τ.1 B (j+1)) := by linarith [hk.2]
  exact ⟨pos_of_mul_pos_right (p1.trans_le m1) T.inv_pos.le, by linarith [pos_of_mul_pos_right (p2.trans_le m2) T.inv_pos.le]⟩

/-- The lowest values of the branch to the first target before a later time. -/
theorem Trk.lowest (N : Nodes (z,τ)) {t : ℝ≥0} (ht : 0 < t) :
    S48.lowest (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) .left (clk (gift z τ (B ++ r)).rim.rate⁻¹ s t) =
      min (τ.1 B ((gift z τ (B ++ r)).first τ.1 + 1) - (gift z τ (B ++ r)).rim.lo) ((gift z τ (B ++ r)).rim.rate⁻¹ * S48.lowest (P650.path (smp z τ (B ++ r))) .left t) ∧
    S48.lowest (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) .right (clk (gift z τ (B ++ r)).rim.rate⁻¹ s t) =
      min ((gift z τ (B ++ r)).rim.hi - τ.1 B ((gift z τ (B ++ r)).first τ.1 + 1)) ((gift z τ (B ++ r)).rim.rate⁻¹ * S48.lowest (P650.path (smp z τ (B ++ r))) .right t) := by
  obtain ⟨h1, h2⟩ := P1946.glb_jump T.sides (P1946.path_ok (N.step (B ++ r))) T.inv_pos (T.left_iff.1 (first_left N _))
    (fun a u => P1946.side (T.main N) a u) ht
  rw [one_mul] at h1 h2
  have h0 : 0 < clk (gift z τ (B ++ r)).rim.rate⁻¹ s t := lt_of_le_of_lt zero_le ((P1946.clk_lt (t := s) T.inv_pos).2 ht)
  exact ⟨h1.csInf_eq ⟨_, 0, h0, rfl⟩, h2.csInf_eq ⟨_, 0, h0, rfl⟩⟩

/-- **The window of a piece in heights.** -/
theorem Trk.window_iff (N : Nodes (z,τ)) {j : ℝ≥0 × Side} (ht : 0 < j.1) :
    P1946.wLo (gift z τ (B ++ r)).rim (P650.path (smp z τ (B ++ r))) j < P1946.wHi (gift z τ (B ++ r)).rim (P650.path (smp z τ (B ++ r))) j ↔
      sidePath (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) j.2 (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j.1) <
        S48.lowest (branchPath (rayAt z τ B ((gift z τ (B ++ r)).first τ.1))) j.2 (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j.1) := by
  obtain ⟨l1, l2⟩ := T.lowest N ht
  have hp := P1946.path_ok (N.step (B ++ r))
  have hg := T.left_iff.1 (first_left N (B ++ r))
  have e0 := T.own (τ.1 B ((gift z τ (B ++ r)).first τ.1 + 1))
  rw [← T.begin N] at e0
  have hs := P1946.side (T.main N) j.2 j.1
  have n1 := mul_nonneg T.inv_pos.le (P1946.lowest_nonneg hp .left ht)
  have n2 := mul_nonneg T.inv_pos.le (P1946.lowest_nonneg hp .right ht)
  have n3 := mul_nonneg T.inv_pos.le (hp.nonneg j.2 j.1)
  rw [hs]
  obtain ⟨t, a⟩ := j
  unfold P1946.wLo P1946.wHi
  cases a <;> dsimp only at * <;> first | rw [l1] | rw [l2]
  all_goals
    simp only [T.back, mul_sub, mul_add, max_lt_iff, lt_min_iff]
    change _ ↔ (gift z τ (B ++ r)).rim.rate⁻¹ * sidePath (P650.path (smp z τ (B ++ r))) _ t < _ ∧
      (gift z τ (B ++ r)).rim.rate⁻¹ * sidePath (P650.path (smp z τ (B ++ r))) _ t < _
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hg.1, hg.2]

end

/-! ### One step -/

section
variable (T : Trk z τ B r s) (N : Nodes (z,τ)) {i : ℕ} {j : ℝ≥0 × Side}
include T N

theorem Trk.child_left (P : Passed (gift z τ (B ++ r)).rim (gift z τ (B ++ (r ++ [i]))).rim (P650.path (smp z τ (B ++ r))) j) {k : ℕ}
    (hk : (gift z τ (B ++ (r ++ [i]))).Left τ.1 k) : τ.1 B (k+1) ∈ Ioo (gift z τ (B ++ (r ++ [i]))).rim.lo (gift z τ (B ++ (r ++ [i]))).rim.hi ∧
      (gift z τ (B ++ r)).Left τ.1 k ∧ k ≠ (gift z τ (B ++ r)).first τ.1 := by
  have h1 := hk
  unfold Gift.Left at h1
  rw [P.birth, T.birth] at h1
  have hp := P1946.path_ok (N.step (B ++ r))
  refine ⟨h1, T.left_iff.2 ⟨((le_max_left _ _).trans_eq P.lo.symm).trans_lt h1.1, h1.2.trans_le (P.hi.le.trans (min_le_left _ _))⟩, fun e => ?_⟩
  have e0 := T.own (τ.1 B (k + 1))
  rw [e, ← T.begin N] at e0
  rw [P.lo, P.hi, mem_Ioo, max_lt_iff, lt_min_iff, T.back, T.back, e] at h1
  have a1 := mul_nonneg T.inv_pos.le (hp.nonneg .left j.1); have a2 := mul_nonneg T.inv_pos.le (hp.nonneg .right j.1)
  obtain ⟨t, a⟩ := j
  cases a
  · have h2 := h1.2.2
    dsimp only at h2 a1
    rw [mul_sub] at h2; linarith
  · have h2 := h1.1.2
    dsimp only at h2 a2
    rw [mul_add] at h2; linarith

/-- **A piece with targets left.** -/
theorem Trk.next (hj : jumpEnumeration (P650.path (smp z τ (B ++ r))) (bySize (P650.path (smp z τ (B ++ r))) i) = some j)
    (hn : sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1 < 0)
    (P : Passed (gift z τ (B ++ r)).rim (gift z τ (B ++ (r ++ [i]))).rim (P650.path (smp z τ (B ++ r))) j) :
    Trk z τ B (r ++ [i]) (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j.1) := by
  have ea : B ++ (r ++ [i]) = B ++ r ++ [i] := (List.append_assoc ..).symm
  have hJ : IsJump (P650.path (smp z τ (B ++ r))) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨_, hj⟩
  have F := N.step (B ++ r)
  have hp := P1946.path_ok F
  have hz : 0 < |sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1| := abs_pos.2 hn.ne
  have r' : 0 < (gift z τ (B ++ (r ++ [i]))).rim.rate := by rw [P.rate]; exact div_pos T.rate hz
  have bb : (gift z τ (B ++ (r ++ [i]))).rim.birth = B := P.birth.trans T.birth
  have nb : ¬ (gift z τ (B ++ (r ++ [i]))).rim.birth = B ++ (r ++ [i]) := fun h => by
    rw [bb] at h; have := congrArg List.length h; simp at this
  have el : (gift z τ (B ++ (r ++ [i]))).rim.rate⁻¹ = (gift z τ (B ++ r)).rim.rate⁻¹ * |sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1| := by
    rw [P.rate, inv_div]; ring
  have dd : (gift z τ (B ++ (r ++ [i]))).disk = P650.dsk (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i) := by rw [ea, gift_snoc]; rfl
  have df : (gift z τ (B ++ (r ++ [i]))).field = P650.fld (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i) := by rw [ea, gift_snoc]; rfl
  have ds : (gift z τ (B ++ (r ++ [i]))).start τ.1 (B ++ (r ++ [i])) = P650.dsk (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i) :=
    (ite_eq_right nb).trans dd
  have dp : ∀ k, (gift z τ (B ++ (r ++ [i]))).place τ.1 k = (gift z τ (B ++ (r ++ [i]))).rim.own (τ.1 B (k+1)) := fun k => by unfold Gift.place; rw [bb]
  have old : ∀ k, (gift z τ (B ++ (r ++ [i]))).Left τ.1 k → _ := fun k hk => T.child_left N P hk
  have fork : ∀ k, (gift z τ (B ++ (r ++ [i]))).Left τ.1 k →
      Follows |sideJump (P650.path (smp z τ (B ++ r))) j.2 j.1| (P650.cht (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i)) id j.1
      (ray ((gift z τ (B ++ (r ++ [i]))).start τ.1 (B ++ (r ++ [i]))) (gift z τ (B ++ (r ++ [i]))).field ((gift z τ (B ++ (r ++ [i]))).place τ.1 k))
      (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 k)) ∧
      ∀ a, ∀ t < j.1, sidePath (branchPath (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 k))) a t -
        sidePath (branchPath (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 k))) a 0 =
        sidePath (P650.path (smp z τ (B ++ r))) a t - sidePath (P650.path (smp z τ (B ++ r))) a 0 := fun k hk => by
    obtain ⟨o1, o2, o3⟩ := old k hk
    obtain ⟨f1, f2, f3⟩ := P1946.fork_window T.rate P o1 (by rw [← T.place]; exact T.place_unit N o2)
    rw [← T.place] at f2 f3
    have h := N.fork (B ++ r) k o2 o3 _ j hj hn f1 f2
    rw [ds, df, dp, ← f3]
    exact h
  have foll : ∀ k, (gift z τ (B ++ (r ++ [i]))).Left τ.1 k → Follows (gift z τ (B ++ (r ++ [i]))).rim.rate⁻¹ (rel z τ B (r ++ [i])) id
      (clk (gift z τ (B ++ r)).rim.rate⁻¹ s j.1)
      (ray ((gift z τ (B ++ (r ++ [i]))).start τ.1 (B ++ (r ++ [i]))) (gift z τ (B ++ (r ++ [i]))).field ((gift z τ (B ++ (r ++ [i]))).place τ.1 k))
      (rayAt z τ B k) := fun k hk => by
    have hf : ∀ x ∈ Metric.closedBall (0:ℂ) 1, rel z τ B (r ++ [i]) x =
        rel z τ B r (P650.cht (smp z τ (B ++ r)) (bySize (P650.path (smp z τ (B ++ r))) i) x) := fun x hx => by
      rw [rel_snoc]; exact congrArg _ (step_eq F hx)
    rw [el]
    exact P1946.comp (T.follows k (old k hk).2.1) T.inv_pos hz (fork k hk).1 (fun u a hu => hf _ (P1946.trunk_ball (N.ray (B ++ (r ++ [i])) k hk) hu))
      fun x hx => hf x (Metric.ball_subset_closedBall hx)
  refine ⟨bb, r', foll, ?_⟩
  have g0 := T.begin N
  have g1 : sidePath (P650.path (smp z τ (B ++ r))) .right 0 = 1 - sidePath (P650.path (smp z τ (B ++ r))) .left 0 := by linarith [hp.one]
  refine P1946.sides_step (g := (gift z τ (B ++ r)).first τ.1) T.sides hp T.inv_pos T.rate one_pos T.unit (T.left_iff.1 (first_left N _)) g0
    (fun a u => P1946.side (T.main N) a u) hJ.1 hn P (fun k hk u hu => ?_) fun k hk => ?_
  · have hk' : (gift z τ (B ++ (r ++ [i]))).Left τ.1 k := by unfold Gift.Left; rw [bb]; exact hk
    obtain ⟨o1, o2, o3⟩ := old k hk'
    obtain ⟨b1, b2⟩ := (N.ray (B ++ r) k o2).begins
    have k1 := (fork k hk').2 .left u hu
    have k2 := (fork k hk').2 .right u hu
    have s1 := P1946.side (T.follows k o2) .left u
    have s2 := P1946.side (T.follows k o2) .right u
    have m1 := P1946.side (T.main N) .left u
    have m2 := P1946.side (T.main N) .right u
    have b1' : sidePath (branchPath (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 k))) .left 0 =
      (gift z τ (B ++ r)).place τ.1 k := b1
    have b2' : sidePath (branchPath (ray ((gift z τ (B ++ r)).start τ.1 (B ++ r)) (gift z τ (B ++ r)).field ((gift z τ (B ++ r)).place τ.1 k))) .right 0 =
      1 - (gift z τ (B ++ r)).place τ.1 k := b2
    rw [b1'] at k1; rw [b2'] at k2
    change _ = (gift z τ (B ++ r)).rim.rate⁻¹ * sidePath (P650.path (smp z τ (B ++ r))) .left u at m1
    change _ = (gift z τ (B ++ r)).rim.rate⁻¹ * sidePath (P650.path (smp z τ (B ++ r))) .right u at m2
    rw [s1, s2, m1, m2, eq_add_of_sub_eq k1, eq_add_of_sub_eq k2]
    have g3 := T.own (τ.1 B (k+1)); have g4 := T.own (τ.1 B ((gift z τ (B ++ r)).first τ.1 + 1))
    rw [g1, g0, T.place]
    constructor <;> nlinarith
  · have hk' : (gift z τ (B ++ (r ++ [i]))).Left τ.1 k := by unfold Gift.Left; rw [bb]; exact hk
    obtain ⟨b1, b2⟩ := (N.ray (B ++ (r ++ [i])) k hk').begins
    have s1 := P1946.side (foll k hk') .left 0
    have s2 := P1946.side (foll k hk') .right 0
    rw [P1946.clk_zero] at s1 s2
    rw [← el, ← dp]
    exact ⟨s1.trans (congrArg _ b1), s2.trans (congrArg _ b2)⟩
end

end CriticalFK.P1975
