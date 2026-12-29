import CriticalFK.P1946Track

/-! P1946: **the child number i** of an address, and its jump in the branch of the visit: `Cut`, and `Stays` against the window of `Rim.pass`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open K13 (depth arc)
open S48 (Rim lowest bySize)
open S04 (boundaryLabel boundaryCircle)

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {V : K13.Visit} {i : ℕ} {j : ℝ≥0 × Side} {c : S05.PinchDisk S05.D}

/-- The child number i. -/
abbrev sub (A : Adr) (i : ℕ) : Adr := (A.1,A.2 ++ [i])
/-- Path of the step at A, and the number of its jump number i by size. -/
abbrev pth (S : Scene) (τ : Tapes) (A : Adr) : CornerPath := P650.path (smpAt S τ A)
abbrev num (S : Scene) (τ : Tapes) (A : Adr) (i : ℕ) : ℕ := bySize (pth S τ A) i

theorem gift_sub (S : Scene) (τ : Tapes) (A : Adr) (i : ℕ) : giftAt S τ (sub A i) = (giftAt S τ A).child (smpAt S τ A) i (A.2 ++ [i]) := gift_snoc _ _ _ _

theorem kid_len (hj : jumpEnumeration (pth S τ A) (num S τ A i) = some j) :
    lenAt S τ (sub A i) = lenAt S τ A * |sideJump (pth S τ A) j.2 j.1| := by
  unfold lenAt
  rw [gift_sub, ← P660.jumpSize_eq hj]
  exact (mul_assoc _ _ _).symm

theorem kid_emb (h : P650.Fits (smpAt S τ A) (num S τ A i) c) {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    emb S τ (sub A i) z = emb S τ A (P650.cht (smpAt S τ A) (num S τ A i) z) := by
  rw [← P650.step_map h.cont hz]
  unfold emb
  rw [gift_sub]; rfl

theorem kid_rim (hj : jumpEnumeration (pth S τ A) (num S τ A i) = some j) : (giftAt S τ (sub A i)).rim =
    if 0 < sideJump (pth S τ A) j.2 j.1 then Rim.whole (A.2 ++ [i]) else (giftAt S τ A).rim.pass (pth S τ A) j.1 j.2 (A.2 ++ [i]) := by
  rw [gift_sub]
  show Rim.child _ _ _ _ = _
  unfold S48.Rim.child
  rw [hj]

theorem kid_plus (hj : jumpEnumeration (pth S τ A) (num S τ A i) = some j) :
    (giftAt S τ (sub A i)).plus = decide (0 < sideJump (pth S τ A) j.2 j.1) := by
  rw [gift_sub]
  show decide (positiveJump _ _) = _
  refine decide_eq_decide.2 ⟨?_, fun h => ⟨j, hj, h⟩⟩
  rintro ⟨k, hk, h⟩
  obtain rfl : j = k := Option.some.inj (hj.symm.trans hk)
  exact h

theorem kid_up (hj : jumpEnumeration (pth S τ A) (num S τ A i) = some j) :
    upAt S τ (sub A i) = decide (0 < sideJump (pth S τ A) j.2 j.1 ∧ j.2 = .right) := by
  unfold upAt
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
  rw [hj]

/-- The disk of the piece in its own chart. -/
theorem cht_ball {w : P650.Smp} {n : ℕ} (h : P650.pc w n = some c) : P650.cht w n '' Metric.ball 0 1 = c.chart '' Metric.ball 0 1 := by
  have e : P650.cht w n = c.chart ∘ P157.mv (P650.unit c,P650.dsk w n) := by unfold P650.cht; rw [h]
  have e1 : ∀ θ : S04.DiskAut, S04.autMap θ '' Metric.ball 0 1 = Metric.ball 0 1 := fun θ => P100.aut_image_D θ
  rw [e, image_comp, show P157.mv (P650.unit c,P650.dsk w n) = S04.autMap _ ∘ S04.autMap _ from rfl, image_comp, e1, e1]

theorem cht_into {w : P650.Smp} {n : ℕ} (h : P650.Fits w n c) : P650.cht w n '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := P1864.conf_ball h.conf

/-- The closing point is the root of the disk of the piece. -/
theorem cht_root {w : P650.Smp} {n : ℕ} (h : P650.Fits w n c) : P650.cht w n (P650.dsk w n).2 = c.image 0 := by
  have := h.label 0 ⟨le_rfl, zero_le_one⟩
  rwa [neg_zero, ite_self, P114.label_zero, zero_mul] at this

theorem root_circle (hN : NodesAt S τ) (A : Adr) : (giftAt S τ A).disk.2 ∈ boundaryCircle := by
  by_cases hb : BornAt S τ A
  · exact (born_good hN hb).2
  · obtain ⟨k, hk⟩ := exists_left hN A
    have h : ‖((giftAt S τ A).start (τ A.1).1 A.2).2‖ = 1 := (hN.ray A k hk).good.marks.1
    rwa [show (giftAt S τ A).start (τ A.1).1 A.2 = (giftAt S τ A).disk from ite_eq_right hb] at h

/-! ### The jump in the branch of the visit -/

theorem visit_size (T : Track S τ D A V) (hN : NodesAt S τ) {u : ℝ≥0} (hu : 0 < u) (a : Side) :
    V.size D.1 (clk (lenAt S τ A) V.start u,a) = lenAt S τ A * |sideJump (pth S τ A) a u| := by
  have h := jump (T.main hN) T.len a hu
  show |sideJump (branchPath (V.branch D.1)) a _| = _
  rw [h, abs_mul, abs_of_pos T.len]; rfl

theorem visit_later (T : Track S τ D A V) (hN : NodesAt S τ) (l : ℝ≥0 × Side) :
    V.Later D.1 l ↔ ∃ u, clk (lenAt S τ A) V.start u = l.1 ∧ IsJump (pth S τ A) (u,l.2) := later_iff (T.main hN) T.len l.2

theorem visit_cut (T : Track S τ D A V) (hN : NodesAt S τ) (hj : IsJump (pth S τ A) j)
    (h1 : {l | IsJump (pth S τ A) l ∧ |sideJump (pth S τ A) j.2 j.1| < |sideJump (pth S τ A) l.2 l.1|}.encard = i)
    (h2 : ∀ l, IsJump (pth S τ A) l → |sideJump (pth S τ A) l.2 l.1| = |sideJump (pth S τ A) j.2 j.1| → l = j) :
    V.Cut D.1 i (clk (lenAt S τ A) V.start j.1,j.2) := by
  have hr := T.len
  refine ⟨(visit_later T hN _).2 ⟨j.1, rfl, hj⟩, ?_, ?_⟩
  · rw [← h1]
    have e : {l | V.Later D.1 l ∧ V.size D.1 (clk (lenAt S τ A) V.start j.1,j.2) < V.size D.1 l} =
        (fun l : ℝ≥0 × Side => (clk (lenAt S τ A) V.start l.1,l.2)) ''
          {l | IsJump (pth S τ A) l ∧ |sideJump (pth S τ A) j.2 j.1| < |sideJump (pth S τ A) l.2 l.1|} := by
      ext l
      constructor
      · rintro ⟨a1, a2⟩
        obtain ⟨u, hu, hl⟩ := (visit_later T hN l).1 a1
        obtain ⟨t, a⟩ := l
        obtain rfl : clk (lenAt S τ A) V.start u = t := hu
        rw [visit_size T hN hj.1, visit_size T hN hl.1, mul_lt_mul_iff_right₀ hr] at a2
        exact ⟨(u,a), ⟨hl, a2⟩, rfl⟩
      · rintro ⟨l, ⟨a1, a2⟩, rfl⟩
        refine ⟨(visit_later T hN _).2 ⟨l.1, rfl, a1⟩, ?_⟩
        rw [visit_size T hN hj.1, visit_size T hN a1.1, mul_lt_mul_iff_right₀ hr]; exact a2
    rw [e]
    refine InjOn.encard_image fun l _ k _ h => ?_
    have e1 : clk (lenAt S τ A) V.start l.1 = clk (lenAt S τ A) V.start k.1 := congrArg Prod.fst h
    refine Prod.ext ?_ (Prod.ext_iff.1 h).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact absurd e1 ((clk_lt hr).2 h3).ne
    · exact absurd e1 ((clk_lt hr).2 h3).ne'
  · intro l hl hs
    obtain ⟨u, hu, hl⟩ := (visit_later T hN l).1 hl
    obtain ⟨t, a⟩ := l
    obtain rfl : clk (lenAt S τ A) V.start u = t := hu
    rw [visit_size T hN hj.1, visit_size T hN hl.1] at hs
    rw [← h2 (u,a) hl (mul_left_cancel₀ hr.ne' hs)]

theorem back_add {R : Rim} (h : 0 < R.rate) (y q : ℝ) : R.back (R.own y + q) = y + q / R.rate := by
  unfold Rim.back Rim.own; field_simp; ring

theorem back_sub {R : Rim} (h : 0 < R.rate) (y q : ℝ) : R.back (R.own y - q) = y - q / R.rate := by
  rw [sub_eq_add_neg, back_add h, neg_div, ← sub_eq_add_neg]

/-- **The targets which stay on the piece** are those in the window of `Rim.pass`. -/
theorem visit_stays (T : Track S τ D A V) (hN : NodesAt S τ) (hj : 0 < j.1) (k : ℕ) :
    V.Stays D.1 (clk (lenAt S τ A) V.start j.1,j.2) k ↔ pos S τ A k ∈ Ioo (wLo (giftAt S τ A).rim (pth S τ A) j) (wHi (giftAt S τ A).rim (pth S τ A) j) := by
  obtain ⟨w1, w2, w3⟩ := gift_window (S.germ A.1) (τ A.1) A.2
  have hp := path_ok (hN.step A)
  have hg := T.goal_left hN
  have hu : ∀ k, pos S τ A k ∈ Ioo (0:ℝ) 1 := fun k => hN.unit _ _ _
  have sd : ∀ a u, V.len D.1 a (clk (lenAt S τ A) V.start u) = lenAt S τ A * sidePath (pth S τ A) a u := fun a u => side (T.main hN) a u
  obtain ⟨g1, g2⟩ := glb_jump (g := V.goal) (v := pth S τ A) T.sides hp T.len hg sd hj
  have ne : (Iio (clk (lenAt S τ A) V.start j.1)).Nonempty := ⟨V.start, by have := (clk_lt (t := V.start) T.len).2 hj; rwa [clk_zero] at this⟩
  have i1 : sInf (V.len D.1 .left '' Iio (clk (lenAt S τ A) V.start j.1)) = _ := g1.csInf_eq (ne.image _)
  have i2 : sInf (V.len D.1 .right '' Iio (clk (lenAt S τ A) V.start j.1)) = _ := g2.csInf_eq (ne.image _)
  have m : ∀ q, lenAt S τ A * q = whole S τ A * (q / (giftAt S τ A).rim.rate) := fun q => by
    unfold whole; have := T.rate.ne'; field_simp
  have st := main_start T hN
  obtain ⟨t, a⟩ := j
  unfold K13.Visit.Stays wLo wHi
  cases a <;> dsimp only at *
  · rw [i1, height_left T, sd, m, m, st, back_sub T.rate, back_sub T.rate]
    exact stays_left (whole_pos T) w1 w3 hg (hu k) (div_nonneg (hp.nonneg _ _) T.rate.le)
  · rw [i2, height_right T, sd, m, m, st, back_add T.rate, back_add T.rate]
    exact stays_right (whole_pos T) w1 w3 hg (hu k) (div_nonneg (hp.nonneg _ _) T.rate.le)

end CriticalFK.P1946
