import CriticalFK.P1943Match

/-! P1943: **from a place on the rim to a crossing**, and `ForkFacts` for one sample with a list of good properties. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07 S05 P933 P980
open S48 (Rim lowest)
open P231 (GoodNode)

section
variable {v : CornerPath} {t : ℝ≥0} {l p : ℝ}

theorem side_nonneg {v : CornerPath} (hR : CornerRegular v) (a : S07.Side) (t : ℝ≥0) : 0 ≤ sidePath v a t := by
  by_cases ht : (t : ℝ≥0∞) < v.1
  · have := hR.2.2.2.1 t ht
    cases a
    exacts [this.1.le, this.2.le]
  · have := hR.2.2.2.2.2.1 t (not_lt.1 ht)
    cases a
    · exact (congrArg Prod.fst this).ge
    · exact (congrArg Prod.snd this).ge

theorem lowest_le (h0 : ∀ a s, 0 ≤ sidePath v a s) (a : S07.Side) {s : ℝ≥0} (hs : s < t) : lowest v a t ≤ sidePath v a s :=
  csInf_le ⟨0, by rintro _ ⟨r, -, rfl⟩; exact h0 a r⟩ ⟨s, hs, rfl⟩

theorem lowest_left (h0 : ∀ a s, 0 ≤ sidePath v a s) (a : S07.Side) (ht : 0 < t) : lowest v a t ≤ sideLeft v a t := by
  have h1 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine ge_of_tendsto ((P164.coord_cadlag a v.2).tendsto_nhdsLT_leftLim t) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs using lowest_le h0 a hs

/-- The height of the position p on the side a. -/
def height (l p : ℝ) : S07.Side → ℝ | .left => l - p | .right => p - l

theorem side_height (l p : ℝ) (a : S07.Side) : S44.sideLabel (l,1-l) a (height l p a) = p := by
  cases a <;> simp [S44.sideLabel, height]

/-- **Rim and crossing.** -/
theorem rim_cross {a : S07.Side} (h0 : ∀ a s, 0 ≤ sidePath v a s) (hl : sidePath v .left 0 = l) (hj : IsJump v (t,a)) (hn : sideJump v a t < 0)
    (hb : ((Rim.whole []).pass v t a [0]).birth = [])
    (hp : p ∈ Ioo ((Rim.whole []).pass v t a [0]).lo ((Rim.whole []).pass v t a [0]).hi) :
    p ∈ Ioo (0 : ℝ) 1 ∧ 0 < height l p a ∧ height l p a < coordinate a (l,1-l) ∧ Crossing v a (height l p a) t ∧
      ((Rim.whole []).pass v t a [0]).own p = S44.cutLabel a (sideLeft v a t) (sidePath v a t) (height l p a) := by
  have ht : 0 < t := hj.1
  have habs : |sideJump v a t| = sideLeft v a t - sidePath v a t := by rw [abs_of_neg hn]; unfold sideJump; ring
  unfold Rim.pass at hb hp ⊢
  cases a <;> simp only [Rim.whole, Rim.back, div_one, add_zero, hl] at hb hp ⊢ <;> split_ifs at hb hp ⊢ with h
  · obtain ⟨p1, p2⟩ := hp
    simp only [max_lt_iff, lt_min_iff] at p1 p2
    have h1 := lowest_left h0 .left ht
    have h2 := h0 .left t
    refine ⟨⟨p1.1, p2.1⟩, by simp only [height]; linarith, by simp only [height, coordinate]; linarith, ⟨hj, by simp only [height]; linarith,
      by simp only [height]; linarith, fun r hr => by have := lowest_le h0 .left hr; simp only [height]; linarith⟩, ?_⟩
    simp only [Rim.own, S44.cutLabel, height, habs]; ring
  · obtain ⟨p1, p2⟩ := hp
    simp only [max_lt_iff, lt_min_iff] at p1 p2
    have h1 := lowest_left h0 .right ht
    have h2 := h0 .right t
    refine ⟨⟨p1.1, p2.1⟩, by simp only [height]; linarith, by simp only [height, coordinate]; linarith, ⟨hj, by simp only [height]; linarith,
      by simp only [height]; linarith, fun r hr => by have := lowest_le h0 .right hr; simp only [height]; linarith⟩, ?_⟩
    simp only [Rim.own, S44.cutLabel, height, habs]; ring

theorem cut_pos {a : S07.Side} {u : ℝ} (h1 : sidePath v a t < u) (h2 : u < sideLeft v a t) : S44.cutLabel a (sideLeft v a t) (sidePath v a t) u ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < sideLeft v a t - sidePath v a t := by linarith
  cases a <;> simp only [S44.cutLabel] <;> exact ⟨div_pos (by linarith) h, (div_lt_one h).2 (by linarith)⟩
end

/-- The input with its target. -/
def inp (w : P650.Smp) : P474.FieldInput := (freshMarked w.1.1 w.1.2.1,w.1.2.2)

/-- **All that is used of one sample with a second target.** -/
structure ForkIn (w : P650.Smp) (p : ℝ) : Prop where
  base : Base (w.1.2.1,1 - w.1.2.1) (inp w)
  aim : Aim (freshMarked w.1.1 p) w.1.2.2
  fork : P474.ForkAtMarks 0 (w.1.1.2,(freshMarked w.1.1 w.1.2.1).2,(freshMarked w.1.1 p).2) w.1.2.2
  compat : CompatibleBranches (P650.br w) (ray w.1.1 w.1.2.2 p)
  redrawn : ∀ n c, P650.pc w n = some c → Redrawn w n c
  again : ∀ n j c, jumpEnumeration (P650.path w) n = some j → P650.pc w n = some c → sideJump (P650.path w) j.2 j.1 < 0 →
    let R := (Rim.whole []).pass (P650.path w) j.1 j.2 [0]
    R.birth = [] → R.own p ∈ Ioo (0 : ℝ) 1 → Again w n c (R.own p)

theorem forkFacts_of {w : P650.Smp} {p : ℝ} (H : ForkIn w p) : ForkFacts w p := by
  intro n j hnj hn R hb hp
  obtain ⟨t, a⟩ := j
  have hj : IsJump (P650.path w) (t,a) := ((P142.isJumpEnumeration.2 _).1 _).2 ⟨n, hnj⟩
  have hreg : CornerRegular (P650.path w) := H.base.timed.1
  have h0 : ∀ a s, 0 ≤ sidePath (P650.path w) a s := side_nonneg hreg
  have hl : sidePath (P650.path w) .left 0 = w.1.2.1 := congrArg Prod.fst H.base.start
  obtain ⟨p1, p2, p3, p4, p5⟩ := rim_cross h0 hl hj hn hb hp
  have hred : redirectDisk (w.1.2.1,1 - w.1.2.1) a (height w.1.2.1 p a) (inp w) = freshMarked w.1.1 p := by
    show freshMarked w.1.1 _ = _
    rw [side_height]
  have hq := cut_pos p4.2.1 p4.2.2.1
  obtain ⟨n', ⟨c, a1, a2, a3⟩, -⟩ := H.base.good.matched.2 _ hj
  have hc := P474.jumpComponent_of_offspring H.base.good.matched a1 a3
  rw [show c.time = t from a2] at hc
  have hpc : P650.pc w n = some c := by unfold P650.pc; rw [hnj]; exact hc
  obtain ⟨b, b1, -, b3, b4⟩ := H.base.good.matched.1 _ _ a1
  obtain rfl : b = a := P230.toBool_inj (b1.trans a3)
  rw [show c.time = t from a2] at b3 b4
  have hneg : S44.cutConst 0 c = 0 := by
    unfold S44.cutConst
    rw [ite_eq_right fun h => absurd (b4.1 h) (not_lt.2 hn.le)]
  have hA : Again w n c (R.own p) := H.again n _ c hnj hpc hn hb (by rw [p5]; exact hq)
  have hR := H.redrawn n c hpc
  have hchild : ∀ ch, jumpComponent (S44.branchInField (inp w).1 0 (inp w).2) t b = some ch → ch = c := fun ch h => Option.some.inj (h.symm.trans hc)
  have hd : childDisk 0 b (height w.1.2.1 p b) (inp w) t c = freshMarked c.disk (R.own p) := by
    show freshMarked c.disk _ = _
    rw [p5]; rfl
  have C : Cross (w.1.2.1,1 - w.1.2.1) b (height w.1.2.1 p b) (inp w) t := by
    refine ⟨H.base, by rw [hred]; exact H.aim, p2, p3, by rw [hred]; exact H.fork, by rw [hred]; exact H.compat, p4, fun ch h => ?_⟩
    rw [hchild ch h, hd]
    exact ⟨hA.child, live_redrawn hR hpc hneg hA⟩
  obtain ⟨D⟩ := forkData_of C
  have hDc : ForkData.ch D = c := hchild _ D.selected
  have F := follows_of C D
  have P := prefix_of C D
  have hred' : redirected (w.1.2.1,1 - w.1.2.1) 0 b (height w.1.2.1 p b) (inp w) = branchPath (ray w.1.1 w.1.2.2 p) := by
    show branchPath (S44.branchInField (freshMarked w.1.1 _) 0 _) = _
    rw [side_height]; rfl
  rw [hred, hDc, hd] at F
  rw [hred'] at P
  have hper : |sideJump (P650.path w) b t| = c.perimeter := b3.symm
  constructor
  · have G := follows_redrawn hR hpc hneg hA
    have K := follows_comp F one_pos hR.piece.per G (g := P650.cht w n) (fun u s hu => cht_eq hpc (trunk_le hA.unit u))
      fun z hz => cht_eq hpc (mem_ball_zero_iff.1 hz).le
    rw [one_mul, ← hper] at K
    exact K
  · intro s r hr
    have := congrArg (coordinate s) (P r hr)
    cases s
    · exact this
    · exact this

end CriticalFK.P1943
