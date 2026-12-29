import CriticalFK.P1946Step

/-! P1946: **the two sides of all branches of one caller up to the time of an address** (`Sides`), and one step of it at a pinch. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open S48 (Rim lowest)

/-- x i: position of the target i on the rim of the birth, L: length of this rim, β i: length path of the branch to the target i, R: what is left at the
time s. The paths of all targets which are left differ by constants up to the time s, and the lowest values are the ends of the window. -/
structure Sides (β : ℕ → CornerPath) (x : ℕ → ℝ) (L : ℝ) (R : Rim) (s : ℝ≥0) : Prop where
  pair : ∀ i k, x i ∈ Ioo R.lo R.hi → x k ∈ Ioo R.lo R.hi → ∀ t ≤ s,
    sidePath (β i) .left t - L * x i = sidePath (β k) .left t - L * x k ∧ sidePath (β i) .right t + L * x i = sidePath (β k) .right t + L * x k
  left : ∀ i, x i ∈ Ioo R.lo R.hi → IsGLB (sidePath (β i) .left '' Iic s) (L * (x i - R.lo))
  right : ∀ i, x i ∈ Ioo R.lo R.hi → IsGLB (sidePath (β i) .right '' Iic s) (L * (R.hi - x i))

variable {β : ℕ → CornerPath} {x : ℕ → ℝ} {L r : ℝ} {R R' : Rim} {s : ℝ≥0} {v : CornerPath} {j : ℝ≥0 × Side} {g : ℕ}

/-- The part between the start of the address and the jump. -/
theorem glb_between (h : PathOK v) (hr : 0 < r) (hg : ∀ a u, sidePath (β g) a (clk r s u) = r * sidePath v a u) (a : Side) {t : ℝ≥0} (ht : 0 < t) :
    IsGLB (sidePath (β g) a '' Ico s (clk r s t)) (r * lowest v a t) := by
  have H := lowest_glb h a ht
  constructor
  · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    obtain ⟨u, rfl⟩ := clk_onto hr h1
    rw [hg]
    exact mul_le_mul_of_nonneg_left (H.1 (mem_image_of_mem _ ((clk_lt hr).1 h2))) hr.le
  · intro y hy
    have : y / r ≤ lowest v a t := H.2 (by
      rintro _ ⟨u, hu, rfl⟩
      have h3 : s ≤ clk r s u := le_self_add
      have := hy (mem_image_of_mem (sidePath (β g) a) ⟨h3, (clk_lt (t := s) hr).2 hu⟩)
      rw [hg] at this
      rw [div_le_iff₀ hr]; linarith)
    rw [div_le_iff₀ hr] at this; linarith

theorem back_mul (hR : 0 < R.rate) (hL : L = r * R.rate) (q : ℝ) : L * R.back q = r * q + L * R.origin := by
  unfold Rim.back; rw [hL]; field_simp

theorem own_mul (hL : L = r * R.rate) (y : ℝ) : r * R.own y = L * y - L * R.origin := by
  unfold Rim.own; rw [hL]; ring

/-- The lowest values before the jump. -/
theorem glb_jump (H : Sides β x L R s) (h : PathOK v) (hr : 0 < r) (hx : x g ∈ Ioo R.lo R.hi)
    (hg : ∀ a u, sidePath (β g) a (clk r s u) = r * sidePath v a u) {t : ℝ≥0} (ht : 0 < t) :
    IsGLB (sidePath (β g) .left '' Iio (clk r s t)) (min (L * (x g - R.lo)) (r * lowest v .left t)) ∧
    IsGLB (sidePath (β g) .right '' Iio (clk r s t)) (min (L * (R.hi - x g)) (r * lowest v .right t)) := by
  have hs : s < clk r s t := by have := (clk_lt (t := s) hr).2 ht; rwa [clk_zero] at this
  exact ⟨glb_before hs (H.left g hx) (glb_between h hr hg .left ht), glb_before hs (H.right g hx) (glb_between h hr hg .right ht)⟩

/-- **One step.** -/
theorem sides_step (H : Sides β x L R s) (h : PathOK v) (hr : 0 < r) (hR : 0 < R.rate) (hLp : 0 < L) (hL : L = r * R.rate) (hx : x g ∈ Ioo R.lo R.hi)
    (hv : sidePath v .left 0 = R.own (x g)) (hg : ∀ a u, sidePath (β g) a (clk r s u) = r * sidePath v a u) (hj : 0 < j.1)
    (hn : sideJump v j.2 j.1 < 0) (P : Passed R R' v j)
    (hi : ∀ i, x i ∈ Ioo R'.lo R'.hi → ∀ u < j.1, sidePath (β i) .left (clk r s u) - L * x i = sidePath (β g) .left (clk r s u) - L * x g ∧
      sidePath (β i) .right (clk r s u) + L * x i = sidePath (β g) .right (clk r s u) + L * x g)
    (he : ∀ i, x i ∈ Ioo R'.lo R'.hi → sidePath (β i) .left (clk r s j.1) = r * |sideJump v j.2 j.1| * R'.own (x i) ∧
      sidePath (β i) .right (clk r s j.1) = r * |sideJump v j.2 j.1| * (1 - R'.own (x i))) :
    Sides β x L R' (clk r s j.1) := by
  have hJ : 0 < |sideJump v j.2 j.1| := abs_pos.2 hn.ne
  have hL' : L = r * |sideJump v j.2 j.1| * R'.rate := by rw [P.rate, hL]; field_simp
  have sub : ∀ i, x i ∈ Ioo R'.lo R'.hi → x i ∈ Ioo R.lo R.hi := fun i hi => by
    rw [P.lo, P.hi] at hi
    exact ⟨(le_max_left _ _).trans_lt hi.1, hi.2.trans_le (min_le_left _ _)⟩
  -- before the jump all paths differ by constants
  have bef : ∀ i, x i ∈ Ioo R'.lo R'.hi → ∀ t < clk r s j.1, sidePath (β i) .left t - L * x i = sidePath (β g) .left t - L * x g ∧
      sidePath (β i) .right t + L * x i = sidePath (β g) .right t + L * x g := fun i h1 t ht => by
    rcases le_total t s with h2 | h2
    · exact H.pair i g (sub i h1) hx t h2
    · obtain ⟨u, rfl⟩ := clk_onto hr h2
      exact hi i h1 u ((clk_lt hr).1 ht)
  obtain ⟨gl, gr⟩ := glb_jump H h hr hx hg hj
  have q0 : r * sidePath v .left 0 = L * x g - L * R.origin := by rw [hv]; exact own_mul hL _
  have e1 : ∀ i, r * |sideJump v j.2 j.1| * R'.own (x i) = L * x i - L * R'.origin := fun i => own_mul hL' _
  have L1 : L * R.lo < L * x g := mul_lt_mul_of_pos_left hx.1 hLp
  have L2 : L * x g < L * R.hi := mul_lt_mul_of_pos_left hx.2 hLp
  have eJ : r * |sideJump v j.2 j.1| = r * sideLeft v j.2 j.1 - r * sidePath v j.2 j.1 := by
    rw [abs_of_neg hn]; unfold sideJump; ring
  have n1 := mul_nonneg hr.le (lowest_nonneg h .left hj)
  have n2 := mul_nonneg hr.le (lowest_nonneg h .right hj)
  have n3 := mul_nonneg hr.le (h.nonneg .left j.1)
  have n4 := mul_nonneg hr.le (h.nonneg .right j.1)
  have n5 := mul_le_mul_of_nonneg_left (lowest_left h .left hj) hr.le
  have n6 := mul_le_mul_of_nonneg_left (lowest_left h .right hj) hr.le
  refine ⟨fun i k h1 h2 t ht => ?_, fun i h1 => ?_, fun i h1 => ?_⟩
  · rcases ht.lt_or_eq with ht | rfl
    · obtain ⟨a1, a2⟩ := bef i h1 t ht
      obtain ⟨b1, b2⟩ := bef k h2 t ht
      exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
    · obtain ⟨a1, a2⟩ := he i h1
      obtain ⟨b1, b2⟩ := he k h2
      have := e1 i; have := e1 k
      constructor <;> nlinarith
  · have k1 := glb_upto (glb_shift gl fun t ht => (by linarith [(bef i h1 t ht).1] :
      sidePath (β i) .left t = sidePath (β g) .left t + (L * x i - L * x g)))
    convert k1 using 1
    rw [(he i h1).1, e1, P.origin, P.lo, mul_sub, mul_max_of_nonneg _ _ hLp.le, mul_sub]
    obtain ⟨t, a⟩ := j
    cases a <;> dsimp only at * <;> simp only [back_mul hR hL, mul_sub, mul_add, q0]
    · rcases max_cases (L * R.lo) (L * x g - L * R.origin - r * lowest v .left t + L * R.origin) with h3 | h3 <;>
      rcases min_cases (L * x g - L * R.lo) (r * lowest v .left t) with h4 | h4 <;> rw [h3.1, h4.1, min_eq_left] <;> linarith [h3.2, h4.2]
    · rcases max_cases (L * R.lo) (L * x g - L * R.origin + r * sidePath v .right t + L * R.origin) with h3 | h3 <;>
      rcases min_cases (L * x g - L * R.lo) (r * lowest v .left t) with h4 | h4 <;> rw [h3.1, h4.1, min_eq_right] <;> linarith [h3.2, h4.2]
  · have k1 := glb_upto (glb_shift gr fun t ht => (by linarith [(bef i h1 t ht).2] :
      sidePath (β i) .right t = sidePath (β g) .right t + (L * x g - L * x i)))
    convert k1 using 1
    rw [(he i h1).2, mul_sub (r * _), e1, mul_one, eJ, P.origin, P.hi, mul_sub, mul_min_of_nonneg _ _ hLp.le, mul_sub]
    obtain ⟨t, a⟩ := j
    cases a <;> dsimp only at * <;> simp only [back_mul hR hL, mul_sub, mul_add, q0]
    · rcases min_cases (L * R.hi) (L * x g - L * R.origin - r * sidePath v .left t + L * R.origin) with h3 | h3 <;>
      rcases min_cases (L * R.hi - L * x g) (r * lowest v .right t) with h4 | h4 <;> rw [h3.1, h4.1, min_eq_right] <;> linarith [h3.2, h4.2]
    · rcases min_cases (L * R.hi) (L * x g - L * R.origin + r * lowest v .right t + L * R.origin) with h3 | h3 <;>
      rcases min_cases (L * R.hi - L * x g) (r * lowest v .right t) with h4 | h4 <;> rw [h3.1, h4.1, min_eq_left] <;> linarith [h3.2, h4.2]

end CriticalFK.P1946
