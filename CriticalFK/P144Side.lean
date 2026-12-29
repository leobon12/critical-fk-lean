import CriticalFK.P144Chart
import CriticalFK.P144Disks
import CriticalFK.P144ContactClosed

/-! The tangency data of one side of a corner path, and the boundary labels of its chart
in terms of the clocks of the contour. -/

noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal Classical CriticalFK.P144
namespace CriticalFK.P144
open S07 Lam

variable {v : CornerPath} {R : ℕ → ℝ}

/-- Slots of the jumps of side `a`. -/
def actv (v : CornerPath) (a : Side) : Set ℕ := {n | ∃ j, jumpEnumeration v n = some j ∧ j.2 = a}

/-- Position of the jump in slot `n` on the diameter. -/
def pos (v : CornerPath) (n : ℕ) : ℝ :=
  match jumpEnumeration v n with
  | none => 0
  | some j => (diameterPoint v j.1).re

theorem pos_eq {n : ℕ} {j : ℝ≥0 × Side} (h : jumpEnumeration v n = some j) :
    pos v n = (diameterPoint v j.1).re := by simp only [pos, h]

theorem duration_pos (n : ℕ) : 0 < jumpDuration n := by unfold jumpDuration; positivity

theorem duration_summable : Summable jumpDuration := by
  have := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  exact (summable_nat_add_iff 1).mpr this

theorem radius_facts (h : RadiusBounds v R) {n : ℕ} {a : Side} (hn : n ∈ actv v a) :
    0 < R n ∧ R n < (1 / 2 : ℝ) ^ n ∧ |pos v n| + 2 * R n < 1 := by
  obtain ⟨j, hj, _⟩ := hn
  have := h n j hj
  rw [pos_eq hj]
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem big_disjoint (h : RadiusBounds v R) {a b : Side} {n m : ℕ} (hn : n ∈ actv v a)
    (hm : m ∈ actv v b) (hne : n ≠ m) (z : ℂ)
    (h1 : ‖z - pos v n‖ ^ 2 ≤ 2 * R n * z.im) (h2 : ‖z - pos v m‖ ^ 2 ≤ 2 * R m * z.im) :
    False := by
  wlog hlt : m < n generalizing n m a b
  · exact this hm hn hne.symm h2 h1 (lt_of_le_of_ne (not_lt.mp hlt) hne)
  have fn := radius_facts h hn
  have fm := radius_facts h hm
  obtain ⟨j, hj, _⟩ := hn
  obtain ⟨k, hk, _⟩ := hm
  have hgap := (h n j hj).2.2.2 m k hlt hk
  rw [← pos_eq hj, ← pos_eq hk] at hgap
  have hm1 : R m < 1 := fm.2.1.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  have hsep := centers_separated (c := ⟨pos v n, R n⟩) (d := ⟨pos v m, R m⟩) fn.1.le fm.1.le
    (abs_of_pos fn.1) (abs_of_pos fm.1) (by
      show 4 * R n * R m < (pos v n - pos v m) ^ 2
      nlinarith [fn.1, fm.1])
  have key : ∀ x ρ : ℝ, 0 < ρ → ‖z - x‖ ^ 2 ≤ 2 * ρ * z.im → dist z ⟨x, ρ⟩ ≤ ρ := by
    intro x ρ hρ hh
    have e1 := Complex.sq_norm (z - x)
    have e2 := Complex.sq_norm (z - ⟨x, ρ⟩)
    rw [Complex.normSq_apply] at e1 e2
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at e1 e2
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) hρ.le).mp
    nlinarith
  have := dist_triangle_left (⟨pos v n, R n⟩ : ℂ) ⟨pos v m, R m⟩ z
  linarith [key _ _ fn.1 h1, key _ _ fm.1 h2]

/-- The tangency data of side `a`; the small radii are `R / 2`. -/
def comb (hv : CornerRegular v) (h : RadiusBounds v R) (a : Side) : Comb where
  T := v.1.toReal
  x := pos v
  r n := if n ∈ actv v a then R n / 2 else 0
  d n := if n ∈ actv v a then jumpDuration n else 0
  act := actv v a
  hT := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  hr n hn := by rw [ite_eq_left hn]; linarith [(radius_facts h hn).1]
  hd n hn := by rw [ite_eq_left hn]; exact duration_pos n
  hr0 n hn := ite_eq_right hn
  hd0 n hn := ite_eq_right hn
  sr := by
    have hg := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine hg.of_nonneg_of_le (fun n => ?_) fun n => ?_
    · split_ifs with hn
      · linarith [(radius_facts h hn).1]
      · exact le_rfl
    · split_ifs with hn
      · linarith [(radius_facts h hn).1, (radius_facts h hn).2.1]
      · positivity
  sd := by
    refine duration_summable.of_nonneg_of_le (fun n => ?_) fun n => ?_ <;> split_ifs
    · exact (duration_pos n).le
    · exact le_rfl
    · exact le_rfl
    · exact (duration_pos n).le
  inside n hn := by rw [ite_eq_left hn]; linarith [(radius_facts h hn).2.2]
  sep n hn m hm hne z h1 h2 := by
    rw [ite_eq_left hn] at h1
    rw [ite_eq_left hm] at h2
    exact big_disjoint h hn hm hne z (by linarith) (by linarith)

variable (hv : CornerRegular v) (h : RadiusBounds v R)

theorem comb_L (a : Side) : (comb hv h a).L = contourEnd v a := by
  have hn : ∀ n, (comb hv h a).d n =
      if ∃ j, jumpEnumeration v n = some j ∧ j.2 = a then jumpDuration n else 0 := by
    intro n
    by_cases hn : ∃ j, jumpEnumeration v n = some j ∧ j.2 = a
    · rw [ite_eq_left hn]; exact ite_eq_left hn
    · rw [ite_eq_right hn]; exact ite_eq_right hn
  unfold Comb.L contourEnd
  rw [tsum_congr hn]
  rfl

theorem comb_r {a : Side} {n : ℕ} (hn : n ∈ actv v a) : (comb hv h a).r n = R n / 2 :=
  ite_eq_left hn

theorem comb_d {a : Side} {n : ℕ} (hn : n ∈ actv v a) : (comb hv h a).d n = jumpDuration n :=
  ite_eq_left hn

include hv in
theorem diam_lt {s t : ℝ≥0} : (diameterPoint v s).re < (diameterPoint v t).re ↔ s < t := by
  have hT : 0 < v.1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  simp only [diameterPoint, Complex.ofReal_re]
  rw [sub_lt_sub_iff_right, div_lt_div_iff_of_pos_right hT, mul_lt_mul_iff_right₀ (by norm_num)]
  exact NNReal.coe_lt_coe

include hv in
theorem diam_surj {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ∃ t ≤ v.1.toNNReal, diameterPoint v t = (x : ℂ) := by
  have hT : 0 < v.1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  have h0 : 0 ≤ (x + 1) * v.1.toReal / 2 := by nlinarith [hx.1]
  refine ⟨((x + 1) * v.1.toReal / 2).toNNReal, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]
    show (x + 1) * v.1.toReal / 2 ≤ v.1.toReal
    nlinarith [hx.2]
  · simp only [diameterPoint, Real.coe_toNNReal _ h0]
    congr 1
    field_simp
    ring

/-- The label of a diameter point in terms of the clocks. -/
theorem U_clock {a : Side} {p : ℂ × (ℕ → ℝ)} (hp : p ∈ (comb hv h a).Blow) {t : ℝ≥0}
    (ht : p.1 = diameterPoint v t) :
    (comb hv h a).U p = contourBefore v a t +
      ∑' n, durationAt v a t n * ((1 + p.2 n) / 2) := by
  have hT : 0 < v.1.toReal := ENNReal.toReal_pos hv.1.ne' hv.2.1.ne
  have hterm : ∀ n, (comb hv h a).d n * ((1 + p.2 n) / 2) =
      durationBefore v a t n + durationAt v a t n * ((1 + p.2 n) / 2) := by
    intro n
    by_cases hn : n ∈ actv v a
    · rw [comb_d hv h hn]
      obtain ⟨j, hj, hja⟩ := id hn
      have hx : (comb hv h a).x n = (diameterPoint v j.1).re := pos_eq hj
      have hnorm : ∀ y : ℝ, p.1 - (y : ℝ) = (((diameterPoint v t).re - y : ℝ) : ℂ) := by
        intro y; rw [ht]; apply Complex.ext <;> simp [diameterPoint]
      have hrel := hp.2.2.1 n hn
      rw [hx, hnorm, Complex.norm_real, Real.norm_eq_abs, ht] at hrel
      rcases lt_trichotomy j.1 t with hlt | hlt | hlt
      · have hd := (diam_lt hv).mpr hlt
        have hk : p.2 n = 1 := by
          rw [abs_of_pos (by linarith)] at hrel
          exact mul_right_cancel₀ (show (diameterPoint v t).re - (diameterPoint v j.1).re ≠ 0 by
            linarith) (by linarith)
        have h1 : durationBefore v a t n = jumpDuration n := ite_eq_left ⟨j, hj, hja, hlt⟩
        have h2 : durationAt v a t n = 0 := ite_eq_right (by
          rw [hj]; intro he; rw [Option.some.inj he] at hlt; exact lt_irrefl _ hlt)
        rw [h1, h2, hk]; ring
      · have h1 : durationBefore v a t n = 0 := ite_eq_right (by
          rintro ⟨k, hk, _, hkt⟩
          rw [hj] at hk
          rw [← Option.some.inj hk, hlt] at hkt; exact lt_irrefl _ hkt)
        have h2 : durationAt v a t n = jumpDuration n := ite_eq_left (by
          rw [hj, ← hlt, ← hja])
        rw [h1, h2]; ring
      · have hd := (diam_lt hv).mpr hlt
        have hk : p.2 n = -1 := by
          rw [abs_of_neg (by linarith)] at hrel
          exact mul_right_cancel₀ (show (diameterPoint v t).re - (diameterPoint v j.1).re ≠ 0 by
            linarith) (by linarith)
        have h1 : durationBefore v a t n = 0 := ite_eq_right (by
          rintro ⟨k, hk', _, hkt⟩
          rw [hj] at hk'
          rw [← Option.some.inj hk'] at hkt; exact lt_asymm hkt hlt)
        have h2 : durationAt v a t n = 0 := ite_eq_right (by
          rw [hj]; intro he; rw [Option.some.inj he] at hlt; exact lt_irrefl _ hlt)
        rw [h1, h2, hk]; ring
    · have h1 : durationBefore v a t n = 0 := ite_eq_right (by
        rintro ⟨k, hk, hka, _⟩; exact hn ⟨k, hk, hka⟩)
      have h2 : durationAt v a t n = 0 := ite_eq_right (fun he => hn ⟨_, he, rfl⟩)
      rw [h1, h2, (comb hv h a).hd0 n hn]; ring
  have s1 : Summable (durationBefore v a t) := by
    refine duration_summable.of_nonneg_of_le (fun n => ?_) fun n => ?_ <;>
      unfold durationBefore <;> split_ifs
    · exact (duration_pos n).le
    · exact le_rfl
    · exact le_rfl
    · exact (duration_pos n).le
  have s2 : Summable fun n => durationAt v a t n * ((1 + p.2 n) / 2) := by
    have := ((comb hv h a).summable_label hp).sub s1
    refine this.congr fun n => ?_
    rw [hterm n]; ring
  have he : (p.1.re + 1) * v.1.toReal / 2 = t := by
    rw [ht]; simp only [diameterPoint, Complex.ofReal_re]; field_simp; ring
  show 1 + (p.1.re + 1) * v.1.toReal / 2 + ∑' n, (comb hv h a).d n * ((1 + p.2 n) / 2) = _
  rw [tsum_congr hterm, s1.tsum_add s2, he, contourBefore]
  ring

theorem at_none {a : Side} {t : ℝ≥0} (hno : ∀ n, jumpEnumeration v n ≠ some (t, a)) :
    durationAt v a t = 0 := funext fun n => ite_eq_right (hno n)

theorem at_some {a : Side} {t : ℝ≥0} {n : ℕ} (hn : jumpEnumeration v n = some (t, a)) (f : ℕ → ℝ) :
    ∑' m, durationAt v a t m * f m = jumpDuration n * f n := by
  rw [tsum_eq_single n]
  · rw [durationAt, ite_eq_left hn]
  · intro m hm
    rw [durationAt, ite_eq_right, zero_mul]
    intro hm'
    exact hm ((P142.isJumpEnumeration.2 v).2 m n _ hm' hn)

theorem after_some {a : Side} {t : ℝ≥0} {n : ℕ} (hn : jumpEnumeration v n = some (t, a)) :
    contourAfter v a t = contourBefore v a t + jumpDuration n := by
  have := at_some hn fun _ => 1
  simp only [mul_one] at this
  rw [contourAfter, this]

theorem after_none {a : Side} {t : ℝ≥0} (hno : ∀ n, jumpEnumeration v n ≠ some (t, a)) :
    contourAfter v a t = contourBefore v a t := by
  rw [contourAfter, at_none hno]; simp

/-- Description of the chart value at a real or aperture label. -/
theorem label_value {a : Side} {p : ℂ × (ℕ → ℝ)} (hp : p ∈ (comb hv h a).Blow)
    (hi : p.1.im = 0) :
    ∃ t ≤ v.1.toNNReal, p.1 = diameterPoint v t ∧
      ((((comb hv h a).U p = contourBefore v a t ∨ (comb hv h a).U p = contourAfter v a t) ∧
          (comb hv h a).F p = diameterPoint v t) ∨
        ∃ n κ, jumpEnumeration v n = some (t, a) ∧ κ ∈ Ioo (-1 : ℝ) 1 ∧
          (comb hv h a).U p = contourBefore v a t + jumpDuration n * ((1 + κ) / 2) ∧
          (comb hv h a).F p = pos v n + (R n * √(1 - κ ^ 2) : ℝ) * (⟨κ, √(1 - κ ^ 2)⟩ : ℂ)) := by
  have hre : p.1.re ∈ Icc (-1 : ℝ) 1 := by
    have := (Complex.abs_re_le_norm p.1).trans hp.1.1
    exact abs_le.mp this
  obtain ⟨t, htT, ht⟩ := diam_surj hv hre
  have hpt : p.1 = diameterPoint v t := by
    rw [ht]; exact Complex.ext rfl (by simpa using hi)
  refine ⟨t, htT, hpt, ?_⟩
  have hU := U_clock hv h hp hpt
  by_cases hj : ∃ n, jumpEnumeration v n = some (t, a)
  · obtain ⟨n, hn⟩ := hj
    have hna : n ∈ actv v a := ⟨_, hn, rfl⟩
    have hx : p.1 = (comb hv h a).x n := by
      rw [hpt]
      show diameterPoint v t = (pos v n : ℂ)
      rw [pos_eq hn]; simp [diameterPoint]
    have hF := Comb.F_tip hp hna hx
    rw [at_some hn] at hU
    have hb := hp.2.1 n
    have hF' : (comb hv h a).F p = pos v n +
        (R n * √(1 - p.2 n ^ 2) : ℝ) * (⟨p.2 n, √(1 - p.2 n ^ 2)⟩ : ℂ) := by
      rw [hF, comb_r hv h hna]
      show (pos v n : ℂ) + (2 * (R n / 2) * √(1 - p.2 n ^ 2) : ℝ) *
        (⟨p.2 n, √(1 - p.2 n ^ 2)⟩ : ℂ) = _
      congr 3; ring
    rcases hb.1.eq_or_lt with e | e
    · left
      refine ⟨.inl (by rw [hU, ← e]; ring), ?_⟩
      rw [hF', ← e, ← hpt, hx]
      show _ = (pos v n : ℂ)
      norm_num
    · rcases hb.2.eq_or_lt with e' | e'
      · left
        refine ⟨.inr (by rw [hU, e', after_some hn]; ring), ?_⟩
        rw [hF', e', ← hpt, hx]
        show _ = (pos v n : ℂ)
        norm_num
      · exact .inr ⟨n, p.2 n, hn, ⟨e, e'⟩, hU, hF'⟩
  · push Not at hj
    left
    refine ⟨.inl (by rw [hU, at_none hj]; simp), ?_⟩
    rw [← hpt]
    apply Comb.F_real hp hi
    rintro n ⟨j, hj', hja⟩ he
    apply hj n
    have h1 : diameterPoint v t = diameterPoint v j.1 := by
      rw [← hpt, he]
      show (pos v n : ℂ) = _
      rw [pos_eq hj']; simp [diameterPoint]
    rw [hj', diameter_injective hv h1, ← hja]

end CriticalFK.P144
