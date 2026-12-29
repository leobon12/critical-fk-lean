import CriticalFK.P144

/-! P472, part 43: the positions of the labels in the auxiliary model, as continuous functions of the label: the outer circle and the rims. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal ENNReal
namespace CriticalFK.P472
open S07
open P144 (RadiusBounds flp chart plc comb model rim pos)
open P144.Lam (pt)

variable {v : CornerPath} {R : ℕ → ℝ} (hv : CornerRegular v) (h : RadiusBounds v R)

/-- The position of a label. -/
def pl (a : Side) (u : ℝ) : ℂ := flp a (chart hv h a (pt (contourEnd v a) u))

theorem plc_pl (u : Occurrence v) : plc hv h u = pl hv h u.val.1 u.val.2 := rfl

theorem pl_cont (a : Side) : Continuous (pl hv h a) := by
  refine (P144.flp_continuous a).comp ((P144.chart_spec hv h a).1.comp_continuous ?_ fun u => ?_)
  · unfold pt; fun_prop
  · rw [mem_closedBall_zero_iff]; unfold pt
    exact (Complex.norm_exp_ofReal_mul_I _).le

theorem pl_arc (a : Side) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : pl hv h a u = flp a (Complex.exp ((Real.pi * u : ℝ) * Complex.I)) := by
  have := (P144.chart_spec hv h a).2.2.2.2.1 u hu
  rw [P144.comb_L] at this
  unfold pl; rw [this]

theorem flp_sub (a : Side) (z w : ℂ) : flp a (z - w) = flp a z - flp a w := by cases a <;> simp [flp]

/-- The aperture of a jump lies strictly between the front and the end. -/
theorem ap_in (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {a : Side} {u : ℝ} (hu : u ∈ Icc (contourBefore v a t) (contourAfter v a t)) :
    1 ≤ u ∧ u < contourEnd v a :=
  ⟨(P144.one_le_before hv a t).trans hu.1, hu.2.trans_lt (P144.after_lt_end hv ht)⟩

/-- An occurrence in a place of an aperture. -/
def oap (hv : CornerRegular v) {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {a : Side} {u : ℝ}
    (hu : u ∈ Icc (contourBefore v a t) (contourAfter v a t)) : Occurrence v :=
  ⟨(a, u), by linarith [(ap_in hv ht hu).1], (ap_in hv ht hu).2.le⟩

/-- **Labels of one rim** agree only at the two ends of the aperture. -/
theorem rim_eq {t : ℝ≥0} (ht : (t : ℝ≥0∞) < v.1) {a : Side} {u w : ℝ} (hu : u ∈ Icc (contourBefore v a t) (contourAfter v a t))
    (hw : w ∈ Icc (contourBefore v a t) (contourAfter v a t)) :
    pl hv h a u = pl hv h a w ↔ u = w ∨ ((u = contourBefore v a t ∨ u = contourAfter v a t) ∧ (w = contourBefore v a t ∨ w = contourAfter v a t)) := by
  constructor
  · intro e
    rcases P144.place_eq hv h (u := oap hv ht hu) (w := oap hv ht hw) e with e | ⟨s, h1, h2⟩ | ⟨h1, -⟩
    · exact Or.inl (congrArg (fun q : Occurrence v => q.val.2) e)
    · right
      have k1 := (P144.tipLabel_of_tip h1).2
      have k2 : contourTime v a u = t := P144.clock_unique hu.1 hu.2
      have e : s = t := k1.symm.trans k2
      subst e
      exact ⟨h1.2, h2.2⟩
    · have := ap_in hv ht hu
      rcases h1 with e | e
      · exact absurd (show u = 0 from e) (by linarith [this.1])
      · exact absurd (show u = contourEnd v a from e) this.2.ne
  · rintro (rfl | ⟨h1, h2⟩)
    · rfl
    · exact (P144.tip_place hv h (u := oap hv ht hu) ⟨ht, h1⟩).trans (P144.tip_place hv h (u := oap hv ht hw) ⟨ht, h2⟩).symm

/-- The labels of an aperture lie on the rim. -/
theorem rim_on {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) {u : ℝ}
    (hu : u ∈ Icc (contourBefore v a t) (contourAfter v a t)) : ‖pl hv h a u - tangentCenter v (model hv h) n‖ = R n / 2 := by
  have ht := (P144.jump_time hv hn).2
  have hR := (h n _ hn).1
  have hd := P144.duration_pos n
  have hc : tangentCenter v (model hv h) n = flp a ((pos v n : ℂ) + ((R n / 2 : ℝ) : ℂ) * Complex.I) := by
    have e : tangentCenter v (model hv h) n = diameterPoint v t + (if a = .left then 1 else -1) * ((R n / 2 : ℝ) : ℂ) * Complex.I := by
      unfold tangentCenter; rw [hn]; rfl
    rw [e, P144.pos_eq hn]
    generalize R n / 2 = r
    cases a <;> apply Complex.ext <;> simp [flp, diameterPoint]
  have key : ∀ κ ∈ Icc (-1 : ℝ) 1, ‖rim v R n κ - ((pos v n : ℂ) + ((R n / 2 : ℝ) : ℂ) * Complex.I)‖ = R n / 2 := fun κ hκ => by
    have h1 : 0 ≤ 1 - κ ^ 2 := by nlinarith [hκ.1, hκ.2]
    have h2 := Real.sq_sqrt h1
    set s := √(1 - κ ^ 2) with hs
    have h3 : ‖rim v R n κ - ((pos v n : ℂ) + ((R n / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 = (R n / 2) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [rim, ← hs, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring_nf
      have h4 : s ^ 4 = (1 - κ ^ 2) * s ^ 2 := by rw [← h2]; ring
      rw [h4]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h3
  have hp : ∃ κ ∈ Icc (-1 : ℝ) 1, pl hv h a u = flp a (rim v R n κ) := by
    have haf := P144.after_some hn
    have h0 : flp a (rim v R n 1) = diameterPoint v t := by
      simp only [rim, one_pow, sub_self, Real.sqrt_zero, mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
      rw [P144.flp_ofReal, P144.pos_eq hn]; simp [diameterPoint]
    by_cases k : u = contourBefore v a t ∨ u = contourAfter v a t
    · exact ⟨1, by norm_num, by rw [h0]; exact P144.tip_place hv h (u := oap hv ht hu) ⟨ht, k⟩⟩
    · push Not at k
      have h1 := lt_of_le_of_ne hu.1 (Ne.symm k.1)
      have h2 := lt_of_le_of_ne hu.2 k.2
      have h3 : u = contourBefore v a t + jumpDuration n * ((1 + (2 * (u - contourBefore v a t) / jumpDuration n - 1)) / 2) := by
        field_simp; ring
      have h4 : 2 * (u - contourBefore v a t) / jumpDuration n - 1 ∈ Ioo (-1 : ℝ) 1 := by
        have p1 : 0 < 2 * (u - contourBefore v a t) / jumpDuration n := div_pos (by linarith) hd
        have p2 : 2 * (u - contourBefore v a t) / jumpDuration n < 2 := by rw [div_lt_iff₀ hd]; linarith
        constructor <;> linarith
      exact ⟨_, Ioo_subset_Icc_self h4, P144.rim_place hv h (u := oap hv ht hu) hn h4 h3⟩
  obtain ⟨κ, hκ, e⟩ := hp
  rw [e, hc, ← flp_sub, P144.norm_flp]
  exact key κ hκ

/-- The labels of an aperture run through the rim. -/
theorem rim_all {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) {z : ℂ}
    (hz : ‖z - tangentCenter v (model hv h) n‖ = R n / 2) : ∃ u ∈ Icc (contourBefore v a t) (contourAfter v a t), pl hv h a u = z := by
  have hR := (h n _ hn).1
  have hd := P144.duration_pos n
  have haf := P144.after_some hn
  have hD : tangentDisk v (model hv h) n = closedBall (tangentCenter v (model hv h) n) (R n / 2) := by
    unfold tangentDisk; rw [if_pos (by rw [hn]; rfl)]; rfl
  have hz' : z ∈ frontier (tangentDisk v (model hv h) n) := by
    rw [hD, frontier_closedBall _ (by positivity : R n / 2 ≠ 0), mem_sphere_iff_norm]; exact hz
  obtain ⟨u, h1, h2, h3⟩ := P144.cover_rim hv h hn hz'
  obtain ⟨⟨b, x⟩, h0, hE⟩ := u
  dsimp only at h1 h3
  subst h1
  refine ⟨x, ?_, h2⟩
  rcases h3 with h3 | ⟨κ, hκ, h3⟩
  · rcases h3.2 with e | e <;> rw [show x = _ from e] <;> constructor <;> linarith
  · rw [h3, haf]; constructor <;> nlinarith [hκ.1, hκ.2]

end CriticalFK.P472
