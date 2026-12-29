import CriticalFK.P30LogLen
import CriticalFK.P30RingEL
import CriticalFK.S15DefsGeometry

/-! P515: a closed Jordan ring is not a whole surface which becomes a plane when a point of the
outer boundary is taken out: the middle circle would be contractible in the punctured plane. -/

noncomputable section
open Set Filter Topology
namespace CriticalFK.P515
open CriticalFK.S15 CriticalFK.P30

/-- Logarithm of the middle circle. -/
def mlog : Curve ℂ := ⟨fun t => (Real.log (3 / 2) : ℂ) + (2 * Real.pi * (t : ℝ) : ℝ) * Complex.I,
  by fun_prop⟩

theorem norm_mid (t : Time) : ‖Complex.exp (mlog t)‖ = 3 / 2 := by
  rw [Complex.norm_exp]
  have : (mlog t).re = Real.log (3 / 2) := by
    change ((Real.log (3 / 2) : ℂ) + (2 * Real.pi * (t : ℝ) : ℝ) * Complex.I).re = _
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.ofReal_re]
  rw [this, Real.exp_log (by norm_num)]

theorem mid_mem (t : Time) : 1 ≤ ‖Complex.exp (mlog t)‖ ∧ ‖Complex.exp (mlog t)‖ ≤ 2 := by
  rw [norm_mid]; norm_num

/-- The middle circle. -/
def mid : C(Time, ClosedRing) := ⟨fun t => ⟨Complex.exp (mlog t), mid_mem t⟩,
  (Complex.continuous_exp.comp mlog.continuous).subtype_mk mid_mem⟩

theorem mid_closed : mid ⟨1, by norm_num⟩ = mid ⟨0, by norm_num⟩ := by
  apply Subtype.ext
  change Complex.exp ((Real.log (3 / 2) : ℂ) + (2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I) =
    Complex.exp ((Real.log (3 / 2) : ℂ) + (2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I)
  rw [Complex.exp_add, Complex.exp_add]
  congr 1
  push_cast
  rw [mul_one, mul_zero, zero_mul, Complex.exp_two_pi_mul_I, Complex.exp_zero]

theorem ring_compact : CompactSpace ClosedRing := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · exact (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
      fun z hz => mem_closedBall_zero_iff.2 hz.2

theorem not_surjective {Y : Type*} [TopologicalSpace Y] [T2Space Y] (a : C(ClosedRing, Y))
    (ha : Function.Injective a) (w : ClosedRing) (hw : ‖w.val‖ = 2) (g : C(ℂ, Y)) (h : Y → ℂ)
    (hc : ∀ y, y ≠ a w → ContinuousAt h y) (hgh : ∀ y, y ≠ a w → g (h y) = y) :
    ¬ Function.Surjective a := by
  intro hs
  have := ring_compact
  let e : ClosedRing ≃ₜ Y :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective a ⟨ha, hs⟩) a.continuous
  have he : ∀ z, e.symm (a z) = z := fun z => e.symm_apply_apply z
  have hm : ∀ t, a (mid t) ≠ a w := fun t e => by
    have h1 : ‖(mid t).val‖ = ‖w.val‖ := by rw [ha e]
    have h2 : ‖(mid t).val‖ = 3 / 2 := norm_mid t
    rw [h2, hw] at h1; norm_num at h1
  have hk : Continuous fun t => h (a (mid t)) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := h) (f := fun t => a (mid t)) (hc _ (hm t))
      (a.continuous.comp mid.continuous).continuousAt
  let G : C(Time × Time, ℂ) :=
    ⟨fun p => (e.symm (g (((1 - (p.1 : ℝ) : ℝ) : ℂ) * h (a (mid p.2))))).val, by
      refine continuous_subtype_val.comp (e.symm.continuous.comp (g.continuous.comp ?_))
      exact (by fun_prop : Continuous fun p : Time × Time => ((1 - (p.1 : ℝ) : ℝ) : ℂ)).mul
        (hk.comp continuous_snd)⟩
  have hG0 : ∀ p, G p ≠ 0 := fun p e0 => by
    have := (e.symm (g (((1 - (p.1 : ℝ) : ℝ) : ℂ) * h (a (mid p.2))))).2.1
    have e1 : (e.symm (g (((1 - (p.1 : ℝ) : ℝ) : ℂ) * h (a (mid p.2))))).val = 0 := e0
    rw [e1, norm_zero] at this; norm_num at this
  obtain ⟨F, hF⟩ := exists_log_square G hG0
  let o : Time := ⟨0, by norm_num⟩
  let i : Time := ⟨1, by norm_num⟩
  have g0 : ∀ t, G (o, t) = Complex.exp (mlog t) := fun t => by
    change (e.symm (g (((1 - (0 : ℝ) : ℝ) : ℂ) * h (a (mid t))))).val = _
    rw [sub_zero, Complex.ofReal_one, one_mul, hgh _ (hm t), he]; rfl
  have g1 : ∀ s t, G (i, s) = G (i, t) := fun s t => by
    change (e.symm (g (((1 - (1 : ℝ) : ℝ) : ℂ) * h (a (mid s))))).val =
      (e.symm (g (((1 - (1 : ℝ) : ℝ) : ℂ) * h (a (mid t))))).val
    rw [sub_self, Complex.ofReal_zero, zero_mul, zero_mul]
  have g2 : ∀ s, G (s, i) = G (s, o) := fun s => by
    change (e.symm (g (_ * h (a (mid i))))).val = (e.symm (g (_ * h (a (mid o))))).val
    rw [show mid i = mid o from mid_closed]
  have per := const_exp (φ := ⟨fun s => F (s, i) - F (s, o), by fun_prop⟩) (fun s t => by
      have : ∀ s, Complex.exp (F (s, i) - F (s, o)) = 1 := fun s => by
        rw [Complex.exp_sub, hF, hF, g2, div_self (hG0 _)]
      exact (this s).trans (this t).symm) o i
  have fin := const_exp (φ := ⟨fun t => F (i, t), by fun_prop⟩) (fun s t => by
      change Complex.exp (F (i, s)) = Complex.exp (F (i, t))
      rw [hF, hF]; exact g1 s t) i o
  have start := const_exp (φ := ⟨fun t => F (o, t) - mlog t, by fun_prop⟩) (fun s t => by
      have : ∀ t, Complex.exp (F (o, t) - mlog t) = 1 := fun t => by
        rw [Complex.exp_sub, hF, g0, div_self (Complex.exp_ne_zero _)]
      exact (this s).trans (this t).symm) i o
  change F (o, i) - F (o, o) = F (i, i) - F (i, o) at per
  change F (i, i) = F (i, o) at fin
  change F (o, i) - mlog i = F (o, o) - mlog o at start
  have h1 : mlog i = mlog o := by linear_combination per + fin - start
  have h2 : ((Real.log (3 / 2) : ℂ) + (2 * Real.pi * (1 : ℝ) : ℝ) * Complex.I).im =
      ((Real.log (3 / 2) : ℂ) + (2 * Real.pi * (0 : ℝ) : ℝ) * Complex.I).im :=
    congrArg Complex.im h1
  simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
    mul_zero, zero_add] at h2
  linarith [Real.pi_pos]

end CriticalFK.P515
