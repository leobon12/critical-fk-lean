import CriticalFK.P432CSide
import CriticalFK.P284Dens
import Mathlib.Probability.Distributions.Beta

/-! P432, part 20: the laws of the two lengths of `D_1` and `D_3` under scaling. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 quadrant beadDensity chainDensity)
open CriticalFK.P434 (q3_chain)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField}

theorem ofReal_rpow_mul {t : ℝ} (ht : 0 < t) (a b : ℝ) : ENNReal.ofReal (t ^ a) * ENNReal.ofReal (t ^ b) = ENNReal.ofReal (t ^ (a + b)) := by
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), Real.rpow_add ht]

theorem hom {d : ℝ} {n : ℝ × ℝ → ℝ≥0∞} (mn : Measurable n)
    (hn : ∀ t : ℝ, 0 < t → ∀ᵐ p ∂volume.restrict quadrant, n (t * p.1, t * p.2) = ENNReal.ofReal (t ^ d) * n p) {t : ℝ} (ht : 0 < t)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in quadrant, n p * g (t * p.1, t * p.2) = ENNReal.ofReal (t ^ (-2 - d)) * ∫⁻ p in quadrant, n p * g p := by
  have mq : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  have h1 := P284.lint_scale ht (quadrant.indicator fun p => n p * g p) ((mn.mul hg).indicator mq)
  have mt : Measurable fun p : ℝ × ℝ => (t * p.1, t * p.2) := (measurable_fst.const_mul t).prodMk (measurable_snd.const_mul t)
  have h2 : ∀ p : ℝ × ℝ, quadrant.indicator (fun p => n p * g p) (t * p.1, t * p.2) = quadrant.indicator (fun p => n (t * p.1, t * p.2) * g (t * p.1, t * p.2)) p := by
    intro p
    have e : (t * p.1, t * p.2) ∈ quadrant ↔ p ∈ quadrant := by
      show 0 < t * p.1 ∧ 0 < t * p.2 ↔ 0 < p.1 ∧ 0 < p.2
      rw [mul_pos_iff_of_pos_left ht, mul_pos_iff_of_pos_left ht]
    by_cases h : p ∈ quadrant
    · rw [indicator_of_mem h, indicator_of_mem (e.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.1 h')]
  simp only [h2] at h1
  rw [lintegral_indicator mq, lintegral_indicator mq] at h1
  have h3 : ∫⁻ p in quadrant, n (t * p.1, t * p.2) * g (t * p.1, t * p.2) = ENNReal.ofReal (t ^ d) * ∫⁻ p in quadrant, n p * g (t * p.1, t * p.2) := by
    have m1 : Measurable fun p : ℝ × ℝ => n p * g (t * p.1, t * p.2) := mn.mul (hg.comp mt)
    rw [← lintegral_const_mul _ m1]
    exact lintegral_congr_ae ((hn t ht).mono fun p hp => by simp only [hp, mul_assoc])
  rw [h1, h3, show t ^ 2 = t ^ (2 : ℝ) by norm_num, ← mul_assoc, ← mul_assoc, ofReal_rpow_mul ht, ofReal_rpow_mul ht,
    show -2 - d + 2 + d = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem hom_one (hG : Ok3 G) {t : ℝ} (ht : 0 < t) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, g (t * tl hG .left (plainBeads 2 r), t * tl hG .right (plainBeads 2 r)) ∂D1 =
      ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ∫⁻ r, g (tl hG .left (plainBeads 2 r), tl hG .right (plainBeads 2 r)) ∂D1 := by
  have h := q3_chain 2 P291.near_two
  rw [P291.weight_two] at h
  have h5 := h.2.2.2.2.1
  have mL : Measurable (S41.chainLens 2) := (P291.measurable_chainLen .left).ennreal_toReal.prodMk (P291.measurable_chainLen .right).ennreal_toReal
  have mn : Measurable (chainDensity 2 1) := Measure.measurable_rnDeriv _ _
  have key : ∀ {f : ℝ × ℝ → ℝ≥0∞}, Measurable f → ∫⁻ r, f (tl hG .left (plainBeads 2 r), tl hG .right (plainBeads 2 r)) ∂D1 =
      ∫⁻ p in quadrant, chainDensity 2 1 p * f p := fun {f} hf => by
    have e1 : ∫⁻ r, f (tl hG .left (plainBeads 2 r), tl hG .right (plainBeads 2 r)) ∂D1 = ∫⁻ r, f (S41.chainLens 2 r) ∂D1 :=
      lintegral_congr_ae ((gd_one hG).mono fun r hr => by
        show f _ = f _
        rw [tl_eq hG _ hr, tl_eq hG _ hr]; rfl)
    rw [e1, ← lintegral_map hf mL, h5]
    exact lintegral_withDensity_eq_lintegral_mul _ mn hf
  have mt : Measurable fun p : ℝ × ℝ => (t * p.1, t * p.2) := (measurable_fst.const_mul t).prodMk (measurable_snd.const_mul t)
  rw [key hg]
  refine (key (hg.comp mt)).trans ((hom mn h.2.2.2.2.2.2.1 ht hg).trans ?_)
  have e : -2 - (S41.rate 2 (S41.beadWeight 2) - 2) = (-(1 / 2) : ℝ) := by
    rw [show S41.beadWeight 2 = 3 by norm_num [S41.beadWeight], S41.rate_two_three]; norm_num
  rw [e]

theorem hom_three {t : ℝ} (ht : 0 < t) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ h, g (t * rl .left h, t * rl .right h) ∂D3 = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ∫⁻ h, g (rl .left h, rl .right h) ∂D3 := by
  have w : S41.beadWeight 2 = 3 := by norm_num [S41.beadWeight]
  have h := P280.Q3_density_of S41.beadWeight (Or.inr rfl) 2 P291.near_two
  rw [w] at h
  have mL : Measurable (S41.sideLens 2) := (measurable_rl .left).prodMk (measurable_rl .right)
  have mn : Measurable (beadDensity 2 3) := Measure.measurable_rnDeriv _ _
  have key : ∀ {f : ℝ × ℝ → ℝ≥0∞}, Measurable f → ∫⁻ h, f (rl .left h, rl .right h) ∂D3 = ∫⁻ p in quadrant, beadDensity 2 3 p * f p := fun {f} hf => by
    have e1 : ∫⁻ h, f (S41.sideLens 2 h) ∂D3 = ∫⁻ p, f p ∂(volume.restrict quadrant).withDensity (beadDensity 2 3) := by
      rw [← h.1]; exact (lintegral_map hf mL).symm
    exact e1.trans (lintegral_withDensity_eq_lintegral_mul _ mn hf)
  have mt : Measurable fun p : ℝ × ℝ => (t * p.1, t * p.2) := (measurable_fst.const_mul t).prodMk (measurable_snd.const_mul t)
  rw [key hg]
  refine (key (hg.comp mt)).trans ((hom mn h.2.2.1 ht hg).trans ?_)
  have e : -2 - (-2 - S41.rate 2 3) = (1 / 2 : ℝ) := by rw [S41.rate_two_three]; norm_num
  rw [e]

/-! ## The factor of the second side -/

theorem ww_mul {t : ℝ} (ht : 0 < t) (u : ℝ) : ww (t * u) = ENNReal.ofReal (t ^ (-(1 / 2) : ℝ)) * ww u := by
  unfold ww
  by_cases h : 0 < u
  · rw [ite_eq_left h, ite_eq_left (mul_pos ht h), Real.mul_rpow ht.le h.le, ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h ((mul_pos_iff_of_pos_left ht).1 h'), mul_zero]

theorem ll_mul (M : ℝ) {t : ℝ} (ht : 0 < t) (a b s : ℝ) : ll M (t * a, t * b, t * s) = ENNReal.ofReal t * ll M (a, b, s) := by
  unfold ll
  rw [← ENNReal.ofReal_mul ht.le]
  congr 1
  show min (t * a + t * b) (M * (t * s)) - t * a = t * (min (a + b) (M * s) - a)
  rw [mul_sub, mul_min_of_nonneg _ _ ht.le]
  congr 2 <;> ring

theorem Ac_scale (hG : Ok3 G) (M : ℝ) {t : ℝ} (ht : 0 < t) : Ac hG M t = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * Ac hG M 1 := by
  have mB : ∀ s : ℝ, Measurable fun p : (ℝ × ℝ) × ℝ × ℝ => ww (p.1.1 + p.2.1 - s) * ll M (p.1.2, p.2.2, s) := fun s =>
    (measurable_ww.comp ((measurable_fst.fst.add measurable_snd.fst).sub_const s)).mul
      ((measurable_ll M).comp (measurable_fst.snd.prodMk (measurable_snd.snd.prodMk measurable_const)))
  -- the inner integral as a function of the lengths of the chain
  let J : ℝ → ℝ × ℝ → ℝ≥0∞ := fun s p => ∫⁻ h, ww (p.1 + rl .left h - s) * ll M (p.2, rl .right h, s) ∂D3
  have mJ : ∀ s, Measurable (J s) := fun s => Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × ℝ) × HField => ww (q.1.1 + rl .left q.2 - s) * ll M (q.1.2, rl .right q.2, s))
    (Measurable.comp (g := fun p : (ℝ × ℝ) × ℝ × ℝ => ww (p.1.1 + p.2.1 - s) * ll M (p.1.2, p.2.2, s))
      (f := fun q : (ℝ × ℝ) × HField => (q.1, rl .left q.2, rl .right q.2)) (mB s)
      (measurable_fst.prodMk (((measurable_rl .left).comp measurable_snd).prodMk ((measurable_rl .right).comp measurable_snd))))
  have h1 : ∀ p : ℝ × ℝ, J t (t * p.1, t * p.2) = J 1 p := fun p => by
    have m1 : ∀ (a b s : ℝ), Measurable fun x : ℝ × ℝ => ww (a + x.1 - s) * ll M (b, x.2, s) := fun a b s =>
      (measurable_ww.comp ((measurable_fst.const_add a).sub_const s)).mul ((measurable_ll M).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_const)))
    have k := hom_three ht (m1 (t * p.1) (t * p.2) t)
    have k2 : ∀ x y : ℝ, ww (t * p.1 + t * x - t) * ll M (t * p.2, t * y, t) = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        (ww (p.1 + x - 1) * ll M (p.2, y, 1)) := fun x y => by
      have e1 := ll_mul M ht p.2 y 1
      rw [mul_one] at e1
      rw [show t * p.1 + t * x - t = t * (p.1 + x - 1) by ring, ww_mul ht, e1, mul_mul_mul_comm]
      congr 1
      have e2 := ofReal_rpow_mul ht (-(1 / 2)) 1
      rw [Real.rpow_one] at e2
      rw [e2]; norm_num
    have m2 : Measurable fun h : HField => ww (p.1 + rl .left h - 1) * ll M (p.2, rl .right h, 1) := body_one hG M 1 p.1 p.2
    have k3 : ∫⁻ h, ww (t * p.1 + t * rl .left h - t) * ll M (t * p.2, t * rl .right h, t) ∂D3 = ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * J 1 p := by
      simp only [k2]
      exact lintegral_const_mul _ m2
    have c0 : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.rpow_pos_of_pos ht _
    exact ((ENNReal.mul_right_inj c0 ENNReal.ofReal_ne_top).1 (k3.symm.trans k)).symm
  have h2 := hom_one hG ht (mJ t)
  simp only [show ∀ a b : ℝ, J t (t * a, t * b) = J 1 (a, b) from fun a b => h1 (a, b)] at h2
  show ∫⁻ r, J t (tl hG .left (plainBeads 2 r), tl hG .right (plainBeads 2 r)) ∂D1 = _ * ∫⁻ r, J 1 (tl hG .left (plainBeads 2 r), tl hG .right (plainBeads 2 r)) ∂D1
  rw [h2, ← mul_assoc, ofReal_rpow_mul ht]
  norm_num

end CriticalFK.P432
