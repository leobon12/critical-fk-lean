import CriticalFK.P288Affine
import CriticalFK.P288Limit
import InteractingSLE.Foundations.Strip.Horizontal

/-! P288, 10: from a time at which `q` is relatively near to the force point, the relative positions change little as long as the gap is positive. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P288

namespace Ode

variable {X : ℝ → ℝ} {t s : ℝ} {u v : ℝ → ℂ}

theorem Sol.mono (h : Sol X t s v) {r : ℝ} (hr : r ≤ s) : Sol X t r v := ⟨h.cont, h.ne, fun a ha => h.der a ⟨ha.1, ha.2.trans_le hr⟩⟩

/-- The estimate with the hypothesis at the first time. -/
theorem fwd (hX : Continuous X) (hp : ∀ r, 0 < X r) (hu : Sol X t s u) (hv : Sol X t s v) {θ K M : ℝ} (hK : 0 < K)
    (hE : ∀ r ∈ Icc t s, X t ≤ K * X r * Real.exp (3 / 2 * clk X t r)) (h0 : ‖u t‖ ≤ θ * X t) (hun : ∀ r ∈ Icc t s, u r ≠ 0) (hM : 1 ≤ M) (hts : t ≤ s)
    (hs : 576 * M ^ 2 * θ * K ≤ 1) (hvt : ‖v t‖ ≤ M * ‖u t‖) :
    ∀ r ∈ Icc t s, ‖v r‖ ≤ 2 * M * ‖u r‖ ∧ ‖v t / ‖u t‖ - v r / ‖u r‖‖ ≤ 288 * M ^ 2 * θ * K := by
  have hθ : 0 ≤ θ := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) (hp t)
    linarith [norm_nonneg (u t)]
  have hθK : 0 ≤ θ * K := mul_nonneg hθ hK.le
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have h1 : 72 * (2 * M) * θ * K ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM2 hθK]
  have up : ∀ r ∈ Icc t s, 0 < ‖u r‖ := fun r hr => norm_pos_iff.2 (hun r hr)
  have step : ∀ r ∈ Icc t s, ‖v r‖ ≤ 2 * M * ‖u r‖ → ‖v t / ‖u t‖ - v r / ‖u r‖‖ ≤ 288 * M ^ 2 * θ * K := fun r hr hvr => by
    have := affine hX hp (hu.mono hr.2) (hv.mono hr.2) hr.1 hK (fun a ha => hE a ⟨ha.1, ha.2.trans hr.2⟩) h0 (hun t ⟨le_rfl, hts⟩) (M := 2 * M)
      (by linarith) h1 hvr
    refine this.trans (le_of_eq (by ring))
  have strict : ∀ r ∈ Icc t s, ‖v r‖ ≤ 2 * M * ‖u r‖ → ‖v r‖ < 2 * M * ‖u r‖ := fun r hr hvr => by
    have h2 := step r hr hvr
    have h3 := norm_sub_norm_le (v r / ‖u r‖) (v t / ‖u t‖)
    rw [norm_sub_rev] at h3
    have h4 : ‖v t / ‖u t‖‖ ≤ M := by
      rw [norm_div, Complex.norm_real, norm_norm, div_le_iff₀ (up t ⟨le_rfl, hts⟩)]; exact hvt
    have h5 : ‖v r / ‖u r‖‖ = ‖v r‖ / ‖u r‖ := by rw [norm_div, Complex.norm_real, norm_norm]
    have h6 : ‖v r‖ / ‖u r‖ < 2 * M := by rw [← h5]; linarith
    rwa [div_lt_iff₀ (up r hr)] at h6
  let f : ℝ → ℝ := fun r => 2 * M * ‖u r‖ - ‖v r‖
  have hf : Continuous f := (continuous_const.mul hu.cont.norm).sub hv.cont.norm
  let S : Set ℝ := {r | ∀ a, t ≤ a → a < r → 0 ≤ f a}
  have hS : IsClosed S := by
    have : S = ⋂ (a : ℝ) (_ : t ≤ a) (_ : ¬ 0 ≤ f a), Iic a := by
      ext r
      simp only [S, mem_ofPred_eq, mem_iInter, mem_Iic]
      exact ⟨fun h a ha hn => not_lt.1 fun hl => hn (h a ha hl), fun h a ha hl => by_contra fun hn => absurd hl (not_lt.2 (h a ha hn))⟩
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_Iic
  have at' : ∀ r ∈ Icc t s, r ∈ S → 0 ≤ f r := fun r hr hrS => by
    rcases eq_or_lt_of_le hr.1 with h | h
    · rw [← h]
      have := mul_nonneg (by linarith : 0 ≤ M) (norm_nonneg (u t))
      show 0 ≤ 2 * M * ‖u t‖ - ‖v t‖
      linarith
    · refine ge_of_tendsto (hf.continuousWithinAt (s := Iio r)) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with a h2 h3
      exact hrS a (le_of_lt h3) h2
  have hall : Icc t s ⊆ S := by
    refine (hS.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin (fun a h2 h3 => absurd h3 (not_lt.2 h2)) fun r hr => ?_
    have hr' : r ∈ Icc t s := ⟨hr.2.1, hr.2.2.le⟩
    have h2 : 0 < f r := by have := strict r hr' (by linarith [show 0 ≤ 2 * M * ‖u r‖ - ‖v r‖ from at' r hr' hr.1]); show 0 < 2 * M * ‖u r‖ - ‖v r‖; linarith
    obtain ⟨b, hb, hb'⟩ := exists_Ico_subset_of_mem_nhds (hf.continuousAt.eventually (lt_mem_nhds h2)) ⟨r + 1, by linarith⟩
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx a ha hax
    rcases lt_or_ge a r with h3 | h3
    · exact hr.1 a ha h3
    · exact (show 0 < f a from hb' ⟨h3, hax.trans hx.2⟩).le
  intro r hr
  have h2 : ‖v r‖ ≤ 2 * M * ‖u r‖ := by have : 0 ≤ 2 * M * ‖u r‖ - ‖v r‖ := at' r hr (hall hr); linarith
  exact ⟨h2, step r hr h2⟩

end Ode

namespace Geo

open IGBlueprint IGBlueprint.Lib
open QuantumZipper (fwdHull fwdMap IsForwardSol)

/-- A sample whose force points solve their equations. -/
structure Eqs (l r : ℝ) (a : Stage) : Prop extends Reg l r a where
  int : ∀ (s : Side) (t : ℝ), 0 ≤ t → IntervalIntegrable (fun u : ℝ => 2 / (a.V s 0 u.toNNReal - a.W u.toNNReal)) volume 0 t
  eqV : ∀ (s : Side) (t : ℝ≥0), a.V s 0 t = ∫ u in (0 : ℝ)..t, 2 / (a.V s 0 u.toNNReal - a.W u.toNNReal)

variable {l r : ℝ} {a : Stage}

theorem Reg.cgap (h : Reg l r a) (s : Side) : Continuous (gap a s) := continuous_const.mul ((h.cV s).sub h.cont)

theorem sgnC (s : Side) : (s.sign : ℂ) * s.sign = 1 := by exact_mod_cast sign_sq s

theorem sgn_ne (s : Side) : (s.sign : ℂ) ≠ 0 := fun h => by simpa [h] using sgnC s

theorem fwd_eq (s : Side) (t : ℝ≥0) (z : ℂ) : fwdMap (drv a) t z = s.sign * (gap a s t + pos a s t z) := by
  rw [pos]; linear_combination -(fwdMap (drv a) t z) * sgnC s

theorem pos_im (s : Side) (t : ℝ≥0) (z : ℂ) : (pos a s t z).im = s.sign * (fwdMap (drv a) t z).im := by
  simp [pos, Complex.sub_im]

/-- The solution of the flow with clamped time. -/
theorem sol (h : Eqs l r a) (σ : Side) {t s : ℝ≥0} (hts : t ≤ s) (hg : ∀ u, t ≤ u → u ≤ s → 0 < gap a σ u) {z : ℂ}
    (hz : ∃ u, IsForwardSol (drv a) z s u) :
    Ode.Sol (fun r => gap a σ (max t (min r.toNNReal s))) t s (fun r => pos a σ (max t (min r.toNNReal s)) z) := by
  obtain ⟨u, hu⟩ := hz
  have hu' : ∀ r : ℝ≥0, r ≤ s → fwdMap (drv a) r z = u r := fun r hr => QuantumZipper.ASep.fwdMap_eq_any hu ⟨r.2, NNReal.coe_le_coe.2 hr⟩
  let c : ℝ → ℝ≥0 := fun r => max t (min r.toNNReal s)
  have hc : Continuous c := continuous_const.max (continuous_real_toNNReal.min continuous_const)
  have hct : ∀ r, t ≤ c r := fun r => le_max_left _ _
  have hcs : ∀ r, c r ≤ s := fun r => max_le hts (min_le_right _ _)
  have hcid : ∀ r : ℝ, (t : ℝ) ≤ r → r ≤ s → (c r : ℝ) = r := fun r h1 h2 => by
    have h3 : t ≤ r.toNNReal := NNReal.le_toNNReal_of_coe_le h1
    have h4 : r.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 h2
    simp only [c, min_eq_left h4, max_eq_right h3, Real.coe_toNNReal r (t.2.trans h1)]
  have hgc : Continuous fun r => gap a σ (c r) := (h.cgap σ).comp hc
  have hguc : Continuous fun r => u (c r) := hu.1.comp_continuous (NNReal.continuous_coe.comp hc) fun r => ⟨(c r).2, NNReal.coe_le_coe.2 (hcs r)⟩
  have hune : ∀ r, u (c r) ≠ 0 := fun r => (hu.2 _ ⟨(c r).2, NNReal.coe_le_coe.2 (hcs r)⟩).1
  have hgne : ∀ r, (gap a σ (c r) : ℂ) ≠ 0 := fun r => Complex.ofReal_ne_zero.2 (hg _ (hct r) (hcs r)).ne'
  have hpc : ∀ r, pos a σ (c r) z = σ.sign * u (c r) - gap a σ (c r) := fun r => by rw [pos, hu' _ (hcs r)]
  let g : ℝ → ℂ := fun r => σ.sign * (2 / u (c r)) - 2 / gap a σ (c r)
  have hgC : Continuous g := (continuous_const.mul (continuous_const.div hguc hune)).sub (continuous_const.div (Complex.continuous_ofReal.comp hgc) hgne)
  have hform : ∀ r : ℝ, (t : ℝ) ≤ r → r ≤ s → pos a σ (c r) z = pos a σ t z + ∫ x in (t : ℝ)..r, g x := by
    intro r h1 h2
    have h0r : (0 : ℝ) ≤ r := t.2.trans h1
    have e1 := (hu.2 r ⟨h0r, h2⟩).2
    have e2 := (hu.2 t ⟨t.2, NNReal.coe_le_coe.2 hts⟩).2
    have hcr := hcid r h1 h2
    have hcr' : c r = r.toNNReal := NNReal.coe_injective (by rw [hcr, Real.coe_toNNReal r h0r])
    have v1 := h.eqV σ (c r)
    have v2 := h.eqV σ t
    have iu : ∀ b : ℝ, 0 ≤ b → b ≤ s → IntervalIntegrable (fun x => 2 / u x) volume 0 b := fun b hb hbs => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hb]
      exact continuousOn_const.div (hu.1.mono (Icc_subset_Icc_right hbs)) fun x hx => (hu.2 x ⟨hx.1, hx.2.trans hbs⟩).1
    have d1 := intervalIntegral.integral_interval_sub_left (iu r h0r h2) (iu t t.2 (NNReal.coe_le_coe.2 hts))
    have d2 := intervalIntegral.integral_interval_sub_left (h.int σ r h0r) (h.int σ t t.2)
    have hsplit : ∫ x in (t : ℝ)..r, g x = σ.sign * (∫ x in (t : ℝ)..r, 2 / u x) - σ.sign * ((∫ x in (t : ℝ)..r, 2 / (a.V σ 0 x.toNNReal - a.W x.toNNReal) : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le h1] at hx
        have hx1 := hcid x hx.1 (hx.2.trans h2)
        have hx2 : c x = x.toNNReal := NNReal.coe_injective (by rw [hx1, Real.coe_toNNReal x (t.2.trans hx.1)])
        have hx3 := hgne x
        simp only [g]
        rw [hx1, hx2] at *
        congr 1
        have hJ : (a.V σ 0 x.toNNReal - a.W x.toNNReal : ℝ) ≠ 0 := fun e => hx3 (by simp [gap, e])
        have hJ' : ((a.V σ 0 x.toNNReal : ℂ) - a.W x.toNNReal) ≠ 0 := by exact_mod_cast hJ
        simp only [gap]
        push_cast
        rw [mul_div_assoc', div_eq_div_iff (mul_ne_zero (sgn_ne σ) hJ') hJ']
        linear_combination (-(2 : ℂ) * ((a.V σ 0 x.toNNReal : ℂ) - a.W x.toNNReal)) * sgnC σ
      · exact ((iu t t.2 (NNReal.coe_le_coe.2 hts)).symm.trans (iu r h0r h2)).const_mul _
      · have h9 := (h.int σ t t.2).symm.trans (h.int σ r h0r)
        exact IntervalIntegrable.const_mul ⟨h9.1.ofReal, h9.2.ofReal⟩ _
    rw [hpc r, hcr, hsplit, ← d1, ← d2, pos, hu' t hts, e1, e2]
    simp only [gap]
    rw [v1, v2, hcr]
    rw [hcr']
    simp only [drv, Real.toNNReal_coe]
    push_cast
    ring_nf
  refine ⟨?_, fun r => ?_, fun r hr => ?_⟩
  · refine Continuous.congr ((continuous_const.mul hguc).sub (Complex.continuous_ofReal.comp hgc)) fun r => (hpc r).symm
  · show (gap a σ (c r) : ℂ) + pos a σ (c r) z ≠ 0
    rw [hpc, add_sub_cancel]
    exact mul_ne_zero (sgn_ne σ) (hune r)
  · have h1 : HasDerivAt (fun r : ℝ => pos a σ t z + ∫ x in (t : ℝ)..r, g x) (g r) r :=
      (intervalIntegral.integral_hasDerivAt_right (hgC.intervalIntegrable _ _) (hgC.stronglyMeasurableAtFilter _ _) hgC.continuousAt).const_add _
    have h2 : HasDerivWithinAt (fun r => pos a σ (c r) z) (g r) (Ici r) r := by
      refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (hform r hr.1 hr.2.le)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr.2)] with x hx hx'
      exact hform x (hr.1.trans hx) hx'
    refine h2.congr_deriv ?_
    have h3 := hgne r
    have h4 := hune r
    have h5 := sgn_ne σ
    show σ.sign * (2 / u (c r)) - 2 / gap a σ (c r) = -2 * pos a σ (c r) z / (gap a σ (c r) * (gap a σ (c r) + pos a σ (c r) z))
    rw [hpc r, add_sub_cancel]
    have h6 := sgnC σ
    field_simp
    linear_combination (gap a σ (c r) : ℂ) * h6

end Geo

end CriticalFK.P288
