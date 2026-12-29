import CriticalFK.P288Tail
import MoT.S12GB

/-! P288, 11: from a good time on: the pocket of `q` closes on this side, and the positions at this time are almost the positions in the chart. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CriticalFK.P288.Geo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5ZE
open IGBlueprint.Lib.N4_5ZH (lc)
open QuantumZipper (fwdHull fwdMap IsForwardSol)

variable {l r : ℝ} {a : Stage}

/-- The point `z` is not swallowed at time `t`. -/
def Al (a : Stage) (t : ℝ≥0) (z : ℂ) : Prop := ∃ u, IsForwardSol (drv a) z t u

theorem Al.mono {t s : ℝ≥0} {z : ℂ} (h : Al a s z) (hts : t ≤ s) : Al a t z :=
  h.imp fun _ hu => QuantumZipper.isForwardSol_restrict hu t.2 (NNReal.coe_le_coe.2 hts)

theorem Al.im_pos (h : Reg l r a) {t : ℝ≥0} {z : ℂ} (hz : 0 < z.im) (ha : Al a t z) : 0 < (fwdMap (drv a) t z).im := by
  obtain ⟨u, hu⟩ := ha
  rw [QuantumZipper.ASep.fwdMap_eq_any hu (t := (t : ℝ)) ⟨t.2, le_rfl⟩]
  exact (QuantumZipper.im_isForwardSol_le h.cW hz hu).2 t ⟨t.2, le_rfl⟩

theorem Al.im_anti (h : Reg l r a) {t s : ℝ≥0} {z : ℂ} (hz : 0 < z.im) (ha : Al a s z) (hts : t ≤ s) :
    (fwdMap (drv a) s z).im ≤ (fwdMap (drv a) t z).im := by
  obtain ⟨u, hu⟩ := ha
  have hts' := NNReal.coe_le_coe.2 hts
  rw [QuantumZipper.ASep.fwdMap_eq_any hu (t := (s : ℝ)) ⟨s.2, le_rfl⟩, QuantumZipper.ASep.fwdMap_eq_any hu (t := (t : ℝ)) ⟨t.2, hts'⟩]
  exact (QuantumZipper.im_isForwardSol_le h.cW hz hu).1 ⟨t.2, hts'⟩ ⟨s.2, le_rfl⟩ hts'

theorem abs_sign (s : Side) : |s.sign| = 1 := by cases s <;> simp [Side.sign]

theorem im_le_pos (s : Side) (t : ℝ≥0) (z : ℂ) : (fwdMap (drv a) t z).im ≤ ‖pos a s t z‖ := by
  have h1 := Complex.abs_im_le_norm (pos a s t z)
  rw [pos_im, abs_mul, abs_sign, one_mul] at h1
  exact (le_abs_self _).trans h1

theorem pos_ne (h : Reg l r a) (s : Side) {t : ℝ≥0} {z : ℂ} (hz : 0 < z.im) (ha : Al a t z) : pos a s t z ≠ 0 := fun e => by
  have := ha.im_pos h hz
  have h1 := im_le_pos (a := a) s t z
  rw [e, norm_zero] at h1
  linarith

/-- The bound of a good time: the gap does not fall too fast. -/
def Slow (a : Stage) (σ : Side) (K : ℝ) (t : ℝ≥0) : Prop :=
  ∀ r, t ≤ r → (∀ u, t ≤ u → u ≤ r → 0 < gap a σ u) → gap a σ t ≤ K * gap a σ r * Real.exp (3 / 2 * ∫ x in (t : ℝ)..r, 1 / gap a σ x.toNNReal ^ 2)

/-- What holds at a later time. -/
theorem core (h : Eqs l r a) (σ : Side) {t s : ℝ≥0} (hts : t ≤ s) (hg : ∀ u, t ≤ u → u ≤ s → 0 < gap a σ u) {q z : ℂ} (hq : 0 < q.im)
    {θ K M : ℝ} (hK : 0 < K) (hM : 1 ≤ M) (hs : 576 * M ^ 2 * θ * K ≤ 1) (hE : Slow a σ K t) (aq : Al a s q) (az : Al a s z)
    (h0 : ‖pos a σ t q‖ ≤ θ * gap a σ t) (h1 : ‖pos a σ t z‖ ≤ M * ‖pos a σ t q‖) :
    ‖pos a σ s q‖ ≤ θ * K * gap a σ s ∧ ‖pos a σ s z‖ ≤ 2 * M * ‖pos a σ s q‖ ∧
      ‖pos a σ t z / ‖pos a σ t q‖ - pos a σ s z / ‖pos a σ s q‖‖ ≤ 288 * M ^ 2 * θ * K := by
  let c : ℝ → ℝ≥0 := fun r => max t (min r.toNNReal s)
  have hc : Continuous c := continuous_const.max (continuous_real_toNNReal.min continuous_const)
  have hct : ∀ r, t ≤ c r := fun r => le_max_left _ _
  have hcs : ∀ r, c r ≤ s := fun r => max_le hts (min_le_right _ _)
  have hcid : ∀ r : ℝ, (t : ℝ) ≤ r → r ≤ s → c r = r.toNNReal := fun r h1 h2 => by
    simp only [c, min_eq_left (Real.toNNReal_le_iff_le_coe.2 h2), max_eq_right (NNReal.le_toNNReal_of_coe_le h1)]
  have ct : c t = t := by rw [hcid t le_rfl (NNReal.coe_le_coe.2 hts), Real.toNNReal_coe]
  have cs : c s = s := by rw [hcid s (NNReal.coe_le_coe.2 hts) le_rfl, Real.toNNReal_coe]
  have hX : Continuous fun r => gap a σ (c r) := (h.cgap σ).comp hc
  have hp : ∀ r, 0 < gap a σ (c r) := fun r => hg _ (hct r) (hcs r)
  have hu := sol h σ hts hg aq
  have hv := sol h σ hts hg az
  have hE' : ∀ r ∈ Icc (t : ℝ) s, gap a σ (c t) ≤ K * gap a σ (c r) * Real.exp (3 / 2 * Ode.clk (fun r => gap a σ (c r)) t r) := fun r hr => by
    have hr0 : (0 : ℝ) ≤ r := t.2.trans hr.1
    have h2 := hE (c r) (hct r) fun u hu hur => hg u hu (hur.trans (hcs r))
    rw [ct]
    have e : Ode.clk (fun r => gap a σ (c r)) t r = ∫ x in (t : ℝ)..(c r), 1 / gap a σ x.toNNReal ^ 2 := by
      rw [hcid r hr.1 hr.2, Real.coe_toNNReal r hr0]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hr.1] at hx
      simp only [hcid x hx.1 (hx.2.trans hr.2)]
    rw [e]; exact h2
  have hθ : 0 ≤ θ := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (hg t le_rfl hts)
    linarith [norm_nonneg (pos a σ t q)]
  have hθK : 0 ≤ θ * K := mul_nonneg hθ hK.le
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hθK8 : θ * K ≤ 1 / 8 := by nlinarith [mul_le_mul_of_nonneg_right hM2 hθK]
  have ts : (s : ℝ) ∈ Icc (t : ℝ) s := ⟨NNReal.coe_le_coe.2 hts, le_rfl⟩
  have h0' : ‖(fun r : ℝ => pos a σ (max t (min r.toNNReal s)) q) t‖ ≤ θ * (fun r : ℝ => gap a σ (max t (min r.toNNReal s))) t := by
    show ‖pos a σ (c t) q‖ ≤ θ * gap a σ (c t)
    rw [ct]; exact h0
  have h1' : ‖(fun r : ℝ => pos a σ (max t (min r.toNNReal s)) z) t‖ ≤ M * ‖(fun r : ℝ => pos a σ (max t (min r.toNNReal s)) q) t‖ := by
    show ‖pos a σ (c t) z‖ ≤ M * ‖pos a σ (c t) q‖
    rw [ct]; exact h1
  have k1 := Ode.small hX hp hu hK hE' h0' hθ hθK8 s ts
  have k2 := Ode.fwd hX hp hu hv hK hE' h0' (fun r hr => pos_ne h.toReg σ hq (aq.mono (hcs r))) hM ts.1 hs
    h1' s ts
  change ‖pos a σ (c s) q‖ ≤ θ * K * Real.exp (-Ode.clk (fun r => gap a σ (c r)) t s / 4) * gap a σ (c s) at k1
  change ‖pos a σ (c s) z‖ ≤ 2 * M * ‖pos a σ (c s) q‖ ∧ ‖pos a σ (c t) z / ‖pos a σ (c t) q‖ - pos a σ (c s) z / ‖pos a σ (c s) q‖‖ ≤ _ at k2
  rw [cs] at k1 k2
  rw [ct] at k2
  refine ⟨k1.trans (mul_le_mul_of_nonneg_right ?_ (hg s hts le_rfl).le), k2⟩
  have h3 := Ode.clk_nonneg hX hp ts.1
  exact mul_le_of_le_one_right hθK (Real.exp_le_one_iff.2 (by linarith))

/-- A point which is relatively near to the force point is not swallowed while the gap is positive. -/
theorem alive_of_near (h : Eqs l r a) (σ : Side) {t s : ℝ≥0} (hts : t ≤ s) (hg : ∀ u, t ≤ u → u ≤ s → 0 < gap a σ u) {z : ℂ} (hz : 0 < z.im)
    (az : Al a t z) (hn : ∀ u, t ≤ u → u ≤ s → Al a u z → ‖pos a σ u z‖ ≤ gap a σ u / 2) : Al a s z := by
  obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_Icc (a := t) (b := s)).exists_isMinOn (nonempty_Icc.2 hts) (h.toReg.cgap σ).continuousOn
  have h1 := hg u₀ hu₀.1 hu₀.2
  have h2 := az.im_pos h.toReg hz
  refine InteractingSLE.Strip.exists_isForwardSol_of_forall_le_norm (δ := min (gap a σ u₀ / 2) (fwdMap (drv a) t z).im) s.2 h.toReg.cW.continuousOn ⟨s.2, le_rfl⟩ hz
    (lt_min (by linarith) h2) fun x hx hal => ?_
  have hx' : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx.1
  have hxs : x.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hx.2
  have hal' : Al a x.toNNReal z := by unfold Al; rw [hx']; exact hal
  rcases le_total x.toNNReal t with h3 | h3
  · refine (min_le_right _ _).trans ((az.im_anti h.toReg hz h3).trans ?_)
    rw [hx']; exact Complex.im_le_norm _
  · refine (min_le_left _ _).trans ?_
    have h4 := hn _ h3 hxs hal'
    have h5 : gap a σ u₀ ≤ gap a σ x.toNNReal := hmin ⟨h3, hxs⟩
    have h6 := fwd_eq (a := a) σ x.toNNReal z
    rw [hx'] at h6
    rw [h6, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sign, one_mul]
    have h7 := norm_sub_le_norm_add (gap a σ x.toNNReal : ℂ) (pos a σ x.toNNReal z)
    rw [Complex.norm_real, Real.norm_of_nonneg (h1.le.trans h5)] at h7
    linarith

/-- **All later times at once.** -/
theorem tail (h : Eqs l r a) (σ : Side) {t s : ℝ≥0} (hts : t ≤ s) (hg : ∀ u, t ≤ u → u ≤ s → 0 < gap a σ u) {q z : ℂ} (hq : 0 < q.im) (hz : 0 < z.im)
    {θ K M : ℝ} (hK : 0 < K) (hM : 1 ≤ M) (hs : 576 * M ^ 2 * θ * K ≤ 1) (hE : Slow a σ K t) (aq : Al a t q) (az : Al a t z)
    (h0 : ‖pos a σ t q‖ ≤ θ * gap a σ t) (h1 : ‖pos a σ t z‖ ≤ M * ‖pos a σ t q‖) :
    Al a s q ∧ Al a s z ∧ ‖pos a σ s q‖ ≤ θ * K * gap a σ s ∧ ‖pos a σ s z‖ ≤ 2 * M * ‖pos a σ s q‖ ∧
      ‖pos a σ t z / ‖pos a σ t q‖ - pos a σ s z / ‖pos a σ s q‖‖ ≤ 288 * M ^ 2 * θ * K := by
  have hθ : 0 ≤ θ := by
    by_contra hn
    have := mul_neg_of_neg_of_pos (not_le.1 hn) (hg t le_rfl hts)
    linarith [norm_nonneg (pos a σ t q)]
  have hθK : 0 ≤ θ * K := mul_nonneg hθ hK.le
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM1 : 1 ≤ M ^ 2 := by nlinarith
  have n1 : 576 * (1 : ℝ) ^ 2 * θ * K ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM1 hθK]
  have n2 : 576 * M * (θ * K) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hM2 hθK]
  have aq' : ∀ u, t ≤ u → u ≤ s → Al a u q := fun u hu hus => by
    refine alive_of_near h σ hu (fun v hv hvu => hg v hv (hvu.trans hus)) hq aq fun v hv hvu hav => ?_
    have h2 := (core h σ hv (fun w hw hwv => hg w hw (hwv.trans (hvu.trans hus))) hq hK le_rfl n1 hE hav hav h0 (by rw [one_mul])).1
    have h3 := hg v hv (hvu.trans hus)
    nlinarith
  have az' : Al a s z := by
    refine alive_of_near h σ hts hg hz az fun v hv hvs hav => ?_
    obtain ⟨h2, h3, -⟩ := core h σ hv (fun w hw hwv => hg w hw (hwv.trans hvs)) hq hK hM hs hE (aq' v hv hvs) hav h0 h1
    have h4 := hg v hv hvs
    have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * M)
    nlinarith [mul_le_mul_of_nonneg_right n2 h4.le]
  exact ⟨aq' s hts le_rfl, az', core h σ hts hg hq hK hM hs hE (aq' s hts le_rfl) az' h0 h1⟩

end CriticalFK.P288.Geo
