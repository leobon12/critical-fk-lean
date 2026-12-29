import IGBlueprint.Lib.N4_5ZK
import IGBlueprint.Lib.N7_2FinLife

/-! P288, 8: the chart of a pocket, read in the forward flow shortly before the closing time. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P288.Geo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N4_5W IGBlueprint.Lib.N4_5ZE IGBlueprint.Lib.N4_5ZH IGBlueprint.Lib.N4_5ZI IGBlueprint.Lib.N4_5ZJ
open QuantumZipper (fwdHull fwdMap IsForwardSol)

/-- What is known of almost every sample. -/
structure Reg (l r : ℝ) (a : Stage) : Prop where
  gen : a.generated
  simple : N2_8.SimpleStage a
  top : a.life = ⊤
  cont : Continuous a.W
  zero : a.W 0 = 0
  tr : a.toDrive.transports (.adjacent l r)
  cV : ∀ s, Continuous (a.V s 0)
  sgn : ∀ (s : Side) t, 0 ≤ s.sign * (a.V s 0 t - a.W t)

variable {l r : ℝ} {a : Stage} {p : Pocket}

theorem sign_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]

/-- The driver. -/
abbrev drv (a : Stage) : ℝ → ℝ := fun r => a.W r.toNNReal

theorem Reg.cW (h : Reg l r a) : Continuous (drv a) := h.cont.comp continuous_real_toNNReal

/-- The gap on the side `s`. -/
def gap (a : Stage) (s : Side) (t : ℝ≥0) : ℝ := s.sign * (a.V s 0 t - a.W t)

/-- The point `z` at time `t`, seen from the force point of the side `s`. -/
def pos (a : Stage) (s : Side) (t : ℝ≥0) (z : ℂ) : ℂ := s.sign * fwdMap (drv a) t z - gap a s t

theorem Reg.good (h : Reg l r a) : N4_5ZF.Good a p := .inl (.inl h.top)

theorem lc_neBot' (h : Reg l r a) (hp : p.ofChord a.path) : (lc a p).NeBot := lc_neBot hp h.gen h.good h.simple

/-- **The limit**, in the normalization of the library. -/
theorem lim0 (h : Reg l r a) (hp : p.ofChord a.path) : ∃ lam mu : ℝ≥0 → ℝ, (∀ᶠ t in lc a p, 0 < lam t) ∧
    Tendsto (fun t => p.side.sign * mu t) (lc a p) atBot ∧
    Tendsto (fun t => lam t * (p.side.sign * gap a p.side t) + mu t) (lc a p) (𝓝 0) ∧
    ∀ w ∈ QuantumZipper.H, (∀ᶠ t : ℝ≥0 in lc a p, localCoord p.chart w ∉ fwdHull (drv a) t) ∧
      Tendsto (fun t : ℝ≥0 => (lam t : ℂ) * fwdMap (drv a) t (localCoord p.chart w) + mu t) (lc a p) (𝓝 w) := by
  have hl : N4_5ZF.Good a p := h.good
  refine ⟨lamF a p, muF a p, lam_pos hp h.gen h.simple hl h.cW h.zero, ?_, ?_, fun w hw => ?_⟩
  · cases hsd : p.side
    · have := lim_top hp h.gen h.simple hl h.cW h.zero hsd (f := fun _ => 0) fun _ => le_rfl
      simp only [mul_zero, zero_add] at this
      simp only [Side.sign, neg_one_mul]
      exact tendsto_neg_atTop_atBot.comp (EReal.tendsto_coe_nhds_top_iff.1 this)
    · have := lim_bot hp h.gen h.simple hl h.cW h.zero hsd (f := fun _ => 0) fun _ => le_rfl
      simp only [mul_zero, zero_add] at this
      simp only [Side.sign, one_mul]
      exact EReal.tendsto_coe_nhds_bot_iff.1 this
  · have hsg := h.sgn p.side
    cases hsd : p.side
    · have := N4_5ZK.start_left hp h.gen h.simple hl h.cW h.zero h.tr hsd ⟨0, by simp [Word.adjacent]⟩ fun x hx => by
        have h1 := (base_pt hp hx).2
        have h2 : (Word.adjacent l r).xL ⟨0, by simp [Word.adjacent]⟩ = 0 := rfl
        rw [h2, min_self, mul_zero]; exact h1
      have h3 := (EReal.tendsto_coe.1 (this : Tendsto (fun s => ((_ : ℝ) : EReal)) _ _))
      refine h3.congr fun t => ?_
      rw [hsd] at hsg
      have h4 := hsg t
      simp only [Side.sign, neg_one_mul] at h4
      show lamF a p t * min 0 (a.V .left 0 t - a.W t) + muF a p t = _
      rw [min_eq_right (by linarith)]
      simp only [gap, Side.sign]; ring
    · have := N4_5ZK.start_right hp h.gen h.simple hl h.cW h.zero h.tr hsd ⟨0, by simp [Word.adjacent]⟩ fun x hx => by
        have h1 := (base_pt hp hx).2
        have h2 : (Word.adjacent l r).xR ⟨0, by simp [Word.adjacent]⟩ = 0 := rfl
        rw [h2, max_self, mul_zero]; exact h1
      have h3 := (EReal.tendsto_coe.1 (this : Tendsto (fun s => ((_ : ℝ) : EReal)) _ _))
      refine h3.congr fun t => ?_
      rw [hsd] at hsg
      have h4 := hsg t
      simp only [Side.sign, one_mul] at h4
      show lamF a p t * max 0 (a.V .right 0 t - a.W t) + muF a p t = _
      rw [max_eq_right (by linarith)]
      simp only [gap, Side.sign]; ring
  · obtain ⟨R, hR, hev⟩ := pre hp h.gen h.simple hl h.cW h.zero
    refine ⟨hev.mono fun t ht => ht.1 w hw, ?_⟩
    classical
    have hex : ∀ᶠ t in lc a p, ∃ ψ : ℂ → ℂ, (∀ z ∈ QuantumZipper.H, ψ z = (lamF a p t : ℂ) * fwdMap (drv a) t (localCoord p.chart z) + muF a p t) ∧
        N4_5X.Univ ψ (R t) := by
      filter_upwards [hev, hR.eventually_gt_atTop 1] with t h1 h2
      obtain ⟨ψ, -, h3, h4⟩ := flow_univ a p hp h.cW t h2 h1.1 h1.2
      exact ⟨ψ, h3, h4⟩
    let ψ : ℝ≥0 → ℂ → ℂ := fun t => if H : ∃ ψ : ℂ → ℂ, (∀ z ∈ QuantumZipper.H, ψ z = (lamF a p t : ℂ) * fwdMap (drv a) t (localCoord p.chart z) + muF a p t) ∧
        N4_5X.Univ ψ (R t) then H.choose else id
    have hU : ∀ t, N4_5X.Univ (ψ t) (R t) := fun t => by
      by_cases H : ∃ ψ : ℂ → ℂ, (∀ z ∈ QuantumZipper.H, ψ z = (lamF a p t : ℂ) * fwdMap (drv a) t (localCoord p.chart z) + muF a p t) ∧ N4_5X.Univ ψ (R t)
      · simp only [ψ, H, dite_true]; exact H.choose_spec.2
      · simp only [ψ, H, dite_false]; exact N4_5X.univ_id _
    have hu := (N4_5U.tendsto_id_of_real hR (fun i => (hU i).1) (fun i => (hU i).2.1) (fun i => (hU i).2.2.1) (fun i => (hU i).2.2.2.1)
      (fun i => (hU i).2.2.2.2.1) (fun i => (hU i).2.2.2.2.2.1) (fun i => (hU i).2.2.2.2.2.2) ‖w‖).1
    have hw' : w ∈ QuantumZipper.Hbar ∩ Metric.closedBall 0 ‖w‖ := ⟨le_of_lt (show 0 < w.im from hw), by simp⟩
    refine (hu.tendsto_at hw').congr' ?_
    filter_upwards [hex] with t H
    simp only [ψ, H, dite_true]
    exact H.choose_spec.1 w hw

/-- **Near the closing time**: the gap is positive, a point of the pocket is relatively near to the force point, and the relative positions tend to the
positions in the chart. -/
theorem lim (h : Reg l r a) (hp : p.ofChord a.path) {w : ℂ} (hw : w ∈ QuantumZipper.H) :
    (∀ᶠ t in lc a p, 0 < gap a p.side t) ∧ Tendsto (fun t => ‖pos a p.side t (localCoord p.chart w)‖ / gap a p.side t) (lc a p) (𝓝 0) ∧
    (∀ᶠ t in lc a p, pos a p.side t (localCoord p.chart w) ≠ 0) ∧
    ∀ w' ∈ QuantumZipper.H, Tendsto (fun t => pos a p.side t (localCoord p.chart w') / ‖pos a p.side t (localCoord p.chart w)‖) (lc a p)
      (𝓝 (p.side.sign * w' / ‖w‖)) := by
  obtain ⟨lam, mu, h1, h2, h3, h4⟩ := lim0 h hp
  set σ := p.side.sign with hσ
  have hσσ : σ * σ = 1 := sign_sq _
  have hσc : (σ : ℂ) * σ = 1 := by exact_mod_cast hσσ
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 fun e => by
    have : 0 < w.im := hw
    simp [e] at this
  have k1 : ∀ w' ∈ QuantumZipper.H, Tendsto (fun t => (lam t : ℂ) * pos a p.side t (localCoord p.chart w')) (lc a p) (𝓝 (σ * w')) := fun w' hw' => by
    have h5 := ((h4 w' hw').2.sub ((Complex.continuous_ofReal.tendsto 0).comp h3)).const_mul (σ : ℂ)
    simp only [Complex.ofReal_zero, sub_zero] at h5
    refine h5.congr fun t => ?_
    simp only [Function.comp, pos, ← hσ]
    push_cast
    linear_combination (-(lam t : ℂ) * gap a p.side t) * hσc
  have k2 : Tendsto (fun t => lam t * gap a p.side t) (lc a p) atTop := by
    have h5 : Tendsto (fun t => σ * (lam t * (σ * gap a p.side t) + mu t) + -(σ * mu t)) (lc a p) atTop :=
      (h3.const_mul σ).add_atTop (tendsto_neg_atBot_atTop.comp h2)
    refine h5.congr fun t => ?_
    linear_combination (lam t * gap a p.side t) * hσσ
  have k3 : Tendsto (fun t => lam t * ‖pos a p.side t (localCoord p.chart w)‖) (lc a p) (𝓝 ‖w‖) := by
    have h5 := (k1 w hw).norm
    have e : ‖(σ : ℂ) * w‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_real]
      have : ‖σ‖ = 1 := by rw [hσ]; cases p.side <;> simp [Side.sign]
      rw [this, one_mul]
    rw [e] at h5
    refine h5.congr' ?_
    filter_upwards [h1] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  refine ⟨?_, ?_, ?_, fun w' hw' => ?_⟩
  · filter_upwards [h1, k2.eventually_gt_atTop 0] with t ht ht'
    exact pos_of_mul_pos_right ht' ht.le
  · refine (k3.div_atTop k2).congr' ?_
    filter_upwards [h1] with t ht
    rw [mul_div_mul_left _ _ ht.ne']
  · filter_upwards [k3.eventually (lt_mem_nhds hw0)] with t ht e
    rw [e, norm_zero, mul_zero] at ht
    exact lt_irrefl _ ht
  · have h5 := (k1 w' hw').div ((Complex.continuous_ofReal.tendsto _).comp k3) (Complex.ofReal_ne_zero.2 hw0.ne')
    refine h5.congr' ?_
    filter_upwards [h1] with t ht
    simp only [Function.comp, Pi.div_apply]
    push_cast
    rw [mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 ht.ne')]

end CriticalFK.P288.Geo
