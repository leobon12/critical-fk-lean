import CriticalFK.P456SysB

/-! # P456. The point measures of the beads of the bridge form a system -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (IsCauchySide IsBridge Masses bridgeLaw)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {μ : Measure SP} {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {M : ℝ × ℝ → Measure SP} {φ : X3 → ℝ≥0∞}

lemma vol_quad : (volume.restrict S41.quadrant : Measure (ℝ × ℝ)) = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by
  rw [Measure.prod_restrict]; rfl

/-- The density of the outer length of a bead. -/
def jc (c l m : ℝ) : ℝ≥0∞ := ENNReal.ofReal (c * (l + m) ^ (-2 : ℝ))
lemma meas_jc (c : ℝ) : Measurable fun p : ℝ × ℝ => jc c p.1 p.2 := by unfold jc; fun_prop

/-- The law of one bead with its inside. -/
lemma lint_rh (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * g (l, y.1.2)) ∂bridgeLaw n1 M = ∫⁻ x, g x ∂rh n3 := by
  have m0 := meas_jc c
  have m1 : Measurable fun q : ((ℝ × ℝ) × SP) × ℝ => jc c q.2 q.1.1.1 * g (q.2, q.1.1.2) :=
    (m0.comp (by fun_prop : Measurable fun q : ((ℝ × ℝ) × SP) × ℝ => (q.2, q.1.1.1))).mul (hg.comp (by fun_prop))
  have m2 : Measurable fun q : (ℝ × ℝ) × ℝ => jc c q.2 q.1.1 * g (q.2, q.1.2) :=
    (m0.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.1))).mul (hg.comp (by fun_prop))
  have hn := hm.meas1
  have m3 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2 * ∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * g (l, p.2) := hn.mul m2.lintegral_prod_right'
  rw [lint_bridge hn hb.meas hb.prob (H := fun y => ∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * g (l, y.1.2)) m1.lintegral_prod_right']
  have e1 : ∀ p : ℝ × ℝ, ∫⁻ _ : SP, (∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * g (l, p.2)) ∂M p = ∫⁻ l in Ioi (0 : ℝ), jc c l p.1 * g (l, p.2) := fun p => by
    have := hb.prob p
    rw [lintegral_const, measure_univ, mul_one]
  simp only [e1]
  rw [vol_quad, lintegral_prod_symm' _ m3, rh, lintegral_withDensity_eq_lintegral_mul _ hm.meas3 hg]
  have e2 : ∫⁻ p in S41.quadrant, ((fun p : ℝ × ℝ => n3 p.1 p.2) * g) p =
      ∫⁻ p in S41.quadrant, (∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * n1 m p.2) * g p := by
    refine lintegral_congr_ae (hm.second.mono fun p hp => ?_)
    dsimp only [Pi.mul_apply]
    rw [hp, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    refine lintegral_congr fun m => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hm.pos.le]; rfl
  have m4 : Measurable fun q : (ℝ × ℝ) × ℝ => jc c q.1.1 q.2 * n1 q.2 q.1.2 :=
    (m0.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2))).mul
      (hn.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.2, q.1.2)))
  have m5 : Measurable fun p : ℝ × ℝ => (∫⁻ m in Ioi (0 : ℝ), jc c p.1 m * n1 m p.2) * g p := m4.lintegral_prod_right'.mul hg
  rw [e2, vol_quad, lintegral_prod_symm' _ m5]
  refine lintegral_congr fun t => ?_
  have m6 : Measurable fun q : ℝ × ℝ => n1 q.1 t * (jc c q.2 q.1 * g (q.2, t)) :=
    (hn.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.1, t))).mul
      ((m0.comp (by fun_prop : Measurable fun q : ℝ × ℝ => (q.2, q.1))).mul (hg.comp (by fun_prop)))
  have m7 : ∀ m, Measurable fun l : ℝ => jc c l m * g (l, t) := fun m =>
    (m0.comp (by fun_prop : Measurable fun l : ℝ => (l, m))).mul (hg.comp (by fun_prop))
  have m8 : ∀ l, Measurable fun m : ℝ => jc c l m * n1 m t := fun l =>
    (m0.comp (by fun_prop : Measurable fun m : ℝ => (l, m))).mul (hn.comp (by fun_prop : Measurable fun m : ℝ => (m, t)))
  calc _ = ∫⁻ m in Ioi (0 : ℝ), ∫⁻ l in Ioi (0 : ℝ), n1 m t * (jc c l m * g (l, t)) :=
        lintegral_congr fun m => (lintegral_const_mul _ (m7 m)).symm
    _ = ∫⁻ l in Ioi (0 : ℝ), ∫⁻ m in Ioi (0 : ℝ), n1 m t * (jc c l m * g (l, t)) := lintegral_lintegral_swap m6.aemeasurable
    _ = _ := lintegral_congr fun l => by
        rw [← lintegral_mul_const _ (m8 l)]
        exact lintegral_congr fun m => by ring

/-- Exchange of three integrals. -/
lemma swap3 {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (α : Measure A) (β : Measure B) (γ : Measure C)
    [SFinite α] [SFinite β] [SFinite γ] {f : A → B → C → ℝ≥0∞} (hf : Measurable fun p : A × B × C => f p.1 p.2.1 p.2.2) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f a b c ∂γ ∂β ∂α = ∫⁻ c, ∫⁻ b, ∫⁻ a, f a b c ∂α ∂β ∂γ := by
  have m1 : ∀ a, Measurable fun p : B × C => f a p.1 p.2 := fun a => hf.comp (by fun_prop : Measurable fun p : B × C => (a, p.1, p.2))
  have m2 : ∀ c, Measurable fun p : A × B => f p.1 p.2 c := fun c => hf.comp (by fun_prop : Measurable fun p : A × B => (p.1, p.2, c))
  have m3 : Measurable fun p : (A × C) × B => f p.1.1 p.2 p.1.2 := hf.comp (by fun_prop : Measurable fun p : (A × C) × B => (p.1.1, p.2, p.1.2))
  calc _ = ∫⁻ a, ∫⁻ c, ∫⁻ b, f a b c ∂β ∂γ ∂α := lintegral_congr fun a => lintegral_lintegral_swap (m1 a).aemeasurable
    _ = ∫⁻ c, ∫⁻ a, ∫⁻ b, f a b c ∂β ∂α ∂γ := lintegral_lintegral_swap (f := fun a c => ∫⁻ b, f a b c ∂β) m3.lintegral_prod_right'.aemeasurable
    _ = _ := lintegral_congr fun c => lintegral_lintegral_swap (m2 c).aemeasurable

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

lemma bridge_eq_BB : bridgeLaw n1 M = (ENNReal.ofReal (kc c))⁻¹ • BB μ := by
  rw [BB_eq h1 h2 hμ hm hb, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (kc_pos hm.pos)).ne' ENNReal.ofReal_ne_top, one_smul]

lemma sf_bridge : SFinite (bridgeLaw n1 M) := by
  have := sf_BB hμ
  rw [bridge_eq_BB h1 h2 hμ hm hb]; infer_instance

lemma ae_br {p : E → Prop} (h : ∀ᵐ e ∂BB μ, p e) : ∀ᵐ e ∂bridgeLaw n1 M, p e := by
  rw [bridge_eq_BB h1 h2 hμ hm hb]; exact Measure.ae_smul_measure h _

end

/-- Exchange of the two pieces around a bead. -/
lemma swap_pieces {β : Measure E} [SFinite β] {G : E → ℝ × E → E → ℝ≥0∞} (mG : Measurable fun p : E × (ℝ × E) × E => G p.1 p.2.1 p.2.2) :
    ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * ∫⁻ e2, G e2 (l, y) e1 ∂β) ∂β ∂β =
      ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * ∫⁻ e2, G e1 (l, y) e2 ∂β) ∂β ∂β := by
  have mj : Measurable fun q : E × ℝ => jc c q.2 q.1.1.1 := (meas_jc c).comp (by fun_prop : Measurable fun q : E × ℝ => (q.2, q.1.1.1))
  have m1 : Measurable fun p : E × (E × ℝ) × E => jc c p.2.1.2 p.2.1.1.1.1 * G p.2.2 (p.2.1.2, p.2.1.1) p.1 :=
    (mj.comp (by fun_prop : Measurable fun p : E × (E × ℝ) × E => p.2.1)).mul
      (mG.comp (by fun_prop : Measurable fun p : E × (E × ℝ) × E => (p.2.2, (p.2.1.2, p.2.1.1), p.1)))
  have hprod : ∀ (F : E × ℝ → ℝ≥0∞), Measurable F → ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), F (y, l)) ∂β =
      ∫⁻ q, F q ∂β.prod (volume.restrict (Ioi (0 : ℝ))) := fun F hF => (lintegral_prod _ hF.aemeasurable).symm
  have f1 : ∀ e1, Measurable fun q : E × ℝ => ∫⁻ e2, jc c q.2 q.1.1.1 * G e2 (q.2, q.1) e1 ∂β := fun e1 =>
    (m1.comp (by fun_prop : Measurable fun p : (E × ℝ) × E => (e1, p.1, p.2))).lintegral_prod_right'
  have f2 : ∀ e2, Measurable fun q : E × ℝ => ∫⁻ e1, jc c q.2 q.1.1.1 * G e2 (q.2, q.1) e1 ∂β := fun e2 =>
    (m1.comp (by fun_prop : Measurable fun p : (E × ℝ) × E => (p.2, p.1, e2))).lintegral_prod_right'
  calc _ = ∫⁻ e1, ∫⁻ q, ∫⁻ e2, jc c q.2 q.1.1.1 * G e2 (q.2, q.1) e1 ∂β ∂β.prod (volume.restrict (Ioi (0 : ℝ))) ∂β := by
        refine lintegral_congr fun e1 => ?_
        rw [← hprod _ (f1 e1)]
        exact lintegral_congr fun y => lintegral_congr fun l => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ e2, ∫⁻ q, ∫⁻ e1, jc c q.2 q.1.1.1 * G e2 (q.2, q.1) e1 ∂β ∂β.prod (volume.restrict (Ioi (0 : ℝ))) ∂β :=
        swap3 _ _ _ m1
    _ = _ := by
        refine lintegral_congr fun e2 => ?_
        rw [← hprod _ (f2 e2)]
        exact lintegral_congr fun y => lintegral_congr fun l => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

section
variable (h1 : S42.Q10_exponent) (h2 : S42.Q10_unique) (hμ : IsCauchySide μ) (hm : Masses n1 n3 c) (hb : IsBridge n1 μ M)
include h1 h2 hμ hm hb

/-- The formula for one bead, in both orders of reading. -/
lemma palm_b (hφ : Measurable φ) (b : Bool) : ∫⁻ e, sD (Gb φ b) e ∂bridgeLaw n1 M =
    ∫⁻ e1, ∫⁻ y, (∫⁻ l in Ioi (0 : ℝ), jc c l y.1.1 * ∫⁻ e2, Gs φ b e1 (l, y) e2 ∂bridgeLaw n1 M) ∂bridgeLaw n1 M ∂bridgeLaw n1 M := by
  have := sf_bridge h1 h2 hμ hm hb
  have mG := meas_Gs hφ b
  cases b
  · exact palmB h1 h2 hμ hm hb (F := Gb φ false) mG
  · have hG : Gb φ true = fun e1 y e2 => Gs φ true e2 y e1 := rfl
    rw [hG]
    have mp : Measurable fun p : E × (ℝ × E) × E => (p.2.2, p.2.1, p.1) := by fun_prop
    generalize Gs φ true = G at mG ⊢
    exact (palmB h1 h2 hμ hm hb (F := fun e1 y e2 => G e2 y e1) (mG.comp mp)).trans (swap_pieces (G := G) mG)

end

end CriticalFK.P456
