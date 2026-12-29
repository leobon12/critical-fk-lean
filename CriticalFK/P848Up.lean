import CriticalFK.P848Mass
import MoT.S03A5B

/-! P848, the upper tail of the area of `below`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604

variable {γ : ℝ}

/-- The majorant of the power of the integral. -/
def HH (q γ M : ℝ) (x : Two × PField) : ℝ≥0∞ :=
  ∑' k : ℕ, nu γ x.2 (band k) ^ q * (Y q (dr γ) x.1 (⌊endT (dr γ) x.1 M⌋ - k - 1) + Y q (dr γ) x.1 (⌊endT (dr γ) x.1 M⌋ - k))

theorem measurable_Y (q a : ℝ) (j : ℤ) : Measurable fun w => Y q a w j := by
  cases j with
  | ofNat n => exact (P44.measurable_radialEnvelope q a n).comp measurable_fst
  | negSucc n => exact (P44.measurable_radialEnvelope q a n).comp measurable_snd

theorem measurable_Yat (q a : ℝ) {f : Two → ℤ} (hf : Measurable f) : Measurable fun w => Y q a w (f w) :=
  meas_index (F := fun w j => Y q a w j) (measurable_Y q a) hf

theorem measurable_HH (q γ M : ℝ) : Measurable (HH q γ M) := by
  have hT : Measurable fun w : Two => ⌊endT (dr γ) w M⌋ := Int.measurable_floor.comp (measurable_endT _ _)
  refine Measurable.tsum fun k => ?_
  refine (((measurable_nu γ (measurableSet_band k)).pow_const q).comp measurable_snd).mul ?_
  exact ((measurable_Yat q _ ((hT.sub_const _).sub_const _)).add (measurable_Yat q _ (hT.sub_const _))).comp measurable_fst

theorem II_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (h1 : 1 ≤ γ) (w : Two) (G : PField) (M : ℝ) : II γ w G M ^ q ≤ HH q γ M (w, G) := by
  set F : ℂ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.exp (-(γ * dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M)))) with hF
  set c : ℕ → ℝ≥0∞ := fun k => Y q (dr γ) w (⌊endT (dr γ) w M⌋ - k - 1) + Y q (dr γ) w (⌊endT (dr γ) w M⌋ - k) with hc
  have hq' : 0 ≤ q⁻¹ := (inv_pos.2 hq).le
  have cov : points pWin ⊆ ⋃ k : ℕ, band k := fun u hu => by
    have h2 := P603.mem_p.1 hu
    have h3 : 0 ≤ -Real.log ‖u‖ := by linarith [Real.log_neg h2.1 h2.2]
    exact mem_iUnion.2 ⟨⌊-Real.log ‖u‖⌋₊, norm_pos_iff.1 h2.1, h2.2, Nat.floor_le h3, (Nat.lt_floor_add_one _).le⟩
  have s1 : II γ w G M ≤ ∑' k : ℕ, ∫⁻ u in band k, F u ∂nu γ G := by
    calc II γ w G M = ∫⁻ u in points pWin, F u ∂nu γ G := by
          have : (nu γ G).restrict (points pWin) = nu γ G := Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (nu_off γ G))
          rw [this]; rfl
      _ ≤ ∫⁻ u in ⋃ k : ℕ, band k, F u ∂nu γ G := lintegral_mono_set cov
      _ ≤ _ := lintegral_iUnion_le _ _
  have s2 : ∀ k : ℕ, ∫⁻ u in band k, F u ∂nu γ G ≤ nu γ G (band k) * c k ^ q⁻¹ := fun k => by
    rw [mul_comm, ← setLIntegral_const]
    refine setLIntegral_mono' (measurableSet_band k) fun u hu => ?_
    have h3 := band_le (q := q) (b := q * γ) (by nlinarith) (dr γ) w (endT (dr γ) w M) k hu.2.2.1 hu.2.2.2
    rw [ENNReal.le_rpow_inv_iff hq, hF]
    refine le_trans (le_of_eq ?_) h3
    simp only
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, sub_neg_eq_add, add_comm (endT _ _ _)]
    congr 2; ring
  calc II γ w G M ^ q ≤ (∑' k : ℕ, nu γ G (band k) * c k ^ q⁻¹) ^ q :=
        ENNReal.rpow_le_rpow (s1.trans (ENNReal.tsum_le_tsum s2)) hq.le
    _ ≤ ∑' k : ℕ, (nu γ G (band k) * c k ^ q⁻¹) ^ q := S03A5.tsum_rpow_le hq hq1 _
    _ = _ := by
        refine tsum_congr fun k => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]

theorem HH_mean {q : ℝ} {C : ℝ≥0∞} (hC : ∀ k : ℕ, ∫⁻ G, nu γ G (band k) ^ q ∂halfLat ≤ C) (M : ℝ) :
    ∫⁻ x, HH q γ M x ∂base ≤ C * (2 * ∫⁻ w, Ser q (dr γ) w ∂twoLaw) := by
  unfold base
  rw [lintegral_prod _ (measurable_HH q γ M).aemeasurable, ← lintegral_const_mul _ (measurable_Ser q _),
    ← lintegral_const_mul _ ((measurable_Ser q _).const_mul _)]
  refine lintegral_mono fun w => ?_
  unfold HH
  simp only
  have m : ∀ k : ℕ, Measurable fun G => nu γ G (band k) ^ q := fun k => (measurable_nu γ (measurableSet_band k)).pow_const q
  rw [lintegral_tsum fun k => ((m k).mul_const _).aemeasurable]
  calc _ ≤ ∑' k : ℕ, C * (Y q (dr γ) w (⌊endT (dr γ) w M⌋ - k - 1) + Y q (dr γ) w (⌊endT (dr γ) w M⌋ - k)) :=
        ENNReal.tsum_le_tsum fun k => by
          rw [lintegral_mul_const _ (m k)]
          exact mul_le_mul_left (hC k) _
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (sum_shift q _ w _) _

/-- **The area is at most `A e^{γM}`** outside a small set, uniformly in the height. -/
theorem upper (hP : Perimeter) (hA : AreaUp) {l : ℝ} (hl : 0 < l) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ),
    ∀ M : ℝ, 0 < M → sect γ {x | ENNReal.ofReal (A * Real.exp (γ * M)) < S49.mass γ (below γ l (x.1, x.2, M))} ≤ ε := by
  obtain ⟨q, hq, hq1, C, hC, hA⟩ := hA
  obtain ⟨D, hD, hS⟩ := Ser_mean hq
  have h4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨δ, hδ, hlow⟩ := perim_low hP h4
  set K : ℝ≥0∞ := C * (2 * D) with hK
  have hKt : K < ⊤ := ENNReal.mul_lt_top hC (ENNReal.mul_lt_top (by norm_num) hD)
  have hKf : K / (ε / 4) ≠ ⊤ := (ENNReal.div_lt_top hKt.ne h4.ne').ne
  set R : ℝ := ((K / (ε / 4)).toReal + 1) ^ q⁻¹ with hR
  have hb0 : 0 < (K / (ε / 4)).toReal + 1 := by positivity
  have hR0 : 0 < R := Real.rpow_pos_of_pos hb0 _
  have hRq : K / (ε / 4) ≤ ENNReal.ofReal R ^ q := by
    rw [ENNReal.ofReal_rpow_of_pos hR0, hR, ← Real.rpow_mul hb0.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    refine (ENNReal.ofReal_toReal hKf).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have hR1 : ENNReal.ofReal R ^ q ≠ 0 := (ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hR0) ENNReal.ofReal_ne_top).ne'
  have hR2 : ENNReal.ofReal R ^ q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top
  refine ⟨(l / δ) ^ 2 * R, by positivity, ?_⟩
  filter_upwards [ev_sub, ev_dr, hA, hlow, (weight_tendsto hP).eventually_lt_const h4] with γ hγ hd hC' hlow' hw M _
  have hW := (hP.1 γ (Or.inl hγ)).1
  have sub : base {x | ENNReal.ofReal ((l / δ) ^ 2 * R * Real.exp (γ * M)) < S49.mass γ (below γ l (x.1, x.2, M))} ≤
      base ((Prod.snd ⁻¹' {G | pr γ G ≤ δ}) ∪ {x | ENNReal.ofReal R ^ q ≤ HH q γ M x}) := by
    refine measure_mono_ae ?_
    filter_upwards [ae_base hP hγ] with x hx hxS
    obtain ⟨x1, x2, x3, -⟩ := hx
    by_cases hp : pr γ x.2 ≤ δ
    · exact Or.inl hp
    refine Or.inr ?_
    rw [not_le] at hp
    have h5 : ENNReal.ofReal ((l / δ) ^ 2 * R * Real.exp (γ * M)) < S49.mass γ (below γ l (x.1, x.2, M)) := hxS
    rw [mass_eq hγ hl M x1 x2 x3] at h5
    have h6 : ENNReal.ofReal ((l / pr γ x.2) ^ 2 * Real.exp (γ * M)) ≤ ENNReal.ofReal ((l / δ) ^ 2 * Real.exp (γ * M)) := by
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      exact pow_le_pow_left₀ (div_pos hl x3).le (div_le_div_of_nonneg_left hl.le hδ hp.le) 2
    have h7 := h5.trans_le (mul_le_mul_left h6 _)
    rw [show (l / δ) ^ 2 * R * Real.exp (γ * M) = (l / δ) ^ 2 * Real.exp (γ * M) * R by ring,
      ENNReal.ofReal_mul (by positivity)] at h7
    have h8 : ENNReal.ofReal R < II γ x.1 x.2 M := lt_of_mul_lt_mul_left' h7
    exact (ENNReal.rpow_le_rpow h8.le hq.le).trans (II_le hq hq1 (sub_one_le hγ) x.1 x.2 M)
  have p1 : base (Prod.snd ⁻¹' {G | pr γ G ≤ δ}) ≤ ε / 4 := by
    refine ((measurePreserving_snd (μ := twoLaw) (ν := halfLat)).measure_preimage ?_).le.trans hlow'
    exact nullMeasurableSet_le hW.ennreal_toReal aemeasurable_const
  have p2 : base {x | ENNReal.ofReal R ^ q ≤ HH q γ M x} ≤ ε / 4 := by
    refine (meas_ge_le_lintegral_div (measurable_HH q γ M).aemeasurable hR1 hR2).trans ?_
    have h9 : ∫⁻ x, HH q γ M x ∂base ≤ K :=
      (HH_mean hC' M).trans (mul_le_mul_right (mul_le_mul_right (hS _ hd) _) _)
    refine ENNReal.div_le_of_le_mul ?_
    have h10 := (ENNReal.div_le_iff_le_mul (Or.inl h4.ne') (Or.inr hR1)).1 hRq
    rw [mul_comm]
    exact h9.trans h10
  calc _ ≤ _ := sect_le hW _
    _ ≤ (ε / 4 + ε / 4) + ε / 4 := add_le_add (sub.trans ((measure_union_le _ _).trans (add_le_add p1 p2))) hw.le
    _ ≤ ε / 4 + ε / 4 + ε / 4 + ε / 4 := le_self_add
    _ = ε := by
        rw [show ε / 4 + ε / 4 + ε / 4 + ε / 4 = 4 * (ε / 4) by ring]
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)

end CriticalFK.P848
