import CriticalFK.P285Main

/-! P290, 8: integrals of continuous functions of the state over the intensity of the beads, `γ → 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41 CriticalFK.P285

/-- What holds for almost all beads of prescribed length. -/
theorem ae_by_len (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (s : Side) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂beadBy γ (beadWeight γ) s l, Good γ h ∧ (len γ s h).toReal = l := by
  filter_upwards [((hL _ beadW γ hγ s).2.2.2.2.1 l hl).2.2.2] with h hh
  refine ⟨fun e => ?_, by rw [hh.1, ENNReal.toReal_ofReal hl.le]⟩
  rcases two_sides s e with rfl | rfl
  · rw [hh.1]; exact ⟨ENNReal.ofReal_pos.2 hl, ENNReal.ofReal_lt_top⟩
  · exact hh.2

theorem by_mass (hL : Q3_lengths) {γ : ℝ} (hγ : Near γ) (s : Side) {l : ℝ} (hl : 0 < l) :
    beadBy γ (beadWeight γ) s l univ = ENNReal.ofReal (l ^ (-1 - ix γ)) * mass γ s := by
  have := beadBy_scale hL hγ s hl (F := fun _ => 1) measurable_const
  simpa [P285.mass] using this

theorem ix_ge {γ : ℝ} (hγ : Near γ) : 1 / 2 ≤ ix γ := by
  have := near_pos hγ
  unfold ix
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [hγ.2]

/-- Functions which need one bank of length at least `a`. -/
theorem lint_limit_side (hL : Q3_lengths) (hQ : Q3_limit) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2)) (s : Side)
    {f : S04.DiskState × (ℝ × ℝ) → ℝ} (hf : Continuous f) (mf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) {a : ℝ} (ha : 0 < a)
    (hz : ∀ d p, pr s p ≤ a → f (d, p) = 0) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (f (st (γ n) x, sideLens (γ n) x)) ∂beadLaw (γ n) (beadWeight (γ n))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (f (st 2 x, sideLens 2 x)) ∂beadLaw 2 (beadWeight 2))) := by
  have mF : ∀ γ, Measurable fun x : HField => ENNReal.ofReal (f (st γ x, sideLens γ x)) := fun γ => by
    exact (mf.comp ((measurable_st γ).prodMk ((measurable_len γ _).ennreal_toReal.prodMk (measurable_len γ _).ennreal_toReal))).ennreal_ofReal
  have e : ∀ {γ : ℝ}, Near γ → ∀ {l : ℝ}, 0 < l → ENNReal.ofReal (l ^ (-1 - ix γ)) *
      ∫⁻ x, ENNReal.ofReal (f (st γ (shift x (2 / γ * Real.log l)), sideLens γ (shift x (2 / γ * Real.log l)))) ∂beadBy γ (beadWeight γ) s 1 =
      ENNReal.ofReal (∫ x, f (state γ x, sideLens γ x) ∂beadBy γ (beadWeight γ) s l) := fun {γ} hγ {l} hl => by
    rw [← beadBy_scale hL hγ s hl (mF γ)]
    have : IsFiniteMeasure (beadBy γ (beadWeight γ) s l) := ((hL _ beadW γ hγ s).2.2.2.2.1 l hl).2.1
    have e1 : ∫ x, f (state γ x, sideLens γ x) ∂beadBy γ (beadWeight γ) s l = ∫ x, f (st γ x, sideLens γ x) ∂beadBy γ (beadWeight γ) s l :=
      integral_congr_ae ((ae_by_len hL hγ s hl).mono fun x hx => by simp only [state_eq_st hx.1])
    rw [e1, ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun x => h0 _)]
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)
    have := (mF γ).ennreal_toReal
    simp only [ENNReal.toReal_ofReal (h0 _)] at this
    exact this.aestronglyMeasurable
  have b : ∀ {γ : ℝ}, Near γ → ∀ {l : ℝ}, 0 < l → ENNReal.ofReal (∫ x, f (state γ x, sideLens γ x) ∂beadBy γ (beadWeight γ) s l) ≤
      if l ≤ a then 0 else ENNReal.ofReal (l ^ (-2 : ℝ) + l ^ (-(3 / 2) : ℝ)) * mass γ s := fun {γ} hγ {l} hl => by
    rw [← e hγ hl, ← beadBy_scale hL hγ s hl (mF γ)]
    split_ifs with hla
    · refine le_of_eq ?_
      rw [lintegral_eq_zero_iff (mF γ)]
      filter_upwards [ae_by_len hL hγ s hl] with x hx
      rw [hz _ _ (by rw [pr_sideLens, hx.2]; exact hla)]; simp
    · calc _ ≤ ∫⁻ _, 1 ∂beadBy γ (beadWeight γ) s l := lintegral_mono fun x => ENNReal.ofReal_le_one.2 (h1 _)
        _ = ENNReal.ofReal (l ^ (-1 - ix γ)) * mass γ s := by rw [lintegral_one, by_mass hL hγ s hl]
        _ ≤ _ := by
          gcongr
          have i1 := ix_ge hγ
          have i2 := (ix_mem hγ).2
          have p1 := Real.rpow_pos_of_pos hl (-2)
          have p2 := Real.rpow_pos_of_pos hl (-(3 / 2))
          rcases le_total l 1 with k | k
          · linarith [Real.rpow_le_rpow_of_exponent_ge hl k (show (-2 : ℝ) ≤ -1 - ix γ by linarith)]
          · linarith [Real.rpow_le_rpow_of_exponent_le k (show -1 - ix γ ≤ (-(3 / 2) : ℝ) by linarith)]
  simp only [fun n => lintegral_beadLaw hL (hγ n) s (mF (γ n)), lintegral_beadLaw hL near_two s (mF 2)]
  have hm := mass_tendsto hQ hγ h s
  set M := (mass 2 s).toReal + 1
  have hM : ∀ᶠ n in atTop, mass (γ n) s ≤ ENNReal.ofReal M := by
    filter_upwards [hm (Iio_mem_nhds (lt_add_one _))] with n hn
    rw [← mass_coe hL (hγ n) s]; exact ENNReal.ofReal_le_ofReal (le_of_lt hn)
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun l => if l ≤ a then 0 else ENNReal.ofReal (l ^ (-2 : ℝ) + l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal M) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have hs : Measurable fun q : ℝ × HField => shift q.2 (2 / γ n * Real.log q.1) :=
      P02.measurable_shift.comp (measurable_snd.prodMk (measurable_const.mul (Real.measurable_log.comp measurable_fst)))
    have : IsFiniteMeasure (beadBy (γ n) (beadWeight (γ n)) s 1) := ((hL _ beadW _ (hγ n) s).2.2.2.2.1 1 one_pos).2.1
    exact Measurable.mul (f := fun l : ℝ => ENNReal.ofReal (l ^ (-1 - ix (γ n)))) (by fun_prop) (Measurable.lintegral_prod_right' (ν := beadBy (γ n) (beadWeight (γ n)) s 1) ((mF (γ n)).comp hs))
  · filter_upwards [hM] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    rw [e (hγ n) hl]
    refine (b (hγ n) hl).trans ?_
    split_ifs
    · exact le_rfl
    · gcongr
  · have e2 : ∫⁻ l in Ioi (0 : ℝ), (if l ≤ a then 0 else ENNReal.ofReal (l ^ (-2 : ℝ) + l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal M) =
        ∫⁻ l in Ioi a, ENNReal.ofReal (l ^ (-2 : ℝ) + l ^ (-(3 / 2) : ℝ)) * ENNReal.ofReal M := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun l => ?_
      by_cases k : l ≤ a
      · rw [indicator_of_notMem (s := Ioi a) (fun k' => not_lt.2 k k')]
        by_cases k2 : l ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem k2, ite_eq_left k]
        · rw [indicator_of_notMem k2]
      · have k2 : l ∈ Ioi a := not_le.1 k
        rw [indicator_of_mem k2, indicator_of_mem (show l ∈ Ioi (0 : ℝ) from ha.trans k2), ite_eq_right k]
    rw [e2, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ?_ ENNReal.ofReal_ne_top
    have i := (integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) ha).add
      (integrableOn_Ioi_rpow_of_lt (show (-(3 / 2) : ℝ) < -1 by norm_num) ha)
    have := i.lintegral_lt_top
    exact this.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
    have hl : (0 : ℝ) < l := hl
    simp only [fun n => e (hγ n) hl, e near_two hl]
    refine ENNReal.tendsto_ofReal ?_
    exact (hQ _ beadW).2 γ hγ h s (fun _ => l) l hl tendsto_const_nhds f hf ⟨1, fun x => by rw [abs_of_nonneg (h0 x)]; exact h1 x⟩

/-- A cut off. -/
def ramp (c x : ℝ) : ℝ := max 0 (min 1 (4 * x / c - 1))
theorem ramp_cont (c : ℝ) : Continuous (ramp c) := by unfold ramp; fun_prop
theorem ramp_mem (c x : ℝ) : 0 ≤ ramp c x ∧ ramp c x ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem ramp_zero {c x : ℝ} (hc : 0 < c) (h : x ≤ c / 4) : ramp c x = 0 := by
  have : 4 * x / c - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hc]; linarith
  exact max_eq_left ((min_le_right _ _).trans this)
theorem ramp_one {c x : ℝ} (hc : 0 < c) (h : c / 2 ≤ x) : ramp c x = 1 := by
  have : 1 ≤ 4 * x / c - 1 := by rw [le_sub_iff_add_le, le_div_iff₀ hc]; linarith
  unfold ramp; rw [min_eq_left this]; exact max_eq_right zero_le_one

/-- **Continuous functions of the state** which vanish for small perimeters. -/
theorem lint_limit (hL : Q3_lengths) (hQ : Q3_limit) (hC : Q3_chain) {γ : ℕ → ℝ} (hγ : ∀ n, Near (γ n)) (h : Tendsto γ atTop (𝓝 2))
    {G : S04.DiskState → ℝ} (hG : Continuous G) (h0 : ∀ x, 0 ≤ G x) (h1 : ∀ x, G x ≤ 1) {c : ℝ} (hc : 0 < c)
    (hz : ∀ d, (d.2.2 : Measure ℂ).real univ ≤ c → G d = 0) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (G (st (γ n) x)) ∂beadLaw (γ n) (beadWeight (γ n))) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (G (st 2 x)) ∂beadLaw 2 (beadWeight 2))) := by
  let f₁ : S04.DiskState × (ℝ × ℝ) → ℝ := fun q => G q.1 * ramp c (pr .left q.2)
  let f₂ : S04.DiskState × (ℝ × ℝ) → ℝ := fun q => G q.1 * (1 - ramp c (pr .left q.2)) * ramp c (pr .right q.2)
  have c1 : ∀ s, Continuous fun q : S04.DiskState × (ℝ × ℝ) => ramp c (pr s q.2) := fun s =>
    (ramp_cont c).comp ((continuous_pr s).comp continuous_snd)
  have hf₁ : Continuous f₁ := (hG.comp continuous_fst).mul (c1 _)
  have hf₂ : Continuous f₂ := ((hG.comp continuous_fst).mul (continuous_const.sub (c1 _))).mul (c1 _)
  have mG : Measurable G := P98.measurable_weak_state _ hG
  have m1 : ∀ s, Measurable fun q : S04.DiskState × (ℝ × ℝ) => ramp c (pr s q.2) := fun s =>
    ((ramp_cont c).comp (continuous_pr s)).measurable.comp measurable_snd
  have mf₁ : Measurable f₁ := (mG.comp measurable_fst).mul (m1 _)
  have mf₂ : Measurable f₂ := ((mG.comp measurable_fst).mul (measurable_const.sub (m1 _))).mul (m1 _)
  have r := ramp_mem c
  have p₁ : ∀ x, 0 ≤ f₁ x := fun x => mul_nonneg (h0 _) (r _).1
  have p₂ : ∀ x, 0 ≤ f₂ x := fun x => mul_nonneg (mul_nonneg (h0 _) (by linarith [(r (pr .left x.2)).2])) (r _).1
  have key : ∀ {γ : ℝ}, Near γ → ∫⁻ x, ENNReal.ofReal (G (st γ x)) ∂beadLaw γ (beadWeight γ) =
      ∫⁻ x, ENNReal.ofReal (f₁ (st γ x, sideLens γ x)) ∂beadLaw γ (beadWeight γ) + ∫⁻ x, ENNReal.ofReal (f₂ (st γ x, sideLens γ x)) ∂beadLaw γ (beadWeight γ) := by
    intro γ hγ
    have mF : Measurable fun x : HField => ENNReal.ofReal (f₁ (st γ x, sideLens γ x)) := by
      exact (mf₁.comp ((measurable_st γ).prodMk ((measurable_len γ _).ennreal_toReal.prodMk (measurable_len γ _).ennreal_toReal))).ennreal_ofReal
    rw [← lintegral_add_left mF]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_per hL hC hγ, ae_good hL hγ] with x a b
    rw [← ENNReal.ofReal_add (p₁ _) (p₂ _)]
    congr 1
    show G _ = G _ * ramp c (pr .left (sideLens γ x)) + G _ * (1 - ramp c (pr .left (sideLens γ x))) * ramp c (pr .right (sideLens γ x))
    simp only [pr_sideLens]
    rcases le_or_gt (c / 2) (len γ .left x).toReal with k | k
    · rw [ramp_one hc k]; ring
    · by_cases k2 : G (st γ x) = 0
      · rw [k2]; ring
      · have k3 : c < (len γ .left x).toReal + (len γ .right x).toReal := by
          rw [← ENNReal.toReal_add (b _).2.ne (b _).2.ne, ← show ((st γ x).2.2 : Measure ℂ) univ = _ from a]
          exact not_le.1 fun k4 => k2 (hz _ k4)
        rw [ramp_one hc (x := (len γ .right x).toReal) (by linarith)]; ring
  rw [key near_two]
  simp only [fun n => key (hγ n)]
  have le1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun a b c d => (mul_le_mul b d c zero_le_one).trans (one_mul 1).le
  have r' : ∀ x, 0 ≤ 1 - ramp c x ∧ 1 - ramp c x ≤ 1 := fun x => ⟨by linarith [(r x).2], by linarith [(r x).1]⟩
  refine (lint_limit_side hL hQ hγ h .left hf₁ mf₁ p₁ (fun x => le1 (h0 _) (h1 _) (r _).1 (r _).2) (a := c / 4) (by linarith) fun d p hp => ?_).add
    (lint_limit_side hL hQ hγ h .right hf₂ mf₂ p₂ (fun x => le1 (mul_nonneg (h0 _) (r' _).1) (le1 (h0 _) (h1 _) (r' _).1 (r' _).2) (r _).1 (r _).2)
      (a := c / 4) (by linarith) fun d p hp => ?_)
  · show G d * ramp c (pr .left p) = 0
    rw [ramp_zero hc hp, mul_zero]
  · show G d * _ * ramp c (pr .right p) = 0
    rw [ramp_zero hc hp, mul_zero]

end CriticalFK.P290
