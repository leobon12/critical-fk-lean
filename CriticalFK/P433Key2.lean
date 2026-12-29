import CriticalFK.P433Key

/-! P433, part K2: the comparison with the main term, uniformly in the length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB MoT.S24N9A
open MoT.S04L4 (dil)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal unitInterval
namespace CriticalFK.P433

variable {η a l : ℝ} {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- A window for the length. -/
structure Wd (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  cpt : HasCompactSupport φ
  nn : ∀ x, 0 ≤ φ x

/-- The integral of the window. -/
def Ph (φ : ℝ → ℝ) (η : ℝ) : ℝ≥0∞ := ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η))

theorem pow_mem (h32 : η ∈ Ioo (3 / 2 : ℝ) 2) : 2 * dDr η / η ∈ Icc (0 : ℝ) 2 := by
  have h := dDr_mem h32
  have h0 : 0 < η := by linarith [h32.1]
  exact ⟨div_nonneg (by linarith [h.1]) h0.le, by rw [div_le_iff₀ h0]; linarith [h.2, h32.1]⟩

theorem Wd.le {φ : ℝ → ℝ} (W : Wd φ) (h32 : η ∈ Ioo (3 / 2 : ℝ) 2) {x : ℝ} (hx : 0 < x) : φ x * x ^ (2 * dDr η / η) ≤ φ x * (1 + x ^ 2) := by
  refine mul_le_mul_of_nonneg_left ?_ (W.nn x)
  have h := pow_mem h32
  rcases le_total x 1 with h1 | h1
  · exact (Real.rpow_le_one hx.le h1 h.1).trans (by nlinarith)
  · refine (Real.rpow_le_rpow_of_exponent_le h1 h.2).trans ?_
    rw [Real.rpow_two]; linarith

theorem Wd.fin {φ : ℝ → ℝ} (W : Wd φ) : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * (1 + x ^ 2)) < ⊤ := by
  have h : Integrable fun x => φ x * (1 + x ^ 2) := (W.cont.mul (by fun_prop)).integrable_of_hasCompactSupport W.cpt.mul_right
  exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt h.lintegral_lt_top

theorem Wd.ph_le {φ : ℝ → ℝ} (W : Wd φ) (h32 : η ∈ Ioo (3 / 2 : ℝ) 2) : Ph φ η ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * (1 + x ^ 2)) :=
  setLIntegral_mono' measurableSet_Ioi fun _ hx => ENNReal.ofReal_le_ofReal (W.le h32 hx)

theorem Wd.meas {φ : ℝ → ℝ} (W : Wd φ) (p : ℝ) : Measurable fun x => ENNReal.ofReal (φ x * x ^ p) :=
  (W.cont.measurable.mul (measurable_id.pow_const p)).ennreal_ofReal

theorem dDr_small {q : ℝ} (h32 : η ∈ Ioo (3 / 2 : ℝ) 2) (h : 2 - q / 4 < η) : dDr η ≤ q / 2 := by
  have h0 : 0 < η := by linarith [h32.1]
  rw [dDr_eq h0.ne']
  have : 2 / η - η / 2 = (2 - η) * ((2 + η) / (2 * η)) := by field_simp; ring
  rw [this]
  have h1 : (2 + η) / (2 * η) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith [h32.1]
  have h2 : 0 ≤ (2 + η) / (2 * η) := by positivity
  nlinarith [h32.2]

/-- The factor of the heights. -/
def eh (η M' : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(dDr η * M')))

/-- What is left of the difference. -/
def Dl (c : Cpl) (H : Hlf (dDr η)) (l : ℝ) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (x M' : ℝ) : ℝ≥0∞ :=
  eh η M' * if 2 / η * Real.log (l * x) < M' then Ft c H (1 / η) l χ G (x, M') else Fb c H (1 / η) l χ G (x, M')

theorem meh : Measurable (eh η) := by unfold eh; fun_prop

theorem mDl (c : Cpl) (H : Hlf (dDr η)) (l : ℝ) (hχ : Measurable χ) (hG : Measurable G) : Measurable fun p : ℝ × ℝ => Dl c H l χ G p.1 p.2 := by
  obtain ⟨m1, m2, m3⟩ := mF3 c H (1 / η) l hχ hG
  exact (meh.comp measurable_snd).mul (Measurable.ite (measurableSet_lt ((Real.measurable_log.comp (measurable_fst.const_mul l)).const_mul _) measurable_snd) m3 m2)

theorem eh_le {q M' : ℝ} (hd : 0 ≤ dDr η) (h : dDr η ≤ q / 2) : eh η M' * ENNReal.ofReal (Real.exp (-(q * |M'|))) ≤ ENNReal.ofReal (Real.exp (-(q / 2 * |M'|))) := by
  unfold eh
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : -(dDr η * M') ≤ dDr η * |M'| := by rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hd
  nlinarith [abs_nonneg M', mul_le_mul_of_nonneg_right h (abs_nonneg M')]

theorem exp_fin {q : ℝ} (hq : 0 < q) : ∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(q / 2 * |M'|))) < ⊤ := by
  have h : Integrable fun M' : ℝ => Real.exp (-(q / 2 * |M'|)) := by
    have hb := half_pos hq
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine (integrableOn_exp_mul_Iic hb 0).congr_fun (fun x hx => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (show x ≤ 0 from hx), mul_neg, neg_neg]
    · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hb) 0).congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [abs_of_pos (show 0 < x from hx), neg_mul]
  exact h.lintegral_lt_top

/-- **The comparison**, with explicit remainder, and the bounds. -/
theorem cmp (c : Cpl) (H : Hlf (dDr η)) (hη : η ∈ Ioo (0 : ℝ) 2) (l : ℝ) (hχ : Measurable χ) (hG : Measurable G) (φ : ℝ → ℝ) (W : Wd φ) :
    c.BB H φ χ G (1 / η) l ≤ Ph φ η * (c.WW η (1 / η) * II χ G η) + (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', Dl c H l χ G x M') ∧
    Ph φ η * (c.WW η (1 / η) * II χ G η) ≤ c.BB H φ χ G (1 / η) l + (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', Dl c H l χ G x M') := by
  obtain ⟨m1, m2, m3⟩ := mF3 c H (1 / η) l hχ hG
  have ha0 : 0 < 1 / η := one_div_pos.2 hη.1
  have mD := mDl c H l hχ hG
  have mx := W.meas (2 * dDr η / η)
  have mJ : Measurable fun x => ∫⁻ M', Dl c H l χ G x M' := mD.lintegral_prod_right'
  have main : ∀ x, ∫⁻ M', eh η M' * Fb c H (1 / η) l χ G (x, M') = c.WW η (1 / η) * II χ G η := fun x => c.main_int hη ha0 H hχ hG x
  have mi : ∀ x, Measurable ((Ioi (2 / η * Real.log (l * x))).indicator fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) := fun x =>
    (meh.mul (m1.comp measurable_prodMk_left)).indicator measurableSet_Ioi
  have mI : Measurable fun x => ∫⁻ M', (Ioi (2 / η * Real.log (l * x))).indicator (fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) M' := by
    have m4 : Measurable fun p : ℝ × ℝ => {p : ℝ × ℝ | 2 / η * Real.log (l * p.1) < p.2}.indicator (fun p => eh η p.2 * Fk c H (1 / η) l χ G p) p :=
      ((meh.comp measurable_snd).mul m1).indicator (measurableSet_lt ((Real.measurable_log.comp (measurable_fst.const_mul l)).const_mul _) measurable_snd)
    exact m4.lintegral_prod_right'
  have i1 : ∀ x, ∫⁻ M', (Ioi (2 / η * Real.log (l * x))).indicator (fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) M' ≤
      c.WW η (1 / η) * II χ G η + ∫⁻ M', Dl c H l χ G x M' := fun x => by
    rw [← main x]
    refine le_of_le_of_eq (lintegral_mono fun M' => ?_) (lintegral_add_left (f := fun M' => eh η M' * Fb c H (1 / η) l χ G (x, M'))
      (meh.mul (m2.comp measurable_prodMk_left)) _)
    by_cases h : 2 / η * Real.log (l * x) < M'
    · rw [indicator_of_mem (show M' ∈ Ioi _ from h)]
      unfold Dl; rw [ite_eq_left h, ← mul_add]
      exact mul_le_mul_right (F_le c H _ l hχ hG (x, M')).1 _
    · rw [indicator_of_notMem (show M' ∉ Ioi _ from h)]; exact zero_le
  have i2 : ∀ x, c.WW η (1 / η) * II χ G η ≤ (∫⁻ M', (Ioi (2 / η * Real.log (l * x))).indicator (fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) M') +
      ∫⁻ M', Dl c H l χ G x M' := fun x => by
    rw [← main x]
    refine le_of_le_of_eq (lintegral_mono fun M' => ?_) (lintegral_add_left (mi x) _)
    by_cases h : 2 / η * Real.log (l * x) < M'
    · rw [indicator_of_mem (show M' ∈ Ioi _ from h)]
      unfold Dl; rw [ite_eq_left h, ← mul_add]
      exact mul_le_mul_right (F_le c H _ l hχ hG (x, M')).2.1 _
    · unfold Dl; rw [ite_eq_right h]; exact le_add_self
  constructor
  · calc c.BB H φ χ G (1 / η) l ≤ ∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * (c.WW η (1 / η) * II χ G η) +
            ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', Dl c H l χ G x M') := lintegral_mono fun x => (mul_le_mul_right (i1 x) _).trans (mul_add _ _ _).le
      _ = _ := (lintegral_add_right _ (mx.mul mJ)).trans (congrArg (· + _) (lintegral_mul_const _ mx))
  · calc Ph φ η * (c.WW η (1 / η) * II χ G η) = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * (c.WW η (1 / η) * II χ G η) := (lintegral_mul_const _ mx).symm
      _ ≤ ∫⁻ x in Ioi (0 : ℝ), (ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) *
            (∫⁻ M', (Ioi (2 / η * Real.log (l * x))).indicator (fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) M') +
            ENNReal.ofReal (φ x * x ^ (2 * dDr η / η)) * ∫⁻ M', Dl c H l χ G x M') := lintegral_mono fun x => (mul_le_mul_right (i2 x) _).trans (mul_add _ _ _).le
      _ = _ := lintegral_add_right _ (mx.mul mJ)

/-- **The remainder goes to zero**, and everything is bounded. -/
theorem Cpl.key (c : Cpl) : ∃ (g : ℝ) (C : ℝ≥0∞), g ∈ Ico (3 / 2 : ℝ) 2 ∧ C < ⊤ ∧
    (∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tst χ G B δ → Measurable χ → Measurable G → ∀ η ∈ Ioo g 2,
      (∀ H : Hlf (dDr η), ∀ φ, Wd φ → ∀ l, 0 < l → c.BB H φ χ G (1 / η) l ≤ Ph φ η * (KD B δ * C)) ∧ c.WW η (1 / η) * II χ G η ≤ KD B δ * C) ∧
    ∀ (S : Sq g) (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tst χ G B δ → Continuous χ → Continuous G → (∀ p, χ p ≠ ⊤) → (∀ y, G y ≠ ⊤) →
      ∀ φ, Wd φ → Tendsto (fun n => ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (φ x * x ^ (2 * dDr (S.η n) / S.η n)) * ∫⁻ M', Dl c (S.H n) (S.l n) χ G x M') atTop (𝓝 0) := by
  obtain ⟨g₁, hg₁, h1⟩ := c.dt_mean
  obtain ⟨q, g₂, C, hq, hg₂, hC, h2⟩ := c.dom_int
  let E := ∫⁻ M' : ℝ, ENNReal.ofReal (Real.exp (-(q / 2 * |M'|)))
  have hE : E < ⊤ := exp_fin hq
  let g := max (max g₁ g₂) (2 - q / 4)
  have hg : 3 / 2 ≤ g := hg₁.1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have m₂ : ∀ η ∈ Ioo g 2, η ∈ Ioo g₂ 2 ∧ η ∈ Ioo (3 / 2 : ℝ) 2 ∧ dDr η ≤ q / 2 := fun η h =>
    have h32 : η ∈ Ioo (3 / 2 : ℝ) 2 := ⟨hg.trans_lt h.1, h.2⟩
    ⟨⟨((le_max_right _ _).trans (le_max_left _ _)).trans_lt h.1, h.2⟩, h32, dDr_small h32 ((le_max_right _ _).trans_lt h.1)⟩
  -- the bound of the integrand in the height
  have pt : ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (B : ℝ≥0∞) (δ : ℝ), Tst χ G B δ → Measurable χ → Measurable G → ∀ η ∈ Ioo g 2, ∀ H : Hlf (dDr η), ∀ l x, 0 < l * x →
      (∀ᵐ M' : ℝ, (Ioi (2 / η * Real.log (l * x))).indicator (fun M' => eh η M' * Fk c H (1 / η) l χ G (x, M')) M' ≤ KD B δ * C * ENNReal.ofReal (Real.exp (-(q / 2 * |M'|)))) ∧
      (∀ M' : ℝ, eh η M' * Fb c H (1 / η) l χ G (x, M') ≤ KD B δ * C * ENNReal.ofReal (Real.exp (-(q / 2 * |M'|)))) ∧
      ∀ᵐ M' : ℝ, Dl c H l χ G x M' ≤ 2 * (KD B δ * C) * ENNReal.ofReal (Real.exp (-(q / 2 * |M'|))) := fun χ G B δ T hχ hG η hη H l x hlx => by
    obtain ⟨e1, e2, e3⟩ := m₂ η hη
    obtain ⟨p1, p2⟩ := h2 η e1 H l x hlx χ G B δ T
    have low : ∀ {M' : ℝ} {F K : ℝ≥0∞}, F ≤ K * ENNReal.ofReal (Real.exp (-(q * |M'|))) → eh η M' * F ≤ K * ENNReal.ofReal (Real.exp (-(q / 2 * |M'|))) := fun {M' F K} h => by
      refine (mul_le_mul_right h _).trans ?_
      rw [mul_left_comm]; exact mul_le_mul_right (eh_le (dDr_mem e2).1 e3) _
    refine ⟨p1.mono fun M' h => ?_, fun M' => low (p2 M'), p1.mono fun M' h => ?_⟩
    · by_cases hu : 2 / η * Real.log (l * x) < M'
      · rw [indicator_of_mem (show M' ∈ Ioi _ from hu)]; exact low (h hu)
      · rw [indicator_of_notMem (show M' ∉ Ioi _ from hu)]; exact zero_le
    · unfold Dl
      by_cases hu : 2 / η * Real.log (l * x) < M'
      · rw [ite_eq_left hu]
        refine low ((F_le c H _ l hχ hG (x, M')).2.2.trans ((add_le_add (h hu) (p2 M')).trans (le_of_eq ?_)))
        ring
      · rw [ite_eq_right hu]
        refine low ((p2 M').trans ?_)
        rw [mul_assoc 2]; exact le_mul_of_one_le_left' (by norm_num)
  refine ⟨g, C * E, ⟨hg, max_lt (max_lt hg₁.2 hg₂.2) (by linarith)⟩, ENNReal.mul_lt_top hC hE, fun χ G B δ T hχ hG η hη => ⟨fun H φ W l hl => ?_, ?_⟩, ?_⟩
  · rw [← mul_assoc (KD B δ)]
    refine le_of_le_of_eq ?_ (lintegral_mul_const _ (W.meas _))
    refine setLIntegral_mono' measurableSet_Ioi fun x hx => mul_le_mul_right ?_ _
    refine (lintegral_mono_ae (pt χ G B δ T hχ hG η hη H l x (mul_pos hl hx)).1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (KD_lt T.St δ).ne hC.ne)]
  · obtain ⟨e1, e2, e3⟩ := m₂ η hη
    have hη0 : η ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [e2.1], e2.2⟩
    obtain ⟨H⟩ := exists_hlf (dDr_pos hη0)
    rw [← mul_assoc (KD B δ), ← c.main_int (l := 1) hη0 (one_div_pos.2 hη0.1) H hχ hG 1]
    refine (lintegral_mono fun M' => (pt χ G B δ T hχ hG η hη H 1 1 (by norm_num)).2.1 M').trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (KD_lt T.St δ).ne hC.ne)]
  · intro S χ G B δ T hχ hG fχ fG φ W
    have hKC : 2 * (KD B δ * C) < ⊤ := ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (KD_lt T.St δ) hC)
    let S₁ : Sq g₁ := ⟨S.η, S.l, S.H, fun n => ⟨((le_max_left _ _).trans (le_max_left _ _)).trans_lt (S.mem n).1, (S.mem n).2⟩, S.two, S.l0, S.lz⟩
    have mD := fun n => mDl c (S.H n) (S.l n) hχ.measurable (cont_meas hG)
    have inner : ∀ x, 0 < x → Tendsto (fun n => ∫⁻ M', Dl c (S.H n) (S.l n) χ G x M') atTop (𝓝 0) := fun x hx => by
      have hF : ∀ᵐ M' : ℝ, ∀ᵐ r ∂QQ, Good c S₁ x M' r := by
        have h3 : ∀ᵐ M' : ℝ, ∀ n, 2 / S.η n * Real.log (S.l n * x) < M' → ∀ᵐ r ∂QQ, Fx c (S.H n) (1 / S.η n) (S.l n) x M' r := ae_all_iff.2 fun n => by
          have h32 := S.m32 hg n
          exact c.facts ⟨by linarith [h32.1], h32.2⟩ (by linarith [(a_mem h32).1]) (S.H n) (mul_pos (S.l0 n) hx)
        filter_upwards [h3] with M' h
        refine ae_all_iff.2 fun n => ?_
        by_cases hu : 2 / S.η n * Real.log (S.l n * x) < M'
        · exact (h n hu).mono fun r F _ => F
        · exact ae_of_all _ fun r h' => absurd h' hu
      have lim := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure ℝ)) (F := fun n M' => Dl c (S.H n) (S.l n) χ G x M') (f := fun _ => 0)
        (fun M' => 2 * (KD B δ * C) * ENNReal.ofReal (Real.exp (-(q / 2 * |M'|)))) (fun n => ((mD n).comp measurable_prodMk_left).aemeasurable)
        (fun n => (pt χ G B δ T hχ.measurable (cont_meas hG) (S.η n) (S.mem n) (S.H n) (S.l n) x (mul_pos (S.l0 n) hx)).2.2)
        (by rw [lintegral_const_mul' _ _ hKC.ne]; exact (ENNReal.mul_lt_top hKC hE).ne) ?_
      · simpa using lim
      · filter_upwards [hF] with M' h
        have h4 : Tendsto (fun n => Ft c (S.H n) (1 / S.η n) (S.l n) χ G (x, M')) atTop (𝓝 0) := h1 S₁ x M' hx h χ G hχ hG fχ fG B T.St T.le
        have h5 : Tendsto (fun n => ENNReal.ofReal (Real.exp |M'|) * Ft c (S.H n) (1 / S.η n) (S.l n) χ G (x, M')) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul h4 (Or.inr ENNReal.ofReal_ne_top)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h5 (Eventually.of_forall fun _ => zero_le) ?_
        filter_upwards [(Sq.u_top (S := S) hg hx).eventually_lt_atBot M'] with n hn
        unfold Dl; rw [ite_eq_left hn]
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
        have hd := dDr_mem (S.m32 hg n)
        nlinarith [neg_abs_le M', abs_nonneg M', mul_le_mul_of_nonneg_left (neg_abs_le M') hd.1, mul_le_mul_of_nonneg_right hd.2 (abs_nonneg M')]
    have lim := tendsto_lintegral_of_dominated_convergence' (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (F := fun n x => ENNReal.ofReal (φ x * x ^ (2 * dDr (S.η n) / S.η n)) * ∫⁻ M', Dl c (S.H n) (S.l n) χ G x M') (f := fun _ => 0)
      (fun x => ENNReal.ofReal (φ x * (1 + x ^ 2)) * (2 * (KD B δ * C) * E)) (fun n => ((W.meas _).mul (mD n).lintegral_prod_right').aemeasurable)
      (fun n => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
      (by rw [lintegral_mul_const' _ _ (ENNReal.mul_lt_top hKC hE).ne]; exact (ENNReal.mul_lt_top W.fin (ENNReal.mul_lt_top hKC hE)).ne)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    · simpa using lim
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal (W.le (S.m32 hg n) hx)) ?_
      refine (lintegral_mono_ae (pt χ G B δ T hχ.measurable (cont_meas hG) (S.η n) (S.mem n) (S.H n) (S.l n) x (mul_pos (S.l0 n) hx)).2.2).trans ?_
      rw [lintegral_const_mul' _ _ hKC.ne]
    · have h6 : Tendsto (fun n => ENNReal.ofReal (φ x * (1 + x ^ 2)) * ∫⁻ M', Dl c (S.H n) (S.l n) χ G x M') atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul (inner x hx) (Or.inr ENNReal.ofReal_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le) fun n =>
        mul_le_mul_left (ENNReal.ofReal_le_ofReal (W.le (S.m32 hg n) hx)) _

end CriticalFK.P433
