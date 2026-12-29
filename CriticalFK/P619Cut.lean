import CriticalFK.P619Phi
import CriticalFK.P619Base

/-! P619: a small moment of the length at some height, from the cut of the sphere. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P619
open S49 S08 S01

variable {G : Set ChainShape}

theorem int_three {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (h : α → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ∫⁻ x, c * (f x + g x + h x) ∂μ = c * (∫⁻ x, f x ∂μ + ∫⁻ x, g x ∂μ + ∫⁻ x, h x ∂μ) := by
  have h1 : Measurable fun x => f x + g x := hf.add hg
  rw [lintegral_const_mul' _ _ hc, lintegral_add_left h1, lintegral_add_left hf]

/-- The integral of `Phi` at one height. -/
theorem phi_height (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) :
    ∃ s₂ > (0 : ℝ), ∀ K : ℕ, 1 ≤ K → ∀ s : ℝ, 0 < s → s ≤ s₂ →
      ∫⁻ t : ℝ, ∫⁻ x, Phi G K s (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod plaw < ⊤ := by
  have := hC.1
  obtain ⟨κ₀, hκ, HD⟩ := decay hC
  obtain ⟨s₁, h1, H1⟩ := zed_moment hC (B := bIn) Metric.isOpen_ball.measurableSet fun q hq => neg_in hq
  obtain ⟨s₃, h3, H3⟩ := zed_moment hC (B := bOut) Metric.isOpen_ball.measurableSet fun q hq => neg_out hq
  refine ⟨min (κ₀ / 2) (min s₁ s₃), by positivity, fun K hK s hs hs2 => ?_⟩
  obtain ⟨M, hM, HD⟩ := HD (K + 1)
  obtain ⟨M₁, hM₁, H1⟩ := H1 K hK s hs (hs2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨M₃, hM₃, H3⟩ := H3 K hK s hs (hs2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs3 : 2 * s ≤ κ₀ := by linarith [hs2.trans (min_le_left _ _)]
  obtain ⟨-, -, -, -, b, hb, hfin⟩ := hC
  set E := ∫⁻ a, ENNReal.ofReal (Real.exp (b * a.2.1)) ∂chainShapeLaw whole
  set c := ENNReal.ofReal (4 / s * Real.exp s)
  set d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (216 * (1 + (2 * s) ^ 2 * |t|) ^ (-(6 / 5) : ℝ))
  have md : Measurable d := by fun_prop
  set f : ℝ → Smp → ℝ≥0∞ := fun t x => if |t| ≤ x.2.2.1 then 1 else 0
  have mf : ∀ t, Measurable (f t) := fun t => Measurable.ite (measurableSet_le measurable_const measurable_snd.snd.fst) measurable_const measurable_const
  have hin : ∀ t, ∫⁻ x, Phi G K s (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod plaw ≤
      c * (ENNReal.ofReal (Real.exp (-b * |t|)) * E + d t * (M + M₁) ^ (1 / 5 : ℝ) + d t * (M + M₃) ^ (1 / 5 : ℝ)) := by
    intro t
    rw [prod_symm (measurable_Phi mG hG K s) t]
    have m1 : Measurable fun x => dip (2 * s) t (K + 1) x * zed bIn K s t x := (measurable_dip _ _ _).mul (measurable_zed Metric.isOpen_ball.measurableSet _ _ _)
    have _m3 : Measurable fun x => dip (2 * s) t (K + 1) x * zed bOut K s t x := (measurable_dip _ _ _).mul (measurable_zed Metric.isOpen_ball.measurableSet _ _ _)
    calc _ ≤ ∫⁻ x, c * (f t x + dip (2 * s) t (K + 1) x * zed bIn K s t x + dip (2 * s) t (K + 1) x * zed bOut K s t x) ∂plaw := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_starts] with x hx
          set l₀ := (gEll G (twoEndedAt (0, x.1), t, x.2)).toReal
          have hl : ∀ m : ℝ, (gEll G (twoEndedAt (m, x.1), t, x.2)).toReal = Real.exp m * l₀ := fun m => by
            have h := gEll_height hG x.1 m 0 (t, x.2); rwa [zero_add] at h
          refine le_trans (lintegral_mono fun m => ?_) (len_height hs l₀ _ _ _)
          show Phi G K s (twoEndedAt (m, x.1), t, x.2) ≤ _
          rw [Phi, hl m]
          refine mul_le_mul_right ?_ _
          exact add_le_add (add_le_add le_rfl (ratio_le hs K t m bIn hx)) (mul_le_mul_left (ratio_le hs K t m bOut hx) _)
      _ = c * (∫⁻ x, f t x ∂plaw + ∫⁻ x, dip (2 * s) t (K + 1) x * zed bIn K s t x ∂plaw + ∫⁻ x, dip (2 * s) t (K + 1) x * zed bOut K s t x ∂plaw) :=
          int_three plaw (mf t) m1 _ ENNReal.ofReal_ne_top
      _ ≤ _ := by
          refine mul_le_mul_right (add_le_add (add_le_add ?_ ?_) ?_) _
          · have mE : Measurable fun a : ChainShape => ENNReal.ofReal (Real.exp (b * a.2.1)) := by fun_prop
            have e1 : ∫⁻ x : Smp, ENNReal.ofReal (Real.exp (b * x.2.2.1)) ∂plaw = E :=
              (measurePreserving_snd (μ := shapeLaw) (ν := chainShapeLaw whole)).lintegral_comp mE
            rw [← e1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun x => ?_
            show (if |t| ≤ x.2.2.1 then (1 : ℝ≥0∞) else 0) ≤ _
            split_ifs with h
            · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ENNReal.one_le_ofReal]
              exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left h hb.le])
            · exact bot_le
          · refine (HD (2 * s) (by positivity) hs3 t _ (measurable_zed Metric.isOpen_ball.measurableSet _ _ _).aemeasurable).trans ?_
            gcongr; exact H1 t
          · refine (HD (2 * s) (by positivity) hs3 t _ (measurable_zed Metric.isOpen_ball.measurableSet _ _ _).aemeasurable).trans ?_
            gcongr; exact H3 t
  have fin5 : ∀ N : ℝ≥0∞, N < ⊤ → (M + N) ^ (1 / 5 : ℝ) < ⊤ := fun N hN =>
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.add_lt_top.2 ⟨hM, hN⟩).ne
  have hd : ∫⁻ t, d t < ⊤ := decay_line (by positivity)
  have me : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-b * |t|)) := by fun_prop
  have he : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * |t|)) < ⊤ := by
    have h := exp_line hb 0
    simp only [add_zero] at h
    rw [h]; exact ENNReal.ofReal_lt_top
  refine (lintegral_mono hin).trans_lt ?_
  rw [int_three volume (me.mul_const _) (md.mul_const _) _ ENNReal.ofReal_ne_top, lintegral_mul_const _ me, lintegral_mul_const _ md, lintegral_mul_const _ md]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top he hfin,
    ENNReal.mul_lt_top hd (fin5 _ hM₁)⟩, ENNReal.mul_lt_top hd (fin5 _ hM₃)⟩)

/-- **A small moment of the length on small areas is finite under the cut.** -/
theorem cut_finite (hE : E3_transfer) (hC : E4_chain) (mG : MeasurableSet G) (hG : ∀ a ∈ G, Good a) (hG1 : ∀ᵐ a ∂chainShapeLaw whole, a ∈ G) :
    ∃ J : Measure (Rec deletedPlane), SphereCut J ∧ (∀ᵐ r ∂J, Turns r.core.1) ∧ ∃ s : ℝ, 0 < s ∧
      ∫⁻ r, low r.rim.core.1 * g₁ s r.core.1 ∂J < ⊤ := by
  obtain ⟨J, hJ, hF⟩ := hE
  have hT := ae_core hJ hF
  obtain ⟨s, hs, H⟩ := phi_height hC mG hG
  obtain ⟨ρ, h0, h1, A, hA, hX⟩ := compare hJ hF hs
  have hlog : Real.log ρ < 0 := Real.log_neg h0 h1
  set K := ⌈1 - Real.log ρ⌉₊
  have hK : 1 - Real.log ρ ≤ K := Nat.le_ceil _
  have hK1 : (1 : ℝ) ≤ K := by linarith
  have hK2 : 1 ≤ K := by exact_mod_cast hK1
  refine ⟨J, hJ, hT, s, hs, hX.trans_lt (ENNReal.mul_lt_top hA ?_)⟩
  have h2 : ∫⁻ r, Phi G K s (readCut r.1) ∂J < ⊤ := by
    rw [link_lintegral hJ hC (measurable_Phi mG hG K s)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H K hK2 s hs le_rfl)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) h2
  filter_upwards [hJ.valid, hT, ae_read hJ hC mG hG1] with r hr ht hg
  exact near_le hr ht hg h0 hK1 hK hs

/-- **At some height the length has a small moment.** -/
theorem seam_finite (hE : E3_transfer) (hC : E4_chain) : ∃ s : ℝ, 0 < s ∧ ∃ t₀ : ℝ, seamMoment (4 * s) t₀ < ⊤ := by
  have := hC.1
  obtain ⟨G, mG, hG, hG1⟩ := exists_good hE hC
  obtain ⟨J, hJ, hT, s, hs, hX⟩ := cut_finite hE hC mG hG hG1
  refine ⟨s, hs, ?_⟩
  by_contra hc
  push Not at hc
  have hm : ∀ t, seamMoment (4 * s) t = ⊤ := fun t => top_le_iff.1 (hc t)
  set Ψ : CField × ℝ × ChainShape → ℝ≥0∞ := fun p => ENNReal.ofReal ((gEll G p).toReal ^ (4 * s)) * low p.1
  have mlow : Measurable (low : CField → ℝ≥0∞) := Measurable.ite (measurableSet_le P602.measurable_mass measurable_const) measurable_const measurable_const
  have mΨ : Measurable Ψ := ((measurable_gEll mG hG).ennreal_toReal.pow_const _).ennreal_ofReal.mul (mlow.comp measurable_fst)
  have h1 : ∫⁻ r, Ψ (readCut r.1) ∂J < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hX
    filter_upwards [hJ.valid, hT, ae_read hJ hC mG hG1] with r hr ht hg
    have he : gEll G (readCut r.1) = perim 2 r.core.1 := by
      rw [core_perim hr ht]; exact gEll_eq (h := r.1.1.1) (t := logRadius r.1.2) hg
    show ENNReal.ofReal ((gEll G (readCut r.1)).toReal ^ (4 * s)) * low r.1.1.1 ≤ _
    rw [he, g₁]
    by_cases h : mass 2 r.1.1.1 ≤ ENNReal.ofReal (Real.exp 1)
    · have h2 := sides_le hr
      rw [low, low, low, ite_eq_left h, ite_eq_left (h2.1.trans h), ite_eq_left (h2.2.trans h), one_mul]
    · rw [low, ite_eq_right h, mul_zero]; exact bot_le
  rw [link_lintegral hJ hC mΨ] at h1
  have h2 : ∀ t : ℝ, ∫⁻ x, Ψ (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod (palmShapeInput whole) = ⊤ := by
    intro t
    refine top_le_iff.1 ?_
    rw [← hm t]
    refine le_trans ?_ (le_of_eq (prod_symm mΨ t).symm)
    refine lintegral_mono_ae ?_
    have hA : ∀ᵐ x ∂plaw, 0 < criticalTotal x.1 ∧ criticalTotal x.1 < ⊤ :=
      (measurePreserving_fst (μ := shapeLaw) (ν := chainShapeLaw whole)).quasiMeasurePreserving.ae ae_total
    filter_upwards [ae_shape hG1, ae_starts, hA] with x hx hω hAx
    set m₀ := -Real.log (criticalTotal x.1).toReal / 2 with hm₀
    have h3 : ∀ m ∈ Icc m₀ (m₀ + 1 / 2), ENNReal.ofReal (seamLen t x ^ (4 * s)) ≤ Ψ (twoEndedAt (m, x.1), t, x.2) := by
      intro m hm
      have e1 : (gEll G (twoEndedAt (m, x.1), t, x.2)).toReal = Real.exp (m - m₀) * seamLen t x := by
        have h := gEll_height hG x.1 (m - m₀) m₀ (t, x.2)
        rw [add_sub_cancel] at h
        rw [h, seamLen_eq t x hx]
      have e2 : low (twoEndedAt (m, x.1)) = 1 := by
        refine ite_eq_left ?_
        rw [S49.mass, area_at hω]
        calc _ ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (2 * m₀)) * criticalTotal x.1 := by
              refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hm.2])
          _ = _ := by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc, sphere_height hAx, mul_one]
      show _ ≤ ENNReal.ofReal ((gEll G (twoEndedAt (m, x.1), t, x.2)).toReal ^ (4 * s)) * low (twoEndedAt (m, x.1))
      rw [e1, e2, mul_one]
      have h0 : 0 ≤ seamLen t x := ENNReal.toReal_nonneg
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 ?_ (by positivity))
      exact le_mul_of_one_le_left h0 (Real.one_le_exp (by linarith [hm.1]))
    calc ENNReal.ofReal (seamLen t x ^ (4 * s)) = ∫⁻ _ in Icc m₀ (m₀ + 1 / 2), ENNReal.ofReal (seamLen t x ^ (4 * s)) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) := by
          rw [setLIntegral_const, Measure.smul_apply, Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ∫⁻ m in Icc m₀ (m₀ + 1 / 2), Ψ (twoEndedAt (m, x.1), t, x.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)) := setLIntegral_mono' measurableSet_Icc h3
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h3 : ENNReal.ofReal (1 / Real.pi ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h4 : ∫⁻ t : ℝ, ∫⁻ x, Ψ (twoEndedAt (x.1, x.2.1), t, x.2.2) ∂((2 : ℝ≥0∞) • (volume : Measure ℝ)).prod (palmShapeInput whole) = ⊤ := by
    refine (lintegral_congr (g := fun _ => (⊤ : ℝ≥0∞)) h2).trans ?_
    rw [lintegral_const, Real.volume_univ]; exact ENNReal.top_mul_top
  rw [h4, ENNReal.mul_top h3] at h1
  exact lt_irrefl _ h1

end CriticalFK.P619
