import CriticalFK.P848Mass

/-! P848, the lower tail of the area of `below`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P848
open S49 P604

variable {γ : ℝ}

/-- The band which is seen at the times `[-2, 0)`. -/
def kk (γ M : ℝ) (w : Two) : ℕ := ⌊endT (dr γ) w M⌋₊ + 1

theorem measurable_kk (γ M : ℝ) : Measurable (kk γ M) :=
  (measurable_of_countable fun n : ℕ => n + 1).comp (Nat.measurable_floor.comp (measurable_endT _ _))

theorem band_time (γ M : ℝ) (w : Two) {u : ℂ} (hu : u ∈ P604.band (kk γ M w)) :
    -3 ≤ Real.log ‖u‖ + endT (dr γ) w M ∧ Real.log ‖u‖ + endT (dr γ) w M < 0 := by
  have h1 := Nat.floor_le (endT_nonneg (dr γ) w M)
  have h2 := Nat.lt_floor_add_one (endT (dr γ) w M)
  have h3 : ((kk γ M w : ℕ) : ℝ) = (⌊endT (dr γ) w M⌋₊ : ℝ) + 1 := by unfold kk; push_cast; ring
  have h4 := hu.2.2.1
  have h5 := hu.2.2.2
  rw [h3] at h4 h5
  constructor <;> linarith

/-- The majorant of the negative power of the area. -/
def LL (r γ M : ℝ) (x : Two × PField) : ℝ≥0∞ :=
  Up (2 * r) (dr γ) x.1.2 * (ENNReal.ofReal (pr γ x.2 ^ (2 * r)) * nu γ x.2 (P604.band (kk γ M x.1)) ^ (-r))

theorem measurable_nuk (γ M : ℝ) : Measurable fun x : Two × PField => nu γ x.2 (P604.band (kk γ M x.1)) := by
  exact meas_index (F := fun (x : Two × PField) (j : ℕ) => nu γ x.2 (P604.band (j : ℝ)))
    (fun j => (measurable_nu γ (measurableSet_band j)).comp measurable_snd) ((measurable_kk γ M).comp measurable_fst)

theorem aemeas_LL (hW : AEMeasurable (fun G : PField => perim γ G) halfLat) (r M : ℝ) : AEMeasurable (LL r γ M) base := by
  have h1 : AEMeasurable (fun x : Two × PField => ENNReal.ofReal (pr γ x.2 ^ (2 * r))) base :=
    ((hW.ennreal_toReal.pow_const (2 * r)).ennreal_ofReal).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have h2 : Measurable fun x : Two × PField => Up (2 * r) (dr γ) x.1.2 := (measurable_Up _ _).comp (measurable_snd.comp measurable_fst)
  exact h2.aemeasurable.mul (h1.mul ((measurable_nuk γ M).pow_const _).aemeasurable)

/-- If the area is at most `V`, then the majorant is large. -/
theorem le_LL (hγ : S04.Subcritical γ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) {M V : ℝ} (hV : 0 < V) {w : Two}
    (hw : Continuous (dfc (dr γ) w)) {G : PField} (hG : Sk03.AreaGood γ G) (hp : 0 < pr γ G) (hU : Up (2 * r) (dr γ) w.2 < ⊤)
    (h : S49.mass γ (below γ l (w, G, M)) ≤ ENNReal.ofReal V) :
    ENNReal.ofReal (V ^ (-r) * l ^ (2 * r) * Real.exp (r * γ * M)) ≤ LL r γ M (w, G) := by
  have h0 : 0 < γ := sub_pos' hγ
  set U := Up (2 * r) (dr γ) w.2 with hUd
  set N := nu γ G (P604.band (kk γ M w)) with hN
  have hU1 : 1 ≤ U := by
    refine le_iSup₂_of_le (0 : ℝ≥0) ⟨le_rfl, zero_le⟩ ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    rw [neg_neg]
    exact mul_nonneg (by positivity) (condPos_nonneg _ _ _ _)
  have hu1 : 1 ≤ U.toReal := by
    have := ENNReal.toReal_mono hU.ne hU1
    rwa [ENNReal.toReal_one] at this
  have hu0 : 0 < U.toReal := by linarith
  -- the deficit on the band
  have hd : ∀ u ∈ P604.band (kk γ M w), Real.exp (r * (γ * dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M))) ≤ U.toReal := fun u hu => by
    obtain ⟨a, b⟩ := band_time γ M w hu
    have h1 := ENNReal.toReal_mono hU.ne (dfc_le_Up (2 * r) (dr γ) w a b)
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at h1
    refine le_trans (Real.exp_le_exp.2 ?_) h1
    have h2 := dfc_nonneg (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M)
    have h3 := mul_le_mul_of_nonneg_right hγ.2.le (mul_nonneg hr.le h2)
    linarith
  have hd2 : ∀ u ∈ P604.band (kk γ M w), U.toReal ^ (-r⁻¹) ≤ Real.exp (-(γ * dfc (dr γ) w (Real.log ‖u‖ + endT (dr γ) w M))) := fun u hu => by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (hd u hu) (neg_nonpos.2 (inv_pos.2 hr).le)
    refine h1.trans (le_of_eq ?_)
    rw [← Real.exp_mul]
    congr 1
    field_simp
  have i1 : ENNReal.ofReal (U.toReal ^ (-r⁻¹)) * N ≤ II γ w G M := by
    rw [← setLIntegral_const]
    exact (setLIntegral_mono' (measurableSet_band _) fun u hu => ENNReal.ofReal_le_ofReal (hd2 u hu)).trans (setLIntegral_le_lintegral _ _)
  rw [mass_eq hγ hl M hw hG hp] at h
  set X := (l / pr γ G) ^ 2 * Real.exp (γ * M) with hX
  have hX0 : 0 < X := by positivity
  have hY0 : 0 < X * U.toReal ^ (-r⁻¹) := mul_pos hX0 (Real.rpow_pos_of_pos hu0 _)
  have i2 : ENNReal.ofReal (X * U.toReal ^ (-r⁻¹)) * N ≤ ENNReal.ofReal V := by
    rw [ENNReal.ofReal_mul hX0.le, mul_assoc]
    exact (mul_le_mul_right i1 _).trans h
  have i3 : N ≤ ENNReal.ofReal (V / (X * U.toReal ^ (-r⁻¹))) := by
    rw [ENNReal.ofReal_div_of_pos hY0]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hY0).ne') (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    rwa [mul_comm]
  have i4 : ENNReal.ofReal ((V / (X * U.toReal ^ (-r⁻¹))) ^ (-r)) ≤ N ^ (-r) := by
    rw [← ENNReal.ofReal_rpow_of_pos (div_pos hV hY0), ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow i3 hr.le)
  have e1 : V ^ (-r) * l ^ (2 * r) * Real.exp (r * γ * M) =
      U.toReal * (pr γ G ^ (2 * r) * (V / (X * U.toReal ^ (-r⁻¹))) ^ (-r)) := by
    have a1 : (V / (X * U.toReal ^ (-r⁻¹))) ^ (-r) = V ^ (-r) * (X ^ r * U.toReal⁻¹) := by
      rw [Real.div_rpow hV.le hY0.le, Real.rpow_neg hY0.le, div_inv_eq_mul, Real.mul_rpow hX0.le (Real.rpow_nonneg hu0.le _),
        ← Real.rpow_mul hu0.le, neg_mul, inv_mul_cancel₀ hr.ne', Real.rpow_neg_one]
    have a2 : X ^ r = l ^ (2 * r) / pr γ G ^ (2 * r) * Real.exp (r * γ * M) := by
      rw [hX, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hl hp).le,
        Real.div_rpow hl.le hp.le]
      congr 2
      ring
    have a3 : pr γ G ^ (2 * r) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
    rw [a1, a2]
    field_simp
  rw [e1, ENNReal.ofReal_mul hu0.le, ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _), ENNReal.ofReal_toReal hU.ne]
  exact mul_le_mul_right (mul_le_mul_right i4 _) _

theorem pow_le_one_add {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (x : ℝ≥0∞) : x ^ s ≤ 1 + x ^ t := by
  rcases le_total x 1 with hx | hx
  · exact (ENNReal.rpow_le_one hx h0).trans le_self_add
  · exact (ENNReal.rpow_le_rpow_of_exponent_le hx h).trans le_add_self

theorem mul_le_sq (a b : ℝ≥0∞) : a * b ≤ a ^ (2 : ℝ) + b ^ (2 : ℝ) := by
  rw [ENNReal.rpow_two, ENNReal.rpow_two]
  rcases le_total a b with h | h
  · exact (mul_le_mul_left h b).trans (by rw [← sq]; exact le_add_self)
  · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_self_add)

/-- The weight, the perimeter and the band together. -/
theorem prod_le {r p a b : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (h1 : 2 * p + 4 * r ≤ a) (h2 : 2 * r ≤ b) {P : ℝ≥0∞} (hP : P ≠ ⊤) (h0 : 0 < P.toReal)
    (N : ℝ≥0∞) : ENNReal.ofReal (P.toReal ^ p) * (ENNReal.ofReal (P.toReal ^ (2 * r)) * N ^ (-r)) ≤ (1 + P ^ a) + (1 + N ^ (-b)) := by
  have e : ENNReal.ofReal (P.toReal ^ p) * ENNReal.ofReal (P.toReal ^ (2 * r)) = P ^ (p + 2 * r) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), ← Real.rpow_add h0, ← ENNReal.ofReal_rpow_of_pos h0, ENNReal.ofReal_toReal hP]
  rw [← mul_assoc, e]
  refine (mul_le_sq _ _).trans (add_le_add ?_ ?_)
  · rw [← ENNReal.rpow_mul]
    exact pow_le_one_add (by nlinarith) (by linarith) P
  · rw [← ENNReal.rpow_mul, show -r * 2 = -(2 * r) by ring, ENNReal.rpow_neg, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_rpow]
    exact pow_le_one_add (by positivity) h2 _

theorem LL_mean (hP : Perimeter) (hγ : S04.Subcritical γ) {r a b : ℝ} (hr : 0 < r) (h1 : 2 * pw γ + 4 * r ≤ a) (h2 : 2 * r ≤ b)
    {CP CL CU : ℝ≥0∞} (hCP : ∫⁻ G, perim γ G ^ a ∂halfLat ≤ CP) (hCL : ∀ s : ℝ, 1 ≤ s → ∫⁻ G, nu γ G (P604.band s) ^ (-b) ∂halfLat ≤ CL)
    (hCU : ∫⁻ v, Up (2 * r) (dr γ) v ∂S01.vectorWiener ≤ CU) (M : ℝ) :
    ∫⁻ x, LL r γ M x ∂sect γ ≤ CU * ((1 + CP) + (1 + CL)) := by
  obtain ⟨hW, hpos⟩ := hP.1 γ (Or.inl hγ)
  obtain ⟨W, mW, eW, hs⟩ := sect_eq hW
  have mU : Measurable fun w : Two => Up (2 * r) (dr γ) w.2 := (measurable_Up _ _).comp measurable_snd
  have mW2 : AEMeasurable (fun x : Two × PField => W x.2) base := (mW.comp measurable_snd).aemeasurable
  rw [hs, lintegral_withDensity_eq_lintegral_mul₀ mW2 (aemeas_LL hW r M)]
  calc ∫⁻ x, ((fun x : Two × PField => W x.2) * LL r γ M) x ∂base
      ≤ ∫⁻ x : Two × PField, Up (2 * r) (dr γ) x.1.2 * ((1 + perim γ x.2 ^ a) + (1 + nu γ x.2 (P604.band (kk γ M x.1)) ^ (-b))) ∂base := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae eW, Measure.quasiMeasurePreserving_snd.ae hpos] with x e1 e2
        simp only [Pi.mul_apply]
        rw [← e1]
        unfold LL
        rw [mul_left_comm]
        exact mul_le_mul_right (prod_le hr (pw_pos hγ).le h1 h2 e2.2.ne (ENNReal.toReal_pos e2.1.ne' e2.2.ne) _) _
    _ ≤ ∫⁻ w, ∫⁻ G, Up (2 * r) (dr γ) w.2 * ((1 + perim γ G ^ a) + (1 + nu γ G (P604.band (kk γ M w)) ^ (-b))) ∂halfLat ∂twoLaw :=
        lintegral_prod_le _
    _ ≤ ∫⁻ w : Two, Up (2 * r) (dr γ) w.2 * ((1 + CP) + (1 + CL)) ∂twoLaw := by
        refine lintegral_mono fun w => ?_
        have m1 : AEMeasurable (fun G => 1 + perim γ G ^ a) halfLat := aemeasurable_const.add (hW.pow_const a)
        have m2 : Measurable fun G => nu γ G (P604.band (kk γ M w)) ^ (-b) := (measurable_nu γ (measurableSet_band _)).pow_const _
        have m3 : AEMeasurable (fun G => (1 + perim γ G ^ a) + (1 + nu γ G (P604.band (kk γ M w)) ^ (-b))) halfLat :=
          m1.add (aemeasurable_const.add m2.aemeasurable)
        simp only
        rw [lintegral_const_mul'' _ m3, lintegral_add_left' m1, lintegral_add_left' aemeasurable_const, lintegral_add_left' aemeasurable_const,
          lintegral_one, measure_univ]
        refine mul_le_mul_right (add_le_add (add_le_add le_rfl hCP) (add_le_add le_rfl (hCL _ ?_))) _
        unfold kk; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) ⌊endT (dr γ) w M⌋₊]
    _ = (∫⁻ w : Two, Up (2 * r) (dr γ) w.2 ∂twoLaw) * ((1 + CP) + (1 + CL)) := lintegral_mul_const _ mU
    _ ≤ _ := mul_le_mul_left (((measurePreserving_snd (μ := S01.vectorWiener) (ν := S01.vectorWiener)).lintegral_comp
        (measurable_Up _ _)).le.trans hCU) _

/-- **The lower tail**, uniformly in the height. -/
theorem lower (hP : Perimeter) (hA : AreaLow) {l : ℝ} (hl : 0 < l) : ∃ q C : ℝ, 0 < q ∧ 0 < C ∧ ∀ᶠ γ in 𝓝[<] (2 : ℝ), ∀ M V : ℝ, 0 < M → 0 < V →
    sect γ {x | S49.mass γ (below γ l (x.1, x.2, M)) ≤ ENNReal.ofReal V} ≤ ENNReal.ofReal (C * V ^ q * Real.exp (-(q * γ * M))) := by
  have hP' := hP
  obtain ⟨-, -, a, ha, CP, hCP, hPm⟩ := hP'
  obtain ⟨b, hb, CL, hCL, hLm⟩ := hA
  set r : ℝ := min (a / 8) (b / 2) with hrd
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hr1 : r ≤ a / 8 := min_le_left _ _
  have hr2 : r ≤ b / 2 := min_le_right _ _
  obtain ⟨CU, hCU, hUm⟩ := Up_mean (c := 2 * r) (by positivity)
  set K : ℝ≥0∞ := CU * ((1 + CP) + (1 + CL)) with hK
  have hKt : K < ⊤ := ENNReal.mul_lt_top hCU (ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCP⟩,
    ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, hCL⟩⟩)
  have hl2 : 0 < l ^ (2 * r) := Real.rpow_pos_of_pos hl _
  refine ⟨r, (K.toReal + 1) / l ^ (2 * r), hr, by positivity, ?_⟩
  filter_upwards [ev_sub, ev_dr, hPm, hLm, pw_tendsto.eventually_lt_const (show (0 : ℝ) < a / 4 by positivity)] with γ hγ hd hPm' hLm' hpw
  intro M V _ hV
  have hW := (hP.1 γ (Or.inl hγ)).1
  have hUt : ∀ᵐ x ∂base, Up (2 * r) (dr γ) x.1.2 < ⊤ := by
    have h1 : ∀ᵐ v ∂S01.vectorWiener, Up (2 * r) (dr γ) v < ⊤ :=
      ae_lt_top (measurable_Up _ _) ((hUm _ hd).trans_lt hCU).ne
    have h2 : ∀ᵐ w ∂twoLaw, Up (2 * r) (dr γ) w.2 < ⊤ := Measure.quasiMeasurePreserving_snd.ae h1
    exact Measure.quasiMeasurePreserving_fst.ae h2
  set B : ℝ := V ^ (-r) * l ^ (2 * r) * Real.exp (r * γ * M) with hB
  have hB0 : 0 < B := mul_pos (mul_pos (Real.rpow_pos_of_pos hV _) hl2) (Real.exp_pos _)
  calc sect γ {x | S49.mass γ (below γ l (x.1, x.2, M)) ≤ ENNReal.ofReal V}
      ≤ sect γ {x | ENNReal.ofReal B ≤ LL r γ M x} := by
        refine measure_mono_ae ((sect_ac hW).ae_le ?_)
        filter_upwards [ae_base hP hγ, hUt] with x hx hU hxS
        exact le_LL hγ hl hr hV hx.1 hx.2.1 hx.2.2.1 hU hxS
    _ ≤ (∫⁻ x, LL r γ M x ∂sect γ) / ENNReal.ofReal B :=
        meas_ge_le_lintegral_div ((aemeas_LL hW r M).mono_ac (sect_ac hW)) (ENNReal.ofReal_pos.2 hB0).ne' ENNReal.ofReal_ne_top
    _ ≤ K / ENNReal.ofReal B := by
        refine ENNReal.div_le_div_right ?_ _
        exact LL_mean hP hγ hr (by linarith) (by linarith) hPm' hLm' (hUm _ hd) M
    _ ≤ ENNReal.ofReal ((K.toReal + 1) / B) := by
        rw [ENNReal.ofReal_div_of_pos hB0]
        refine ENNReal.div_le_div_right ?_ _
        exact (ENNReal.ofReal_toReal hKt.ne).symm.le.trans (ENNReal.ofReal_le_ofReal (by linarith))
    _ = _ := by
        congr 1
        rw [hB, Real.rpow_neg hV.le, Real.exp_neg]
        have := (Real.rpow_pos_of_pos hV r).ne'
        have := (Real.exp_pos (r * γ * M)).ne'
        field_simp

end CriticalFK.P848
