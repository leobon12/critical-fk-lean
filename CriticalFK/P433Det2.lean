import CriticalFK.P433Det

/-! P433, part T2: the test at the tag. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.S04 (StripNoise)
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

/-- A field with a tag which is close to the bead `κ`, seen at the scale `e^{-L}` from the tag. -/
structure Cl (η L R s : ℝ) (k κ : HField) (w : ℂ → ℝ) : Prop where
  tg : Tg η k
  R0 : 0 < R
  RL : R ≤ Real.exp L
  cw : ContinuousOn w (points (WL L) ∪ onLine (JL L))
  z : zoomFld η L k = restrictField (WL L) κ + regular (WL L) w
  s0 : 0 ≤ s
  bd : ∀ z : ℂ, 0 ≤ z.im → ‖z‖ < R → |w z| ≤ s

variable {η d m L R s : ℕ → ℝ} {m₀ : ℝ} {ω : StripNoise} {k : ℕ → HField} {w : ℕ → ℂ → ℝ}

theorem exp_one {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) : Tendsto (fun n => ENNReal.ofReal (Real.exp (s n))) atTop (𝓝 1) := by
  have := (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp hs)
  simpa [Function.comp_def] using this

/-- The masses of a convergent sequence outside large balls. -/
theorem tail_zero {X : Type} [NormedAddCommGroup X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {M : ℕ → FiniteMeasure X} {M₀ : FiniteMeasure X}
    (h : Tendsto M atTop (𝓝 M₀)) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) : Tendsto (fun n => (M n : Measure X) {x | R n ≤ ‖x‖}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have h1 : Tendsto (fun j : ℕ => (M₀ : Measure X) {x | (j : ℝ) ≤ ‖x‖}) atTop (𝓝 0) := by
    have h2 := tendsto_measure_iInter_atTop (μ := (M₀ : Measure X)) (s := fun j : ℕ => {x : X | (j : ℝ) ≤ ‖x‖})
      (fun j => (isClosed_le continuous_const continuous_norm).measurableSet.nullMeasurableSet)
      (fun i j hij x hx => le_trans (Nat.cast_le.2 hij : (i : ℝ) ≤ j) hx) ⟨0, measure_ne_top _ _⟩
    have h3 : (⋂ j : ℕ, {x : X | (j : ℝ) ≤ ‖x‖}) = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨j, hj⟩ := exists_nat_gt ‖x‖
      exact absurd (mem_iInter.1 hx j) (not_le.2 hj)
    rwa [h3, measure_empty] at h2
  obtain ⟨j, hj⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  have h4 := eventually_lt_of_limsup_lt (lt_of_le_of_lt (FiniteMeasure.limsup_measure_closed_le_of_tendsto h
    (isClosed_le continuous_const continuous_norm : IsClosed {x : X | (j : ℝ) ≤ ‖x‖})) hj)
  filter_upwards [h4, hR.eventually_ge_atTop (j : ℝ)] with n hn hn2
  exact (measure_mono fun x hx => hn2.trans hx).trans hn.le

theorem zl_lt {η L : ℝ} {k : HField} (h : ln η k univ < ⊤) : zL η L k univ < ⊤ := by
  rwa [zL, Measure.map_apply (meas_zl L) .univ, preimage_univ]
theorem za_lt {η L : ℝ} {k : HField} (h : ar η k univ < ⊤) : zA η L k univ < ⊤ := by
  rwa [zA, Measure.map_apply (meas_za L) .univ, preimage_univ]

theorem za_off {η L : ℝ} (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} : zA η L k {z | z.im ≤ 0} = 0 := by
  have h : ar η k {z | z.im ≤ 0} = 0 := by
    unfold ar
    rw [Measure.map_apply Complex.measurable_exp (measurableSet_le Complex.measurable_im measurable_const)]
    exact measure_mono_null (t := (points quantumStrip)ᶜ) (fun z hz hz' => absurd (im_exp hz') (not_lt.2 hz)) (P98.area_off η _ hη.2.le)
  rw [zA, Measure.map_apply (meas_za L) (measurableSet_le Complex.measurable_im measurable_const)]
  refine measure_mono_null (fun z hz => ?_) h
  have hz : ((z - (Real.exp 1 : ℝ)) / (Real.exp (-L) : ℝ)).im ≤ 0 := hz
  rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero] at hz
  exact (div_nonpos_iff.1 hz).elim (fun h => absurd h.2 (not_le.2 (Real.exp_pos _))) fun h => h.1

theorem ar_off {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 2) {k : HField} : ar η k {z | z.im ≤ 0} = 0 := by
  unfold ar
  rw [Measure.map_apply Complex.measurable_exp (measurableSet_le Complex.measurable_im measurable_const)]
  exact measure_mono_null (t := (points quantumStrip)ᶜ) (fun z hz hz' => absurd (im_exp hz') (not_lt.2 hz)) (P98.area_off η _ hη.2.le)

/-- **The test at the tag converges.** -/
theorem Bd.tag (B : Bd η d m m₀ ω) (hχ : Continuous χ) (hG : Continuous G) (fχ : ∀ p, χ p ≠ ⊤) (fG : ∀ y, G y ≠ ⊤)
    (C : ∀ n, Cl (η n) (L n) (R n) (s n) (k n) (kp η d m ω n) (w n)) (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop (𝓝 0))
    (t1 : Tendsto (fun n => zL (η n) (L n) (k n) {x | R n ≤ ‖x‖}) atTop (𝓝 0)) (t2 : Tendsto (fun n => zA (η n) (L n) (k n) {x | R n ≤ ‖x‖}) atTop (𝓝 0)) :
    Tendsto (fun n => thE χ G (η n) (k n)) atTop (𝓝 (Ob χ G m₀ ω)) := by
  obtain ⟨c1, c2, c3⟩ := B.tend
  have g : ∀ n, Sk03.EdgeGood (η n) {0}ᶜ (kp η d m ω n) ∧ Sk03.AreaGood (η n) (kp η d m ω n) := fun n =>
    ⟨edge_good_shift (B.pos n) (B.good n).1 _, area_good_shift (B.pos n) (B.good n).2 _⟩
  have hl' := fun n => zl_lt (L := L n) ((C n).tg.fi.lt (B.pos n))
  have ha' := fun n => za_lt (L := L n) ((C n).tg.fi.arlt (B.pos n))
  have hd := B.dif
  have nz : ∀ {η : ℝ} (κ : HField) (B : Set ℝ), ln η κ (B \ {0}) = ln η κ B := fun κ B => measure_sdiff_null (P285.lenM_zero _ κ)
  -- lengths
  have l1 : Tendsto (fun n => fv (zL (η n) (L n) (k n))) atTop (𝓝 (Lm m₀ ω)) := by
    have hz : ∀ n (B' : Set ℝ), B' ⊆ {x | ‖x‖ < R n} → MeasurableSet B' → _ := fun n B' hB hm =>
      zl_sand (B.pos n) (C n).tg.edge (g n).1 (C n).cw (C n).z (B := B' \ {0})
        (fun x hx => ⟨hx.2, (show |x| < R n from hB hx.1).trans_le (C n).RL⟩) (hm.diff (measurableSet_singleton 0)) (s := s n)
        (fun x hx => (C n).bd _ (Complex.ofReal_im x).ge (by rw [Complex.norm_real]; exact hB hx.1))
    have z0 : ∀ n (B' : Set ℝ), zL (η n) (L n) (k n) (B' \ {0}) = zL (η n) (L n) (k n) B' := fun n B' => by
      refine measure_sdiff_null ?_
      rw [zL_apply _ _ _ (measurableSet_singleton 0), image_singleton]
      exact ((C n).tg.fi.dif (B.pos n)).atom _
    refine weak_near (U := fun n => {x | ‖x‖ < R n}) c1 (fun n => measurableSet_lt measurable_norm measurable_const)
      (exp_one hs) (fun n B' hB hm => ?_) (fun n B' hB hm => ?_) ?_ ?_
    · have h := (hz n B' hB hm).1
      rwa [nz, z0, ← fv_coe (hl' n), ← fv_coe (B.lt n).1] at h
    · have h := (hz n B' hB hm).2
      rwa [nz, z0, ← fv_coe (hl' n), ← fv_coe (B.lt n).1] at h
    · refine t1.congr fun n => ?_
      rw [fv_coe (hl' n)]; congr 1; ext x; simp
    · refine (tail_zero c1 hR).congr fun n => ?_
      congr 1; ext x; simp
  -- areas
  have l2 : Tendsto (fun n => fv (zA (η n) (L n) (k n))) atTop (𝓝 (Am m₀ ω)) := by
    have mU : MeasurableSet {z : ℂ | z.im ≤ 0} := measurableSet_le Complex.measurable_im measurable_const
    have hz : ∀ n (B' : Set ℂ), B' ⊆ {x | ‖x‖ < R n} → MeasurableSet B' → _ := fun n B' hB hm =>
      za_sand (B.pos n) (C n).tg.area (g n).2 ((C n).cw.mono subset_union_left) (C n).z (B := B' \ {z | z.im ≤ 0})
        (fun x hx => S11ZA.mem_ballWin.2 ⟨lt_of_lt_of_le (hB hx.1) (C n).RL, (not_le.1 hx.2 : 0 < x.im)⟩) (hm.diff mU) (s := s n)
        (fun x hx => (C n).bd _ (not_le.1 hx.2).le (hB hx.1))
    refine weak_near (U := fun n => {x | ‖x‖ < R n}) c2 (fun n => measurableSet_lt measurable_norm measurable_const)
      (exp_one (by simpa using hs.const_mul 2)) (fun n B' hB hm => ?_) (fun n B' hB hm => ?_) ?_ ?_
    · have h := (hz n B' hB hm).1
      rwa [measure_sdiff_null (za_off (B.pos n)), measure_sdiff_null (ar_off (B.pos n)), ← fv_coe (ha' n), ← fv_coe (B.lt n).2] at h
    · have h := (hz n B' hB hm).2
      rwa [measure_sdiff_null (za_off (B.pos n)), measure_sdiff_null (ar_off (B.pos n)), ← fv_coe (ha' n), ← fv_coe (B.lt n).2] at h
    · refine t2.congr fun n => ?_
      rw [fv_coe (ha' n)]; congr 1; ext x; simp
    · refine (tail_zero c2 hR).congr fun n => ?_
      congr 1; ext x; simp
  -- fields
  have l3 : P99.Conv (fun n => chg (η n) hWin (affChart (Real.exp (-L n)) (Real.exp 1)) (k n)) (shift (hl 0 2 ω) m₀) := fun φ => by
    obtain ⟨ρ, hρ⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
    have hb : Tendsto (fun n => s n * ∫ z, |φ z|) atTop (𝓝 0) := by simpa using hs.mul_const (∫ z, |φ z|)
    have h1 : Tendsto (fun n => chg (η n) hWin (affChart (Real.exp (-L n)) (Real.exp 1)) (k n) φ - kp η d m ω n φ) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hR.eventually_gt_atTop ρ] with n hn
      have hW : tsupport φ ⊆ points (WL (L n)) := fun z hz =>
        S11ZA.mem_ballWin.2 ⟨((hρ z hz).trans_lt hn).trans_le (C n).RL, φ.tsupport_subset hz⟩
      obtain ⟨ψ, h2, h3⟩ := rest_test (WL_le (L n)) φ hW
      have e : chg (η n) hWin (affChart (Real.exp (-L n)) (Real.exp 1)) (k n) φ - kp η d m ω n φ = ∫ z, w n z * φ z := by
        have h4 : chg (η n) hWin (affChart (Real.exp (-L n)) (Real.exp 1)) (k n) φ = zoomFld (η n) (L n) (k n) ψ := h3 _
        rw [h4, h3 (kp η d m ω n), (C n).z, S03S2.add_app, S03S2.reg_apply (S03S2.loc_cont ((C n).cw.mono subset_union_left))]
        simp only [h2]; ring
      rw [e, ← integral_const_mul]
      have iφ : Integrable (φ : ℂ → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
      refine norm_integral_le_of_norm_le (iφ.abs.const_mul _) (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hz : z ∈ tsupport φ
      · exact mul_le_mul_of_nonneg_right ((C n).bd z (le_of_lt (φ.tsupport_subset hz)) ((hρ z hz).trans_lt hn)) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hz]; simp
    simpa using h1.add (c3 φ)
  -- the values
  have m1 := fun n => fv_coe (hl' n)
  have e1 : ∀ n, zL (η n) (L n) (k n) (Ioi 0) = ln (η n) (k n) (Ioi (Real.exp 1)) := fun n => by
    rw [zL, Measure.map_apply (meas_zl _) measurableSet_Ioi]
    congr 1; ext t
    show 0 < (t - Real.exp 1) / Real.exp (-L n) ↔ _
    rw [div_pos_iff_of_pos_right (Real.exp_pos _), sub_pos]; rfl
  have e2 : ∀ n, zL (η n) (L n) (k n) (Iio 0) ≤ ln (η n) (k n) (Ioo 0 (Real.exp 1)) + zL (η n) (L n) (k n) {x | R n ≤ ‖x‖} := fun n => by
    rw [zL, Measure.map_apply (meas_zl _) measurableSet_Iio, Measure.map_apply (meas_zl _) (measurableSet_le measurable_const measurable_norm)]
    refine (measure_mono fun t ht => ?_).trans ((measure_union_le (Ioo 0 (Real.exp 1) ∪ {0}) _).trans (add_le_add ((measure_union_le _ _).trans ?_) le_rfl))
    · have ht : (t - Real.exp 1) / Real.exp (-L n) < 0 := ht
      have ht' : t < Real.exp 1 := by
        rcases div_neg_iff.1 ht with h | h
        · exact absurd h.2 (not_lt.2 (Real.exp_pos _).le)
        · linarith [h.1]
      rcases lt_trichotomy 0 t with h | h | h
      · exact Or.inl (Or.inl ⟨h, ht'⟩)
      · exact Or.inl (Or.inr h.symm)
      · refine Or.inr (show R n ≤ ‖(t - Real.exp 1) / Real.exp (-L n)‖ from ?_)
        refine (C n).RL.trans ?_
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos (-L n)), abs_of_neg (by linarith), Real.exp_neg, div_inv_eq_mul]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)])
    · rw [show ln (η n) (k n) {0} = 0 from P285.lenM_zero _ _, add_zero]
  have e3 : ∀ n, ln (η n) (k n) (Ioo 0 (Real.exp 1)) ≤ zL (η n) (L n) (k n) (Iio 0) := fun n => by
    rw [zL, Measure.map_apply (meas_zl _) measurableSet_Iio]
    exact measure_mono fun t ht => div_neg_of_neg_of_pos (sub_neg.2 ht.2) (Real.exp_pos _)
  have s1 := tendsto_set hd.atom l1 (fr_iio 0)
  have s2 := tendsto_set hd.atom l1 (fr_ioi 0)
  simp only [m1, e1] at s1 s2
  have s3 : Tendsto (fun n => ln (η n) (k n) (Ioo 0 (Real.exp 1))) atTop (𝓝 ((Lm m₀ ω : Measure ℝ) (Iio 0))) := by
    have h1 : Tendsto (fun n => zL (η n) (L n) (k n) (Iio 0) - zL (η n) (L n) (k n) {x | R n ≤ ‖x‖}) atTop (𝓝 ((Lm m₀ ω : Measure ℝ) (Iio 0) - 0)) :=
      ENNReal.Tendsto.sub s1 t1 (Or.inl (measure_ne_top _ _))
    rw [tsub_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 s1 (fun n => tsub_le_iff_right.2 (e2 n)) e3
  have e4 : ∀ n, Sta (η n) (Real.exp 1) (k n) =
      GeoC (η n) 0 (chg (η n) hWin (affChart (Real.exp (-L n)) (Real.exp 1)) (k n)) (fv (zL (η n) (L n) (k n))) (fv (zA (η n) (L n) (k n))) := fun n => by
    have hL : Dif (fv (ln (η n) (k n)) : Measure ℝ) := by rw [fv_coe ((C n).tg.fi.lt (B.pos n))]; exact (C n).tg.fi.dif (B.pos n)
    unfold Sta
    rw [GeoC_aff (Real.exp_pos (-L n)) (k n) hL, fv_map (meas_zl (L n)), fv_map (meas_za (L n))]
    rfl
  refine (val_conv hχ hG fχ fG s3 s2 (measure_ne_top _ _) (measure_ne_top _ _) (tendsto_geoC B.two two_ne_zero tendsto_const_nhds l3 hd l1 l2)).congr fun n => ?_
  unfold thE P433.obs
  rw [e4]

end CriticalFK.P433
