import CriticalFK.P35LimitRight
import CriticalFK.P35LimitLeftB
import CriticalFK.P35Ext
import CriticalFK.P35Markov

/-! P35: **the exact identity without drift.** With Lebesgue measure for the height and the position of the maximum, the
path which is below `B` is, seen from a fixed time, a pair of independent three-dimensional radial paths below `B` from
the same height, with the weight `y² dy`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7 MoT.Pf.S01_E2

/-- The two halves from the distance `y` to the barrier, variance two. -/
def basePair (q : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath))) : HalfPath × HalfPath :=
  (√2 • fullPath (axis (q.1 / √2)) q.2.1, √2 • fullPath (axis (q.1 / √2)) q.2.2)

theorem measurable_axis : Measurable axis := measurable_pi_iff.2 fun i => by
  unfold axis; split_ifs
  · exact measurable_id
  · exact measurable_const

theorem measurable_smulPath (c : ℝ) : Measurable fun w : HalfPath => c • w :=
  ContinuousMap.measurable_iff_eval.2 fun t => (measurable_eval t).const_mul c

theorem measurable_baseSide {α : Type*} [MeasurableSpace α] {f : α → ℝ} {g : α → Fin 3 → HalfPath} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun a => √2 • fullPath (axis (f a / √2)) (g a) := by
  have h1 := axis_measurable.comp (hf.div_const √2)
  have h2 := measurable_fullPath_comp h1 hg
  have h3 := (measurable_smulPath √2).comp h2
  exact h3

theorem measurable_basePair : Measurable basePair := by
  have h0 : Measurable fun q : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => q.1 := measurable_fst
  have h1 : Measurable fun q : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => q.2.1 := measurable_snd.fst
  have h1' : Measurable fun q : ℝ × ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) => q.2.2 := measurable_snd.snd
  have h2 := measurable_baseSide h0 h1
  have h3 := measurable_baseSide h0 h1'
  exact h2.prodMk h3

/-- The law seen from the maximum: Lebesgue height below `B`, Lebesgue position. -/
def peakM (B : ℝ) : Measure C(ℝ, ℝ) :=
  (((volume.restrict (Iio B)).prod (volume : Measure ℝ)).prod twoSided).map fun q => shiftC q.1.2 (pth 0 (q.2, q.1.1))

/-- The law seen from the time zero. -/
def baseM (B : ℝ) : Measure C(ℝ, ℝ) :=
  (((volume.restrict (Ioi (0 : ℝ))).withDensity fun y => ENNReal.ofReal y * ENNReal.ofReal y).prod (V3.prod V3)).map
    fun q => depth B (basePair q)

theorem lintegral_peakM (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} (hG : Measurable fun X => (G X : ℝ≥0∞)) :
    ∫⁻ X, G X ∂peakM B = ∫⁻ p, peakInt G 0 p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) := by
  rw [peakM, lintegral_map hG (measurable_peakArg 0)]
  exact lintegral_prod (fun q : (ℝ × ℝ) × TwoSided => (G (shiftC q.1.2 (pth 0 (q.2, q.1.1))) : ℝ≥0∞))
    (hG.comp (measurable_peakArg 0)).aemeasurable

theorem measurable_sdens (S : ℝ≥0) : Measurable fun p : ℝ × HalfPath => side0 p.1 S p.2 := by
  have h : Measurable fun x : HalfPath => (alive S).indicator (fun x : HalfPath => ENNReal.ofReal (x S)) x :=
    ((measurable_eval S).ennreal_ofReal).indicator (measurableSet_alive S)
  exact h.comp (measurable_lin 2 0)

/-- One side: the weight of the driftless path is `y` times the density of the radial path. -/
theorem lintegral_side0 {y : ℝ} (hy : 0 < y) (S : ℝ≥0)
    (hl : ∀ᵐ w ∂MoT.wiener, (∃ ε > 0, ∀ t ≤ S, ε ≤ y + √2 * w t) ∨ ∃ t ≤ S, y + √2 * w t < 0)
    {H : HalfPath → ℝ≥0∞} (hH : Measurable H) (hloc : ∀ x, H (stopPath S x) = H x) :
    ∫⁻ w, side0 y S w * H (lin 2 0 y w) ∂MoT.wiener =
      ENNReal.ofReal y * ∫⁻ w, H (√2 • fullPath (axis (y / √2)) w) ∂V3 := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hr : 0 < y / √2 := div_pos hy h2
  have hyr : √2 * (y / √2) = y := mul_div_cancel₀ y h2.ne'
  have hG : Measurable fun x : HalfPath => H (√2 • x) := hH.comp (measurable_smulPath _)
  have h := lintegral_stop_fullPath (axis_ne hr) S hG
  rw [nrm_axis hr.le] at h
  have e1 (w : Fin 3 → HalfPath) : H (√2 • stopPath S (fullPath (axis (y / √2)) w)) = H (√2 • fullPath (axis (y / √2)) w) := by
    rw [← hloc (√2 • fullPath (axis (y / √2)) w)]; rfl
  have e2 (w : HalfPath) : H (√2 • stopPath S (lin 1 0 (y / √2) w)) = H (lin 2 0 y w) := by
    rw [← hloc (lin 2 0 y w)]
    congr 1
    ext t
    change √2 * (y / √2 + √1 * w (min t S) + 0 * _) = y + √2 * w (min t S) + 0 * _
    rw [Real.sqrt_one, mul_add, mul_add, hyr]; ring
  simp only [e1, e2] at h
  have hm : Measurable fun w : HalfPath => MoT.Pf.S17_N17W.dens (y / √2) S w * H (lin 2 0 y w) :=
    (MoT.Pf.S17_N17W.meas_dens _ _).mul (hH.comp (measurable_lin_right 2 0 y))
  rw [h, ← lintegral_const_mul _ hm]
  refine lintegral_congr_ae ?_
  filter_upwards [hl] with w hw
  rw [← mul_assoc]
  congr 1
  have hx (t : ℝ≥0) : lin 2 0 y w t = √2 * (y / √2 + w t) := by
    rw [mul_add, hyr, lin_apply]; ring
  have hx' (t : ℝ≥0) : y + √2 * w t = √2 * (y / √2 + w t) := by rw [mul_add, hyr]
  rcases hw with ⟨ε, hε, hw⟩ | ⟨t, ht, hw⟩
  · have hp : ∀ t ≤ S, 0 < y / √2 + w t := fun t ht => by
      have h3 := hε.trans_le (hw t ht)
      rw [hx'] at h3
      exact (mul_pos_iff_of_pos_left h2).1 h3
    have d1 : side0 y S w = ENNReal.ofReal (√2 * (y / √2 + w S)) := by
      unfold side0
      rw [indicator_of_mem (show lin 2 0 y w ∈ alive S from fun t ht => by rw [hx]; exact mul_pos h2 (hp t ht)), hx]
    have d2 : MoT.Pf.S17_N17W.dens (y / √2) S w = ENNReal.ofReal ((y / √2 + w S) / (y / √2)) := if_pos fun t ht => (hp t ht).le
    rw [d1, d2, ← ENNReal.ofReal_mul hy.le]
    congr 1
    field_simp
  · have hn : y / √2 + w t < 0 := by
      rw [hx'] at hw
      by_contra h3
      exact absurd hw (not_lt.2 (mul_nonneg h2.le (not_lt.1 h3)))
    have d1 : side0 y S w = 0 := indicator_of_notMem (fun h => by
      have := h t ht; rw [hx] at this; exact absurd (mul_neg_of_pos_of_neg h2 hn) (not_lt.2 this.le)) _
    have d2 : MoT.Pf.S17_N17W.dens (y / √2) S w = 0 := if_neg fun h => absurd (h t ht) (not_le.2 hn)
    rw [d1, d2, mul_zero]

theorem ae_level_wiener (S : ℝ≥0) : ∀ᵐ y : ℝ, ∀ᵐ w ∂MoT.wiener,
    (∃ ε > 0, ∀ t ≤ S, ε ≤ y + √2 * w t) ∨ ∃ t ≤ S, y + √2 * w t < 0 := by
  exact Measure.ae_ae_of_ae_prod (ae_level_prod S MoT.wiener id measurable_id)

theorem lintegral_baseM (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) :
    ∫⁻ q, windowInt0 G S B q ∂((volume : Measure ℝ).prod W2) = ∫⁻ X, G X ∂baseM B := by
  have hD : Measurable fun q => depth B (basePair q) := (measurable_depth B).comp measurable_basePair
  have hG2 : Measurable fun q => (G (depth B (basePair q)) : ℝ≥0∞) := hG.meas.comp hD
  have hl2 (y : ℝ) : Measurable fun z : HalfPath × HalfPath => (lin 2 0 y z.1, lin 2 0 y z.2) :=
    ((measurable_lin_right 2 0 y).comp measurable_fst).prodMk ((measurable_lin_right 2 0 y).comp measurable_snd)
  have hW : Measurable fun q : ℝ × (HalfPath × HalfPath) => windowInt0 G S B q := by
    have hl : Measurable fun q : ℝ × (HalfPath × HalfPath) => (lin 2 0 q.1 q.2.1, lin 2 0 q.1 q.2.2) :=
      ((measurable_lin 2 0).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
        ((measurable_lin 2 0).comp (measurable_fst.prodMk measurable_snd.snd))
    exact (((measurable_sdens S).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_sdens S).comp (measurable_fst.prodMk measurable_snd.snd))).mul (hG.meas.comp ((measurable_depth B).comp hl))
  have hw : Measurable fun y : ℝ => ENNReal.ofReal y * ENNReal.ofReal y :=
    ENNReal.measurable_ofReal.mul ENNReal.measurable_ofReal
  rw [lintegral_prod _ hW.aemeasurable, baseM, lintegral_map hG.meas hD, lintegral_prod _ hG2.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hG2.lintegral_prod_right', ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_level_wiener S] with y hy
  by_cases h0 : 0 < y
  · rw [indicator_of_mem (show y ∈ Ioi 0 from h0)]
    simp only [Pi.mul_apply]
    -- the function of the two halves
    let H : HalfPath × HalfPath → ℝ≥0∞ := fun z => (G (depth B z) : ℝ≥0∞)
    have hH : Measurable H := hG.meas.comp (measurable_depth B)
    have hloc : ∀ z : HalfPath × HalfPath, H (stopPath S z.1, stopPath S z.2) = H z := fun z => by
      simp only [H]
      congr 1
      exact hG.loc _ _ fun x hx => depth_stop B z hx
    have hstop (x : HalfPath) : stopPath S (stopPath S x) = stopPath S x := by
      ext t; change x (min (min t S) S) = x (min t S); rw [min_eq_left (min_le_right t S)]
    have hs : Measurable (side0 y S) := (measurable_sdens S).comp measurable_prodMk_left
    have s1 : ∫⁻ z, windowInt0 G S B (y, z) ∂W2 =
        ∫⁻ w, side0 y S w * ∫⁻ w', side0 y S w' * H (lin 2 0 y w, lin 2 0 y w') ∂MoT.wiener ∂MoT.wiener := by
      have hWy : Measurable fun z : HalfPath × HalfPath => windowInt0 G S B (y, z) := hW.comp measurable_prodMk_left
      rw [W2, lintegral_prod _ hWy.aemeasurable]
      refine lintegral_congr fun w => ?_
      have hm : Measurable fun w' => side0 y S w' * H (lin 2 0 y w, lin 2 0 y w') :=
        hs.mul (hH.comp (measurable_const.prodMk (measurable_lin_right 2 0 y)))
      rw [← lintegral_const_mul _ hm]
      exact lintegral_congr fun w' => mul_assoc _ _ _
    have s2 : ∀ x : HalfPath, ∫⁻ w', side0 y S w' * H (x, lin 2 0 y w') ∂MoT.wiener =
        ENNReal.ofReal y * ∫⁻ w', H (x, √2 • fullPath (axis (y / √2)) w') ∂V3 := fun x =>
      lintegral_side0 h0 S hy (hH.comp measurable_prodMk_left) fun z => by
        change H (x, stopPath S z) = H (x, z)
        rw [← hloc (x, stopPath S z), ← hloc (x, z)]
        simp only [hstop]
    have hf : Measurable fun w : Fin 3 → HalfPath => √2 • fullPath (axis (y / √2)) w :=
      (measurable_smulPath _).comp (measurable_fullPath _)
    have hK : Measurable fun x : HalfPath => ∫⁻ w', H (x, √2 • fullPath (axis (y / √2)) w') ∂V3 :=
      Measurable.lintegral_prod_right' (f := fun p : HalfPath × (Fin 3 → HalfPath) => H (p.1, √2 • fullPath (axis (y / √2)) p.2))
        (hH.comp (measurable_fst.prodMk (hf.comp measurable_snd)))
    have s3 := lintegral_side0 h0 S hy hK fun z => by
      refine lintegral_congr fun w' => ?_
      rw [← hloc (stopPath S z, _), ← hloc (z, _)]
      simp only [hstop]
    rw [s1]
    simp only [s2]
    have s4 : ∫⁻ w, side0 y S w * (ENNReal.ofReal y * ∫⁻ w', H (lin 2 0 y w, √2 • fullPath (axis (y / √2)) w') ∂V3) ∂MoT.wiener =
        ENNReal.ofReal y * ∫⁻ w, side0 y S w * ∫⁻ w', H (lin 2 0 y w, √2 • fullPath (axis (y / √2)) w') ∂V3 ∂MoT.wiener := by
      have hK2 : Measurable fun w : HalfPath => side0 y S w * ∫⁻ w', H (lin 2 0 y w, √2 • fullPath (axis (y / √2)) w') ∂V3 :=
        hs.mul (hK.comp (measurable_lin_right 2 0 y))
      rw [← lintegral_const_mul _ hK2]
      exact lintegral_congr fun w => by ring
    rw [s4, s3, ← mul_assoc]
    congr 1
    have hG3 : Measurable fun z : (Fin 3 → HalfPath) × (Fin 3 → HalfPath) => (G (depth B (basePair (y, z))) : ℝ≥0∞) :=
      hG2.comp measurable_prodMk_left
    exact (lintegral_prod _ hG3.aemeasurable).symm
  · rw [indicator_of_notMem (show y ∉ Ioi 0 from h0)]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [W2_zero] with z hz
    have : side0 y S z.1 = 0 := indicator_of_notMem (fun h => h0 (by
      have := h 0 zero_le
      rw [lin_apply, hz.1] at this
      simpa using this)) _
    simp only [windowInt0, this, zero_mul]

theorem peakM_finite (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) :
    ∫⁻ X, G X ∂peakM B ≠ ∞ := by
  rw [lintegral_peakM B hG.meas]
  have hr : 0 ≤ |B| + |L| := by positivity
  have h1 : ∀ᵐ p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)), p.1 < B :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Iio)
  have h2 : ∀ᵐ p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)), p.2 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0)
  have h3 : ∫⁻ p, peakInt G 0 p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) ≤
      ∫⁻ p, (Icc (-L) B).indicator 1 p.1 * (C * timeBound (|B| + |L|) p.2) ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [h1, h2] with p hp1 hp2 using peakInt_le 0 hG hp1 hp2
  refine ne_top_of_le_ne_top ?_ h3
  rw [lintegral_prod_mul (measurable_one.indicator measurableSet_Icc).aemeasurable
    ((measurable_timeBound _).const_mul _).aemeasurable, lintegral_indicator_one measurableSet_Icc,
    lintegral_const_mul _ (measurable_timeBound _)]
  exact ENNReal.mul_ne_top ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top).ne
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (timeBound_int _ hr).ne)

/-- **The two descriptions are the same measure.** -/
theorem peakM_eq (B : ℝ) : peakM B = baseM B := by
  refine ext_of_test (fun G S L C hG => ?_) fun G S L C hG => peakM_finite B hG
  let e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < e n := fun n => by positivity
  have he1 : ∀ n, e n ≤ 1 := fun n => by
    simp only [e]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := limit_left B hG he he1 hl
  have h2 := limit_right B hG he he1 hl
  simp only [fun n => drift_identity (he n) B hG] at h1
  rw [lintegral_peakM B hG.meas, ← lintegral_baseM B hG]
  exact tendsto_nhds_unique h1 h2

end CriticalFK.P35
