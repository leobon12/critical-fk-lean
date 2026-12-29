import CriticalFK.P594Key

/-! P594: the law of the map with n edges with a hole at l, in terms of the map of random
size: areas above l are changed, and the density is read from the tree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P594
open I01

variable {c : FiniteChartCode}

section Point
variable {x : ℕ → PalmSample} {P : ℕ → ℝ} {T : S12.PrimaryInput} {N : ℕ → ℕ} {W : ℝ}

theorem size_tendsto (h : ∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a)
      atTop (𝓝 (T a))) (hle : ∀ a x, diskSize a x ≤ sphereSize x)
    (hW : Tendsto (fun j => pairAreaUnit (P j) * (sphereSize (x j) : ℝ)) atTop (𝓝 W))
    (a : S12.Address) :
    Tendsto (fun j => pairAreaUnit (P j) * (diskSize a (x j) : ℝ)) atTop
      (𝓝 (nodeArea (T a)).toReal) := by
  refine area_tendsto (a := a) (fun j => pairAreaUnit_nonneg _) (hle a) ?_ hW
  exact ((continuous_nodeArea.tendsto _).comp (h a)).congr fun j => finite_nodeArea _ _ _ _

theorem filled_tendsto (h : ∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a)
      atTop (𝓝 (T a))) (hle : ∀ a x, diskSize a x ≤ sphereSize x)
    (hW : Tendsto (fun j => pairAreaUnit (P j) * (sphereSize (x j) : ℝ)) atTop (𝓝 W))
    (hT : total T = W)
    (hN : Tendsto (fun j => pairAreaUnit (P j) * ((2 * N j : ℕ) : ℝ)) atTop (𝓝 1))
    (E : Finset S12.Address) (l : S12.Address) :
    Tendsto (fun j => filledNodes E (P j) l (2 * N j) (x j)) atTop (𝓝 (limFilled E l T)) := by
  refine tendsto_pi_nhds.2 fun e => ?_
  unfold filledNodes limFilled
  split_ifs with hl
  · have h1 := ((size_tendsto h hle hW e).add hN).sub hW
    rw [← hT] at h1
    have h2 := (ENNReal.tendsto_ofReal h1).prodMk_nhds (h e)
    refine ((continuous_setArea.tendsto _).comp h2).congr fun j => ?_
    simp only [Function.comp]
    congr 2
    ring
  · exact h e

theorem residual_tendsto (hR : S13.U7_4_reservoir)
    (h : ∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a)
      atTop (𝓝 (T a))) (hle : ∀ a x, diskSize a x ≤ sphereSize x)
    (hW : Tendsto (fun j => pairAreaUnit (P j) * (sphereSize (x j) : ℝ)) atTop (𝓝 W))
    (hT : total T = W)
    (hN : Tendsto (fun j => pairAreaUnit (P j) * ((2 * N j : ℕ) : ℝ)) atTop (𝓝 1))
    (hN' : Tendsto N atTop atTop) (hP : ∀ᶠ j in atTop, P j = S03.B (N j)) {l : S12.Address}
    {s : ℝ} (hs : 0 < s) (hp : Tendsto (fun j => (diskPerimeter l (x j) : ℝ) / P j) atTop (𝓝 s)) :
    Tendsto (fun j => residual (N j) l (x j)) atTop
      (𝓝 (S03.d s (1 - (total T - (nodeArea (T l)).toReal)))) := by
  refine reservoir_tendsto hR hN' (V := fun j => sphereSize (x j) - diskSize l (x j))
    (fun j => parity l (hle l _)) hs (hp.congr' ?_) ?_
  · filter_upwards [hP] with j hj
    rw [hj]
  · have h1 := (hW.sub (size_tendsto h hle hW l)).div hN one_ne_zero
    rw [div_one, ← hT] at h1
    refine h1.congr' ?_
    filter_upwards [hN.eventually_ne one_ne_zero] with j hj
    have hu : pairAreaUnit (P j) ≠ 0 := left_ne_zero_of_mul hj
    rw [Nat.cast_sub (hle l _), Pi.div_apply, ← mul_sub, mul_div_mul_left _ _ hu]
    push_cast
    rfl

end Point

/-- Product of a weight and a truncated mass: the mass only has to converge where the
limiting weight is positive. -/
theorem product_tendsto {w ρ : ℕ → ℝ} {w' ρ' K : ℝ} (hK : 0 ≤ K) (h0 : ∀ j, 0 ≤ w j)
    (hρ : ∀ j, 0 ≤ ρ j) (hw : Tendsto w atTop (𝓝 w'))
    (h : w' ≠ 0 → Tendsto ρ atTop (𝓝 ρ')) :
    Tendsto (fun j => w j * min K (ρ j)) atTop (𝓝 (w' * min K ρ')) := by
  by_cases hw' : w' = 0
  · subst hw'
    rw [zero_mul]
    refine squeeze_zero (fun j => mul_nonneg (h0 j) (le_min hK (hρ j)))
      (fun j => mul_le_mul_of_nonneg_left (min_le_left _ _) (h0 j)) ?_
    simpa using hw.mul_const K
  · exact hw.mul (tendsto_const_nhds.min (h hw'))

theorem limWeight_pos {E : Finset S12.Address} {m k : ℕ} (hm : 0 < m) {A : ℕ → Set PrimaryReading}
    {v : PrimaryReading} (h : firstWeight (limCut E m A v) k ≠ 0) :
    0 < perimOf (v.1.1 (addr k)) := by
  have h1 : limCut E m A v k ≠ 0 := left_ne_zero_of_mul h
  unfold limCut at h1
  split_ifs at h1 with ha
  · refine lt_of_lt_of_le ?_ (cutoff_ne hm h1).1
    have : (0 : ℝ) < m := by exact_mod_cast hm
    positivity
  · exact absurd rfl h1

/-- A subsequence along which the normalizing constants converge. -/
theorem constants (hz : SizeLimits) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (_h1 : ∀ j, pairLaw (unitScale (n j)) (sizeSet (n j)) ≠ ⊤) :
    ∃ (b : ℝ) (φ : ℕ → ℕ), 0 ≤ b ∧ StrictMono φ ∧
      (∀ᶠ j in atTop, pairLaw (unitScale (n j)) (sizeSet (n j)) ≠ 0) ∧
      Tendsto (fun j => (pairLaw (unitScale (n (φ j))) (sizeSet (n (φ j))))⁻¹.toReal /
        ((n (φ j) + 1 : ℕ) : ℝ)) atTop (𝓝 b) := by
  obtain ⟨⟨C, hC, hc⟩, -⟩ := hz
  have hc' := hn.eventually hc
  have h0 : ∀ᶠ j in atTop, pairLaw (unitScale (n j)) (sizeSet (n j)) ≠ 0 := by
    filter_upwards [hc'] with j hj h
    rw [show pairLaw (unitScale (n j)) {w | w.1 = n j} = 0 from h, mul_zero] at hj
    exact absurd hj (by simp)
  have hb : ∀ᶠ j in atTop, (pairLaw (unitScale (n j)) (sizeSet (n j)))⁻¹.toReal /
      ((n j + 1 : ℕ) : ℝ) ∈ Icc 0 C.toReal := by
    filter_upwards [hc'] with j hj
    refine ⟨by positivity, ?_⟩
    have h2 : (pairLaw (unitScale (n j)) (sizeSet (n j)))⁻¹ ≤ C * ((n j + 1 : ℕ) : ℝ≥0∞) := by
      rw [← one_div]
      exact ENNReal.div_le_of_le_mul hj
    rw [div_le_iff₀ (by positivity)]
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC (ENNReal.natCast_ne_top _)) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  obtain ⟨b, hbm, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨b, φ, hbm.1, hφ, h0, hl⟩

theorem lift_ae {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (bound : ℕ) {q : Ω → Prop}
    (h : ∀ᵐ ω ∂p.law, q ω) : ∀ᵐ z ∂limitChartMeasure p c bound, q z.1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)

theorem sphere_area {x : ℕ → PalmSample} {u : ℕ → ℝ} {W : ℝ}
    (h : Tendsto (fun j => u j * (2 * ((x j).1 + 1) : ℝ)) atTop (𝓝 W)) :
    Tendsto (fun j => u j * (sphereSize (x j) : ℝ)) atTop (𝓝 W) := by
  refine h.congr fun j => ?_
  rw [sphereSize]; push_cast; rfl

theorem total_eq {z : PrimaryLimit} {h : ℝ}
    (hz : ENNReal.ofReal (Real.exp (2 * h)) = z.area [] + z.area [0]) :
    total z.tree = Real.exp (2 * h) := by
  rw [total, ← limit_area, ← limit_area, ← hz, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem exact_size (n : ℕ) (P : ℝ) : ∀ᵐ w ∂exactPalmLaw n P, w.1 = n := by
  have h : ∀ᵐ w ∂(((finiteLaw n).prod Measure.count).map (Sigma.mk n) : Measure PalmSample),
      w.1 = n := by
    refine (ae_map_iff (P191.measurable_sigma_in n).aemeasurable (measurableSet_size n)).2 ?_
    exact .of_forall fun _ => rfl
  exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le h) _

/-- In the map with n edges the area unit is asymptotic to the inverse of the size. -/
theorem unit_area {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {T : CostUnits}
    {F : LocalReaders} {N : BlockLimits Ω} {n : ℕ → ℕ} (hy : IsSurfaceBlocks (.unit n) y T F N) :
    Tendsto (fun j => pairAreaUnit (y.primary.scale j) * ((2 * (n j + 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
  have fy := facts_of hy
  have := fy.prob
  have h1 : ∀ᵐ ω ∂y.primary.law, ∀ j, (y.primary.finite j ω).1 = n j := ae_all_iff.2 fun j => by
    have h : ∀ᵐ w ∂y.primary.law.map (y.primary.finite j), w.1 = n j := by
      rw [(hy.1.1.2.2.1 j).2]
      exact exact_size _ _
    exact ae_of_ae_map (p := fun w : PalmSample => w.1 = n j) (fy.finite j).aemeasurable h
  obtain ⟨ω, h2, h3, h4⟩ := (h1.and (fy.area.and hy.1.2.2.2.2.1)).exists
  rw [h4, mul_zero, Real.exp_zero] at h3
  refine h3.congr fun j => ?_
  rw [h2 j]; push_cast; rfl

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {n : ℕ → ℕ}

/-- Limits of tree and weights for the map with n edges. -/
def unitLaw (y : RawSurfaceData Ω') (N : BlockLimits Ω') (c : FiniteChartCode) (bound : ℕ)
    (A : ℕ → Set PrimaryReading) (E : Finset S12.Address) (m k : ℕ) :
    Measure ((E → Node) × LocalPart c) :=
  ((limitChartMeasure y.primary c bound).withDensity fun z =>
    ENNReal.ofReal (firstWeight (limCut E m A (primaryReading y.primary z)) k)).map fun z =>
      (limNodes E (y.primary.limit z.1).tree,limLocal N c z)

/-- The same for the map of random size, with the areas above the hole changed. -/
def freeLaw (x : RawSurfaceData Ω) (L : BlockLimits Ω) (c : FiniteChartCode) (bound : ℕ)
    (A : ℕ → Set PrimaryReading) (E : Finset S12.Address) (m k : ℕ) (K : ℝ) :
    Measure ((E → Node) × LocalPart c) :=
  ((limitChartMeasure x.primary c bound).withDensity fun z =>
    ENNReal.ofReal (firstWeight (limCut E m A (primaryReading x.primary z)) k *
      limMass K (addr k) (x.primary.limit z.1).tree)).map fun z =>
      (limFilled E (addr k) (x.primary.limit z.1).tree,limLocal L c z)

theorem measurable_limLocal {p : PrimaryData Ω} (h : ActualBlockLimits p F L) :
    Measurable (limLocal L c) := by
  have h1 : Measurable (localCut c) := by
    unfold localCut
    exact measurable_fst.prodMk ((measurable_pi_iff.2 fun b =>
      (measurable_pi_apply (some b)).comp measurable_snd.fst).prodMk
        (measurable_pi_iff.2 fun b => (measurable_pi_apply (some b)).comp measurable_snd.snd))
  exact (h1.comp (h.2.1 c)).prodMk (measurable_pi_iff.2 fun b => (h.1 c b).snd)

theorem one_hole (hb : HoleBorel) (hf : FreshHole) (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hs : x.primary.scale = y.primary.scale) {A A' : ℕ → Set PrimaryReading}
    {B B' : ℕ → Set ChartInput} (hA : Holes x.primary L c A B) (hA' : Holes y.primary N c A' B')
    (bound : ℕ) {m : ℕ} (hm : 0 < m) :
    ∃ b K : ℝ, 0 ≤ b ∧ 0 ≤ K ∧ ∀ (E : Finset S12.Address) (k : ℕ), Active E (addr k) →
      unitLaw y N c bound A' E m k = ENNReal.ofReal b • freeLaw x L c bound A E m k K := by
  have fx := facts_of hx
  have fy := facts_of hy
  have := fx.prob
  have := fy.prob
  have hn : Tendsto n atTop atTop := hy.1.1.1
  have hsc : y.primary.scale = unitScale ∘ n := hy.1.1.2.1
  have lx : ∀ j, x.primary.law.map (x.primary.finite j) = pairLaw (y.primary.scale j) := fun j => by
    rw [← hs]; exact (hx.1.1.1.1.2.1 j).2.2
  have ly : ∀ j, y.primary.law.map (y.primary.finite j) = exactPalmLaw (n j) (y.primary.scale j) :=
    fun j => (hy.1.1.2.2.1 j).2
  have hP : ∀ j, 1 < y.primary.scale j := fun j => by
    rw [hsc]; exact one_lt_two.trans_le (le_max_left _ _)
  have hfm : ∀ j, IsFiniteMeasure (pairLaw (y.primary.scale j)) := fun j => by
    have := Measure.isFiniteMeasure_map x.primary.law (x.primary.finite j)
    rwa [lx j] at this
  have hZ : ∀ j, pairLaw (y.primary.scale j) (sizeSet (n j)) ≠ ⊤ := fun j => measure_ne_top _ _
  obtain ⟨b, φ, hb0, hφ, hZ0, hbl⟩ := constants hz hn (fun j => by simpa [hsc] using hZ j)
  obtain ⟨K, hK, hKb⟩ := reservoir_bound hR hm
  have hn1 : Tendsto (fun j => n j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hn
  have hBn : ∀ᶠ j in atTop, y.primary.scale j = S03.B (n j + 1) := by
    filter_upwards [(P70.B_tendsto.comp hn1).eventually_ge_atTop 2] with j hj
    rw [hsc]; exact max_eq_right hj
  have hle := hf.1
  have hunit := unit_area hy
  refine ⟨b, K, hb0, hK, fun E k hk => ?_⟩
  have := (fy.blocks.2.2 c bound).2.1
  have := (fx.blocks.2.2 c bound).2.1
  have wy0 : ∀ v, 0 ≤ firstWeight (limCut E m A' v) k := fun v =>
    firstWeight_nonneg (limCut_nonneg E m A' v) (limCut_le E m A' v) k
  have wy1 : ∀ v, firstWeight (limCut E m A' v) k ≤ 1 := fun v =>
    firstWeight_le (limCut_nonneg E m A' v) (limCut_le E m A' v) k
  have wx0 : ∀ v, 0 ≤ firstWeight (limCut E m A v) k := fun v =>
    firstWeight_nonneg (limCut_nonneg E m A v) (limCut_le E m A v) k
  have wx1 : ∀ v, firstWeight (limCut E m A v) k ≤ 1 := fun v =>
    firstWeight_le (limCut_nonneg E m A v) (limCut_le E m A v) k
  have w0 : ∀ (P : ℝ) w, 0 ≤ firstWeight (rawCut c E m P w) k := fun P w =>
    firstWeight_nonneg (rawCut_nonneg E m w) (rawCut_le E m w) k
  have w1 : ∀ (P : ℝ) w, firstWeight (rawCut c E m P w) k ≤ 1 := fun P w =>
    firstWeight_le (rawCut_nonneg E m w) (rawCut_le E m w) k
  have hP0 : ∀ j, 0 < y.primary.scale j := fun j => one_pos.trans (hP j)
  have hWy := measurable_limWeight E m hA'.1 k
  have hWx := measurable_limWeight E m hA.1 k
  have hMx := measurable_limMass K (addr k)
  have ry := fy.reading.restrict (s := stableChartEvent y.primary c bound)
  have rx := fx.reading.restrict (s := stableChartEvent x.primary c bound)
  have hfinite : IsFiniteMeasure (unitLaw y N c bound A' E m k) := by
    have : IsFiniteMeasure ((limitChartMeasure y.primary c bound).withDensity fun z =>
        ENNReal.ofReal (firstWeight (limCut E m A' (primaryReading y.primary z)) k)) := by
      refine isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top
        (limitChartMeasure y.primary c bound) univ) ?_)
      rw [← lintegral_one]
      exact lintegral_mono fun z => ENNReal.ofReal_le_one.2 (wy1 _)
    exact Measure.isFiniteMeasure_map _ _
  refine ext_products fun f g => ?_
  have iy := lintegral_weighted (μ := limitChartMeasure y.primary c bound)
    (W := fun z => firstWeight (limCut E m A' (primaryReading y.primary z)) k)
    (hWy.comp_aemeasurable ry) (fun z => wy0 _) (fun z => wy1 _)
    (q := fun z => limNodes E (y.primary.limit z.1).tree) (t := limLocal N c)
    ((measurable_limNodes E).comp_aemeasurable (measurable_fst.fst.comp_aemeasurable ry))
    (measurable_limLocal fy.blocks).aemeasurable f g
  have ix := lintegral_weighted (μ := limitChartMeasure x.primary c bound)
    (W := fun z => firstWeight (limCut E m A (primaryReading x.primary z)) k *
      limMass K (addr k) (x.primary.limit z.1).tree)
    ((hWx.comp_aemeasurable rx).mul (hMx.comp_aemeasurable (measurable_fst.fst.comp_aemeasurable rx)))
    (fun z => mul_nonneg (wx0 _) (limMass_nonneg hK _ _))
    (K := K) (fun z => (mul_le_of_le_one_left (limMass_nonneg hK _ _) (wx1 _)).trans (min_le_left _ _))
    (q := fun z => limFilled E (addr k) (x.primary.limit z.1).tree) (t := limLocal L c)
    ((measurable_limFilled E (addr k)).comp_aemeasurable (measurable_fst.fst.comp_aemeasurable rx))
    (measurable_limLocal fx.blocks).aemeasurable f g
  have cf : ∀ v, |realOf f v| ≤ ‖realOf f‖ := fun v => (realOf f).norm_coe_le_norm v
  have ty := tendsto_raw (c := c) fy.blocks fy.borel hP fy.finite hb fy.reading bound (realOf g)
    (H := fun j w => realOf f (rawNodes E (y.primary.scale j) w.1) *
      firstWeight (rawCut c E m (y.primary.scale j) w) k)
    (fun j => ((realOf f).continuous.measurable.comp
      (measurable_rawNodes hb (hP j) (fy.borel j c) E)).mul (measurable_weight hb (hP j) (fy.borel j c) E m k))
    (G := fun v => realOf f (limNodes E v.1.1) * firstWeight (limCut E m A' v) k)
    (((realOf f).continuous.measurable.comp ((measurable_limNodes E).comp measurable_fst.fst)).mul hWy)
    (norm_nonneg (realOf f))
    (fun j w => by
      rw [abs_mul, abs_of_nonneg (w0 _ _)]
      exact (mul_le_mul (cf _) (w1 _ _) (w0 _ _) (norm_nonneg _)).trans (mul_one _).le)
    (fun v => by
      rw [abs_mul, abs_of_nonneg (wy0 _)]
      exact (mul_le_mul (cf _) (wy1 _) (wy0 _) (norm_nonneg _)).trans (mul_one _).le)
    (by
      filter_upwards [lift_ae bound fy.labels, (ae_allCharts _ c _).1 hA'.2.2 bound] with z h1 h2
      exact (((realOf f).continuous.tendsto _).comp (nodes_tendsto (fun a => (h1 a).2.2.2) E)).mul
        (weight_tendsto hP0 (fun i => ⟨(h2 i).1, fun h => ((h2 i).2 h).1⟩) E m k))
  have tx := tendsto_raw (c := c) fx.blocks fx.borel (hs ▸ hP) fx.finite hb fx.reading bound (realOf g)
    (H := fun j w => realOf f (filledNodes E (x.primary.scale j) (addr k) (2 * (n j + 1)) w.1) *
      (firstWeight (rawCut c E m (x.primary.scale j) w) k * min K (residual (n j + 1) (addr k) w.1)))
    (fun j => ((realOf f).continuous.measurable.comp
      (measurable_filled hb ((hs ▸ hP : ∀ j, 1 < x.primary.scale j) j) (fx.borel j c) E _ _)).mul
      ((measurable_weight hb ((hs ▸ hP : ∀ j, 1 < x.primary.scale j) j) (fx.borel j c) E m k).mul
        (measurable_const.min (measurable_residual hb ((hs ▸ hP : ∀ j, 1 < x.primary.scale j) j)
          (fx.borel j c) _ _))))
    (G := fun v => realOf f (limFilled E (addr k) v.1.1) *
      (firstWeight (limCut E m A v) k * limMass K (addr k) v.1.1))
    (((realOf f).continuous.measurable.comp ((measurable_limFilled E _).comp measurable_fst.fst)).mul
      (hWx.mul (hMx.comp measurable_fst.fst)))
    (mul_nonneg (norm_nonneg (realOf f)) hK)
    (fun j w => by
      have r0 := le_min hK (residual_nonneg (n j + 1) (addr k) w.1)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (w0 _ _) r0)]
      exact mul_le_mul (cf _) ((mul_le_of_le_one_left r0 (w1 _ _)).trans (min_le_left _ _))
        (mul_nonneg (w0 _ _) r0) (norm_nonneg _))
    (fun v => by
      have r0 := limMass_nonneg hK (addr k) v.1.1
      rw [abs_mul, abs_of_nonneg (mul_nonneg (wx0 _) r0)]
      exact mul_le_mul (cf _) ((mul_le_of_le_one_left r0 (wx1 _)).trans (min_le_left _ _))
        (mul_nonneg (wx0 _) r0) (norm_nonneg _))
    (by
      filter_upwards [lift_ae bound fx.labels, lift_ae bound fx.area, lift_ae bound (hz.2 Ω x hx.1),
        (ae_allCharts _ c _).1 hA.2.2 bound] with z h1 h2 h3 h4
      have ha := fun a => (h1 a).2.2.2
      have hW := sphere_area h2
      have hT := total_eq h3
      have hN : Tendsto (fun j => pairAreaUnit (x.primary.scale j) * ((2 * (n j + 1) : ℕ) : ℝ))
        atTop (𝓝 1) := by rw [hs]; exact hunit
      refine (((realOf f).continuous.tendsto _).comp (filled_tendsto ha hle hW hT hN E _)).mul
        (product_tendsto hK (fun j => w0 _ _) (fun j => residual_nonneg _ _ _)
          (weight_tendsto (hs ▸ hP0) (fun i => ⟨(h4 i).1, fun h => ((h4 i).2 h).1⟩) E m k)
          fun h => ?_)
      exact residual_tendsto hR ha hle hW hT hN hn1 (hs ▸ hBn) (limWeight_pos hm h) (h4 k).1)
  simp only [hs, lx] at tx
  simp only [ly] at ty
  have hev : ∀ᶠ j in atTop, (∫ w in rawChart c bound (y.primary.scale j),
      realOf g (rawLocal c (y.primary.scale j) (F j c) w) *
        (realOf f (rawNodes E (y.primary.scale j) w.1) *
          firstWeight (rawCut c E m (y.primary.scale j) w) k)
        ∂(exactPalmLaw (n j) (y.primary.scale j)).prod mosaicMarkLaw) =
      (pairLaw (unitScale (n j)) (sizeSet (n j)))⁻¹.toReal / ((n j + 1 : ℕ) : ℝ) *
      ∫ w in rawChart c bound (y.primary.scale j),
      realOf g (rawLocal c (y.primary.scale j) (F j c) w) *
        (realOf f (filledNodes E (y.primary.scale j) (addr k) (2 * (n j + 1)) w.1) *
          (firstWeight (rawCut c E m (y.primary.scale j) w) k *
            min K (residual (n j + 1) (addr k) w.1)))
        ∂(pairLaw (y.primary.scale j)).prod mosaicMarkLaw := by
    filter_upwards [hZ0, hBn, hn1.eventually hKb] with j j1 j2 j3
    have e1 : unitScale (n j) = y.primary.scale j := by rw [hsc]; rfl
    rw [e1] at j1 ⊢
    rw [exact_real hb hf (hP j) (fy.borel j c) bound hk j1 (hZ j) f g]
    congr 1
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only
    by_cases h : firstWeight (rawCut c E m (y.primary.scale j) w) k = 0
    · rw [h, zero_mul, zero_mul]
    · have h1 : rawCut c E m (y.primary.scale j) w k ≠ 0 := left_ne_zero_of_mul h
      unfold rawCut at h1
      split_ifs at h1 with ha
      · rw [j2] at h1
        have hr : residual (n j + 1) (addr k) w.1 ≤ K := j3 _ _ h1 (parity _ (hle _ _))
        rw [min_eq_right hr]
      · exact absurd rfl h1
  have ty' := Filter.Tendsto.congr' hev ty
  have hlim := tendsto_nhds_unique (ty'.comp hφ.tendsto_atTop) (hbl.mul (tx.comp hφ.tendsto_atTop))
  rw [lintegral_smul_measure, smul_eq_mul]
  refine iy.trans (Eq.trans ?_ (congrArg _ ix.symm))
  rw [← ENNReal.ofReal_mul hb0]
  exact congrArg _ hlim

end Two
end CriticalFK.P594
