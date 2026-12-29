import CriticalFK.P1162Local

/-! P1162: contiguity at finite size. A bounded reading of the blocks which vanishes in mean
for the maps of random size vanishes in mean for the maps with n edges, when a hole is left. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1162
open I01 P594

section Raw
variable {c : FiniteChartCode} {P : ℝ} {r : ∀ b, LocalReading c b}

/-- One hole: the exact integral is at most a constant times the one of random size. -/
theorem one_bound [IsFiniteMeasure (pairLaw P)] (hb : HoleBorel) (hf : FreshHole) (hP : 1 < P)
    (hr : ∀ b, Measurable (r b)) (bound : ℕ) {m k n : ℕ} (h0 : pairLaw P (sizeSet n) ≠ 0)
    (h1 : pairLaw P (sizeSet n) ≠ ⊤) {K : ℝ}
    (hK : ∀ p V : ℕ, cutoff m ((p : ℝ) / P) ≠ 0 → Even ((V : ℤ) + (p : ℤ)) →
      ((n + 1 : ℕ) : ℝ) * S03.volumeMass p (2 * ((n + 1 : ℕ) : ℤ) - V) ≤ K)
    {C : ℝ≥0∞} (hC : (pairLaw P (sizeSet n))⁻¹ ≤ C * ((n + 1 : ℕ) : ℝ≥0∞))
    (h : LocalPart c → ℝ≥0∞) (hhm : Measurable h) :
    ∫⁻ w in rawChart c bound P, h (rawLocal c P r w) *
        ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k) ∂(exactPalmLaw n P).prod mosaicMarkLaw ≤
      C * ENNReal.ofReal K *
        ∫⁻ w in rawChart c bound P, h (rawLocal c P r w) ∂(pairLaw P).prod mosaicMarkLaw := by
  have hE : Active ∅ (addr k) := fun e h => absurd h (Finset.notMem_empty e)
  have e := exact_weighted (bound := bound) (m := m) hb hf hP hr hE h0 h1 (fun _ => 1) measurable_const h hhm
  simp only [one_mul] at e
  rw [e]
  have hmh : Measurable fun w => h (rawLocal c P r w) := hhm.comp (measurable_rawLocal hb hP hr)
  have hN : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  refine (mul_le_mul_left hC _).trans ?_
  rw [mul_assoc, mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_const_mul _ hmh]
  refine mul_le_mul_right (lintegral_mono fun w => ?_) _
  by_cases hw : firstWeight (rawCut c ∅ m P w) k = 0
  · simp [hw]
  have h2 : rawCut c ∅ m P w k ≠ 0 := left_ne_zero_of_mul hw
  have h3 : cutoff m ((diskPerimeter (addr k) w.1 : ℝ) / P) ≠ 0 := by
    unfold rawCut at h2
    split_ifs at h2 with ha
    · exact h2
    · exact absurd rfl h2
  have h4 := hK _ _ h3 (parity (addr k) (hf.1 (addr k) w.1))
  have h5 : firstWeight (rawCut c ∅ m P w) k ≤ 1 :=
    firstWeight_le (rawCut_nonneg ∅ m w) (rawCut_le ∅ m w) k
  calc ((n + 1 : ℕ) : ℝ≥0∞) * (h (rawLocal c P r w) *
        ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k) *
        ENNReal.ofReal (S03.volumeMass (diskPerimeter (addr k) w.1)
          (((2 * (n + 1) : ℕ) : ℤ) - ((sphereSize w.1 - diskSize (addr k) w.1 : ℕ) : ℤ))))
      ≤ ((n + 1 : ℕ) : ℝ≥0∞) * (h (rawLocal c P r w) * 1 *
        ENNReal.ofReal (S03.volumeMass (diskPerimeter (addr k) w.1)
          (((2 * (n + 1) : ℕ) : ℤ) - ((sphereSize w.1 - diskSize (addr k) w.1 : ℕ) : ℤ)))) := by
        gcongr
        exact ENNReal.ofReal_le_one.2 h5
    _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * S03.volumeMass (diskPerimeter (addr k) w.1)
          (2 * ((n + 1 : ℕ) : ℤ) - ((sphereSize w.1 - diskSize (addr k) w.1 : ℕ) : ℤ))) *
          h (rawLocal c P r w) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
        push_cast
        ring
    _ ≤ _ := by gcongr

end Raw

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω}
  {y : RawSurfaceData Ω'} {T T' : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
  {N : BlockLimits Ω'} {n : ℕ → ℕ} {c : FiniteChartCode}

/-- The mass where no hole of moderate size is found among the first m addresses. -/
theorem rest_tendsto (hb : HoleBorel) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    {A : ℕ → Set PrimaryReading} {B : ℕ → Set ChartInput} (hA : Holes y.primary N c A B)
    (bound m : ℕ) :
    Tendsto (fun j => ∫ w in rawChart c bound (y.primary.scale j),
        (1 - ∑ k ∈ Finset.range m, firstWeight (rawCut c ∅ m (y.primary.scale j) w) k)
          ∂(exactPalmLaw (n j) (y.primary.scale j)).prod mosaicMarkLaw) atTop
      (𝓝 (∫ z, (1 - ∑ k ∈ Finset.range m,
        firstWeight (limCut ∅ m A (primaryReading y.primary z)) k)
          ∂limitChartMeasure y.primary c bound)) := by
  have fy := facts_of hy
  have := fy.prob
  have hP : ∀ j, 1 < y.primary.scale j := fun j => by
    rw [hy.1.1.2.1]; exact one_lt_two.trans_le (le_max_left _ _)
  have ly : ∀ j, y.primary.law.map (y.primary.finite j) = exactPalmLaw (n j) (y.primary.scale j) :=
    fun j => (hy.1.1.2.2.1 j).2
  have b1 : ∀ (u : ℕ → ℝ), (∀ i, 0 ≤ u i) → (∀ i, u i ≤ 1) →
      |1 - ∑ k ∈ Finset.range m, firstWeight u k| ≤ 1 := fun u h0 h1 => by
    have a1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) => firstWeight_nonneg h0 h1 k
    have a2 := sum_firstWeight_le h0 h1 m
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have t := tendsto_raw (c := c) fy.blocks fy.borel hP fy.finite hb fy.reading bound
    (BoundedContinuousFunction.const _ (1 : ℝ))
    (H := fun j w => 1 - ∑ k ∈ Finset.range m, firstWeight (rawCut c ∅ m (y.primary.scale j) w) k)
    (fun j => measurable_const.sub (Finset.measurable_fun_sum _ fun k _ =>
      measurable_weight hb (hP j) (fy.borel j c) ∅ m k))
    (G := fun v => 1 - ∑ k ∈ Finset.range m, firstWeight (limCut ∅ m A v) k)
    (measurable_const.sub (Finset.measurable_fun_sum _ fun k _ =>
      measurable_limWeight ∅ m hA.1 k)) zero_le_one
    (fun j w => b1 _ (rawCut_nonneg ∅ m w) (rawCut_le ∅ m w))
    (fun v => b1 _ (limCut_nonneg ∅ m A v) (limCut_le ∅ m A v))
    (by
      filter_upwards [(ae_allCharts _ c _).1 hA.2.2 bound] with z hz
      exact tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ =>
        weight_tendsto (fun j => one_pos.trans (hP j))
          (fun i => ⟨(hz i).1, fun h => ((hz i).2 h).1⟩) ∅ m k))
  simpa only [BoundedContinuousFunction.const_apply, one_mul, ly] using t

/-- That mass vanishes when the cutoffs are removed. -/
theorem rest_zero (he : HoleExists) (hy : IsSurfaceBlocks (.unit n) y T' F N) (hc : c.Separable)
    (hno : NoOverlap c) (hres : HasReservoir c) {A : ℕ → Set PrimaryReading}
    {B : ℕ → Set ChartInput} (hA : Holes y.primary N c A B) (bound : ℕ) :
    Tendsto (fun m => ∫ z, (1 - ∑ k ∈ Finset.range m,
        firstWeight (limCut ∅ m A (primaryReading y.primary z)) k)
          ∂limitChartMeasure y.primary c bound) atTop (𝓝 0) := by
  have fy := facts_of hy
  have := (fy.blocks.2.2 c bound).2.1
  have ry := fy.reading.restrict (s := stableChartEvent y.primary c bound)
  rw [← integral_zero (Ω' × MosaicMarks) ℝ (μ := limitChartMeasure y.primary c bound)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun m => ?_) (integrable_const _)
    (fun m => .of_forall fun z => ?_) ?_
  · exact (aemeasurable_const.sub (Finset.aemeasurable_fun_sum _ fun k _ =>
      (measurable_limWeight ∅ m hA.1 k).comp_aemeasurable ry)).aestronglyMeasurable
  · have a1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.range m) => firstWeight_nonneg
      (limCut_nonneg ∅ m A (primaryReading y.primary z))
      (limCut_le ∅ m A (primaryReading y.primary z)) k
    have a2 := sum_firstWeight_le (limCut_nonneg ∅ m A (primaryReading y.primary z))
      (limCut_le ∅ m A (primaryReading y.primary z)) m
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · filter_upwards [holes_found he hy hc hno hres hA (bound := bound) ∅] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with m hm
    rw [hm, sub_self]

/-- Contiguity of the two families of finite laws, on what the blocks read. -/
theorem contiguous (hb : HoleBorel) (hf : FreshHole) (hl : HoleLimits) (he : HoleExists)
    (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hx : IsSurfaceBlocks .free x T F L) (hy : IsSurfaceBlocks (.unit n) y T' F N)
    (hs : x.primary.scale = y.primary.scale) (hc : c.Separable) (hno : NoOverlap c)
    (hres : HasReservoir c) (bound : ℕ) (r : ℕ → ∀ b, LocalReading c b)
    (hr : ∀ j b, Measurable (r j b)) (h : LocalPart c → ℝ≥0∞) (hhm : Measurable h)
    (hh1 : ∀ v, h v ≤ 1)
    (h0 : Tendsto (fun j => ∫⁻ w in rawChart c bound (x.primary.scale j),
      h (rawLocal c (x.primary.scale j) (r j) w)
        ∂(pairLaw (x.primary.scale j)).prod mosaicMarkLaw) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ w in rawChart c bound (y.primary.scale j),
      h (rawLocal c (y.primary.scale j) (r j) w)
        ∂(exactPalmLaw (n j) (y.primary.scale j)).prod mosaicMarkLaw) atTop (𝓝 0) := by
  have fx := facts_of hx
  have fy := facts_of hy
  have := fx.prob
  have := fy.prob
  obtain ⟨A, B, hA⟩ := holes_of hl hy hc hno
  have hn : Tendsto n atTop atTop := hy.1.1.1
  have hsc : y.primary.scale = unitScale ∘ n := hy.1.1.2.1
  have hP : ∀ j, 1 < y.primary.scale j := fun j => by
    rw [hsc]; exact one_lt_two.trans_le (le_max_left _ _)
  have lx : ∀ j, x.primary.law.map (x.primary.finite j) = pairLaw (y.primary.scale j) := fun j => by
    rw [← hs]; exact (hx.1.1.1.1.2.1 j).2.2
  have ly : ∀ j, y.primary.law.map (y.primary.finite j) = exactPalmLaw (n j) (y.primary.scale j) :=
    fun j => (hy.1.1.2.2.1 j).2
  have hfm : ∀ j, IsFiniteMeasure (pairLaw (y.primary.scale j)) := fun j => by
    have := Measure.isFiniteMeasure_map x.primary.law (x.primary.finite j)
    rwa [lx j] at this
  have hn1 : Tendsto (fun j => n j + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hn
  have hBn : ∀ᶠ j in atTop, y.primary.scale j = S03.B (n j + 1) := by
    filter_upwards [(P70.B_tendsto.comp hn1).eventually_ge_atTop 2] with j hj
    rw [hsc]; exact max_eq_right hj
  obtain ⟨⟨C, hC, hc'⟩, -⟩ := hz
  have hc1 := hn.eventually hc'
  rw [hs] at h0
  -- the chart has finite mass for the exact law
  have hmass : ∀ j, ((exactPalmLaw (n j) (y.primary.scale j)).prod mosaicMarkLaw)
      (rawChart c bound (y.primary.scale j)) ≠ ⊤ := fun j => by
    have hpl : Measurable (place y.primary j) := (fy.finite j).prodMap measurable_id
    have hm : (exactPalmLaw (n j) (y.primary.scale j)).prod mosaicMarkLaw =
        (y.primary.law.prod mosaicMarkLaw).map (place y.primary j) := by
      have := Measure.map_prod_map y.primary.law mosaicMarkLaw (fy.finite j) measurable_id
      rwa [Measure.map_id, ly j] at this
    rw [hm, Measure.map_apply hpl (hb c bound _ (F j c) (hP j) (fy.borel j c) []).1]
    have := (fy.blocks.2.2 c bound).2.2.1 j
    have h2 := measure_ne_top (finiteChartMeasure y.primary c bound j) univ
    rwa [finiteChartMeasure, Measure.restrict_apply_univ] at h2
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact .of_forall fun j => hεt ▸ le_top
  have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  -- choose the cutoff
  obtain ⟨m, hm1, hm0⟩ := (((rest_zero he hy hc hno hres hA bound).eventually_lt_const
    (half_pos hε0)).and (eventually_gt_atTop 0)).exists
  obtain ⟨K, -, hKb⟩ := reservoir_bound hR hm0
  have hrest := (rest_tendsto hb hy hA bound m).eventually_lt_const hm1
  have hD : C * ENNReal.ofReal K * m ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (ENNReal.natCast_ne_top _)
  have hsmall : Tendsto (fun j => (C * ENNReal.ofReal K * m) *
      ∫⁻ w in rawChart c bound (y.primary.scale j), h (rawLocal c (y.primary.scale j) (r j) w)
        ∂(pairLaw (y.primary.scale j)).prod mosaicMarkLaw) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul h0 (Or.inr hD)
  have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε.toReal / 2) := ENNReal.ofReal_pos.2 (half_pos hε0)
  filter_upwards [hc1, hBn, hn1.eventually hKb, hrest, hsmall.eventually_le_const hε2]
    with j j1 j2 j3 j4 j5
  have e1 : unitScale (n j) = y.primary.scale j := by rw [hsc]; rfl
  rw [e1] at j1
  have hZ : pairLaw (y.primary.scale j) (sizeSet (n j)) ≠ ⊤ := measure_ne_top _ _
  have hZ0 : pairLaw (y.primary.scale j) (sizeSet (n j)) ≠ 0 := fun h => by
    rw [show pairLaw (y.primary.scale j) {w | w.1 = n j} = 0 from h, mul_zero] at j1
    exact absurd j1 (by simp)
  have hinv : (pairLaw (y.primary.scale j) (sizeSet (n j)))⁻¹ ≤ C * ((n j + 1 : ℕ) : ℝ≥0∞) := by
    rw [← one_div]; exact ENNReal.div_le_of_le_mul j1
  set P := y.primary.scale j with hPdef
  set μ := ((exactPalmLaw (n j) P).prod mosaicMarkLaw).restrict (rawChart c bound P) with hμ
  have hμf : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact (hmass j).lt_top⟩
  let s : PalmSample × MosaicMarks → ℝ := fun w =>
    ∑ k ∈ Finset.range m, firstWeight (rawCut c ∅ m P w) k
  have s0 : ∀ w, 0 ≤ s w := fun w => Finset.sum_nonneg fun k _ =>
    firstWeight_nonneg (rawCut_nonneg ∅ m w) (rawCut_le ∅ m w) k
  have s1 : ∀ w, s w ≤ 1 := fun w =>
    sum_firstWeight_le (rawCut_nonneg ∅ m w) (rawCut_le ∅ m w) m
  have mw : ∀ k, Measurable fun w => firstWeight (rawCut c ∅ m P w) k :=
    fun k => measurable_weight hb (hP j) (hr j) ∅ m k
  have ms : Measurable s := Finset.measurable_fun_sum _ fun k _ => mw k
  have m1s : Measurable fun w => 1 - s w := measurable_const.sub ms
  have mh : Measurable fun w => h (rawLocal c P (r j) w) := hhm.comp (measurable_rawLocal hb (hP j) (hr j))
  have split : ∀ w, h (rawLocal c P (r j) w) ≤
      (∑ k ∈ Finset.range m, h (rawLocal c P (r j) w) *
        ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k)) + ENNReal.ofReal (1 - s w) := fun w => by
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun k _ =>
      firstWeight_nonneg (rawCut_nonneg ∅ m w) (rawCut_le ∅ m w) k]
    calc h (rawLocal c P (r j) w)
        = h (rawLocal c P (r j) w) * (ENNReal.ofReal (s w) + ENNReal.ofReal (1 - s w)) := by
          rw [← ENNReal.ofReal_add (s0 w) (sub_nonneg.2 (s1 w)), add_sub_cancel,
            ENNReal.ofReal_one, mul_one]
      _ ≤ _ := by
          rw [mul_add]
          exact add_le_add le_rfl (mul_le_of_le_one_left' (hh1 _))
  have r1 : ∫⁻ w, ENNReal.ofReal (1 - s w) ∂μ ≤ ENNReal.ofReal (ε.toReal / 2) := by
    have hi : Integrable (fun w => 1 - s w) μ :=
      Integrable.of_bound (C := 1) m1s.aestronglyMeasurable
        (.of_forall fun w => abs_le.2 ⟨by linarith [s1 w], by linarith [s0 w]⟩)
    have e := ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun w => sub_nonneg.2 (s1 w))
    exact e.symm.le.trans (ENNReal.ofReal_le_ofReal j4.le)
  have r2 : ∀ k ∈ Finset.range m, ∫⁻ w, h (rawLocal c P (r j) w) *
      ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k) ∂μ ≤ C * ENNReal.ofReal K *
        ∫⁻ w in rawChart c bound P, h (rawLocal c P (r j) w) ∂(pairLaw P).prod mosaicMarkLaw :=
    fun k _ => one_bound hb hf (hP j) (hr j) bound hZ0 hZ
      (fun p V hp hpar => j3 p V (by rw [← j2]; exact hp) hpar) hinv h hhm
  calc ∫⁻ w, h (rawLocal c P (r j) w) ∂μ
      ≤ ∫⁻ w, ((∑ k ∈ Finset.range m, h (rawLocal c P (r j) w) *
        ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k)) + ENNReal.ofReal (1 - s w)) ∂μ :=
        lintegral_mono split
    _ = (∑ k ∈ Finset.range m, ∫⁻ w, h (rawLocal c P (r j) w) *
        ENNReal.ofReal (firstWeight (rawCut c ∅ m P w) k) ∂μ) + ∫⁻ w, ENNReal.ofReal (1 - s w) ∂μ := by
        refine (lintegral_add_right _ m1s.ennreal_ofReal).trans (congrArg (· + _) ?_)
        exact lintegral_finsetSum _ fun k _ => mh.mul (mw k).ennreal_ofReal
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) := by
        refine add_le_add ((Finset.sum_le_sum r2).trans ?_) r1
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        refine le_trans (le_of_eq ?_) j5
        ring
    _ = ε := by
        rw [← ENNReal.ofReal_add (half_pos hε0).le (half_pos hε0).le, add_halves,
          ENNReal.ofReal_toReal hεt]

end Two
end CriticalFK.P1162
