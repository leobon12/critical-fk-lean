import CriticalFK.S04DefsLimits
import LQGMetric.Field.StandardBorelRange

/-! P98: real functions which are continuous for the weak-* topology on distributions
(jointly with a second countable variable) are measurable for the evaluation sigma algebra. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace LQGMetric
open scoped ENNReal NNReal Distributions
namespace CriticalFK.P98

variable (U : Opens ℂ)

/-- Distributions of order `N` with constant `C` on the `n`-th compact. -/
def polar (n C N : ℕ) : Set (DistOn U) :=
  {h | ∀ c (hc : tsupport (comb U c : ℂ → ℝ) ⊆ exhaustK U n),
    |h (comb U c)| ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N (mkT U _ hc)}

theorem measurableSet_polar (n C N : ℕ) : MeasurableSet (polar U n C N) := by
  have : polar U n C N = ⋂ c : CoordJ, ⋂ hc : tsupport (comb U c : ℂ → ℝ) ⊆ exhaustK U n,
      {h | |h (comb U c)| ≤
        C * ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N (mkT U _ hc)} := by
    ext h; simp [polar]
  rw [this]
  exact MeasurableSet.iInter fun c => MeasurableSet.iInter fun hc =>
    measurableSet_le (measurable_distOn_apply _).abs measurable_const

theorem exists_polar (h : DistOn U) (n : ℕ) : ∃ C N : ℕ, h ∈ polar U n C N := by
  have := mem_iInter.1 (range_pairJ_subset U ⟨h, rfl⟩).2 n
  simp only [mem_iUnion] at this
  exact this

theorem polar_bound {n C N : ℕ} {h : DistOn U} (H : h ∈ polar U n C N)
    (ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ)) :
    |h (iotaK U n ψ)| ≤ C * ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N ψ := by
  have hc1 : Continuous fun ψ => |h (iotaK U n ψ)| :=
    ((show TestOn U →L[ℝ] ℝ from h).continuous.comp (iotaK U n).continuous).abs
  have hc2 : Continuous fun ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) =>
      (C : ℝ) * ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N ψ :=
    continuous_const.mul
      ((ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK U n)).continuous_seminorm N)
  have hcl := isClosed_le hc1 hc2
  refine (hcl.closure_subset_iff.2 ?_) (dense_combSub U n ψ)
  rintro φ ⟨c, hc⟩
  have hs : tsupport (comb U c : ℂ → ℝ) ⊆ exhaustK U n := by
    rw [hc]; exact φ.tsupport_subset
  have hx : mkT U _ hs = φ := by ext x; exact DFunLike.congr_fun hc x
  have := H c hs
  rwa [hx, hc] at this

/-- Rational cylinder. -/
def cyl (F : Finset (CoordJ × ℚ)) (m : ℕ) : Set (DistOn U) :=
  {h | ∀ p ∈ F, |h (comb U p.1) - p.2| < 1 / ((m : ℝ) + 1)}

theorem measurableSet_cyl (F : Finset (CoordJ × ℚ)) (m : ℕ) : MeasurableSet (cyl U F m) := by
  have : cyl U F m = ⋂ p ∈ F, {h : DistOn U | |h (comb U p.1) - (p.2 : ℝ)| < 1 / ((m : ℝ) + 1)} := by
    ext h; simp [cyl]
  rw [this]
  exact Finset.measurableSet_biInter _ fun p _ =>
    measurableSet_lt ((measurable_distOn_apply _).sub_const _).abs measurable_const

/-- One test function is controlled by a rational cylinder on a polar. -/
theorem one_test {n C N m : ℕ} {h₀ : DistOn U} (φ : TestOn U)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ exhaustK U n) {ε : ℝ} (hε : 0 < ε) (hm : 1 / ((m : ℝ) + 1) < ε / 8)
    (h0 : h₀ ∈ polar U n C N) : ∃ p : CoordJ × ℚ, |h₀ (comb U p.1) - p.2| < 1 / ((m : ℝ) + 1) ∧
      ∀ h ∈ polar U n C N, |h (comb U p.1) - p.2| < 1 / ((m : ℝ) + 1) → |h φ - h₀ φ| < ε := by
  let S := ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N
  let x := mkT U φ hφ
  have hSc : Continuous S :=
    (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK U n)).continuous_seminorm N
  have hδ : 0 < ε / (8 * ((C : ℝ) + 1)) := by positivity
  have hopen : IsOpen {ψ | S (x - ψ) < ε / (8 * ((C : ℝ) + 1))} :=
    isOpen_lt (hSc.comp (continuous_const.sub continuous_id)) continuous_const
  obtain ⟨ψ, hψ, c, hc⟩ := (dense_combSub U n).inter_open_nonempty _ hopen
    ⟨x, by simpa using hδ⟩
  obtain ⟨q, hq⟩ := exists_rat_near (h₀ (comb U c)) (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
  have hx : iotaK U n x = φ := by ext; rfl
  have key : ∀ h ∈ polar U n C N, |h φ - h (comb U c)| ≤ ε / 8 := fun h hh => by
    have h1 := polar_bound U hh (x - ψ)
    have h2 : h (iotaK U n (x - ψ)) = h φ - h (comb U c) := by
      rw [map_sub, hx, ← hc]; exact map_sub (show TestOn U →L[ℝ] ℝ from h) _ _
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : S (x - ψ) ≤ ε / (8 * ((C : ℝ) + 1)) := le_of_lt hψ
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg C)).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) C]
  refine ⟨(c, q), hq, fun h hh h1 => ?_⟩
  have a := key h hh
  have b := key h₀ h0
  have hq' : |h₀ (comb U c) - q| < 1 / ((m : ℝ) + 1) := hq
  change |h (comb U c) - q| < 1 / ((m : ℝ) + 1) at h1
  rw [abs_lt] at h1 hq' ⊢
  rw [abs_le] at a b
  constructor <;> linarith [a.1, a.2, b.1, b.2, h1.1, h1.2, hq'.1, hq'.2]

/-- Every open set of the product with a second countable space is measurable. -/
theorem measurableSet_open {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {W : Set (DistOn U × Y)}
    (hW : @IsOpen _ (@instTopologicalSpaceProd _ _ (weakStarTop U) _) W) : MeasurableSet W := by
  let I := (ℕ × ℕ × ℕ × ℕ × Finset (CoordJ × ℚ)) × countableBasis Y
  let A : I → Set (DistOn U × Y) := fun i =>
    (polar U i.1.1 i.1.2.1 i.1.2.2.1 ∩ cyl U i.1.2.2.2.2 i.1.2.2.2.1) ×ˢ (i.2 : Set Y)
  have hA i : MeasurableSet (A i) :=
    ((measurableSet_polar U _ _ _).inter (measurableSet_cyl U _ _)).prod
      ((isBasis_countableBasis Y).isOpen i.2.2).measurableSet
  have hcover : W = ⋃ i : {i : I // A i ⊆ W}, A i := by
    refine Subset.antisymm ?_ (iUnion_subset fun i => i.2)
    rintro ⟨h₀, y₀⟩ hmem
    let _ : TopologicalSpace (DistOn U) := weakStarTop U
    obtain ⟨V, hV, B, hB, hVB⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hmem)
    obtain ⟨V', hV', hVV⟩ := mem_nhds_induced _ _ _ |>.1 hV
    rw [nhds_pi, Filter.mem_pi] at hV'
    obtain ⟨J, hJ, t, ht, hJt⟩ := hV'
    choose! e he0 he using fun φ => Metric.mem_nhds_iff.1 (ht φ)
    obtain ⟨B', hB', hyB, hBB⟩ := (isBasis_countableBasis Y).mem_nhds_iff.1 hB
    lift J to Finset (TestOn U) using hJ
    obtain ⟨ε, hε, hεe⟩ : ∃ ε > 0, ∀ φ ∈ J, ε ≤ e φ := by
      rcases J.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, by simp⟩
      · exact ⟨J.inf' hne e, (Finset.lt_inf'_iff _).2 fun φ _ => he0 φ,
          fun φ hφ => Finset.inf'_le _ hφ⟩
    obtain ⟨n, hn⟩ : ∃ n, ∀ φ ∈ J, tsupport (φ : ℂ → ℝ) ⊆ exhaustK U n := by
      have hex : ∀ φ : TestOn U, ∃ n, tsupport (φ : ℂ → ℝ) ⊆ exhaustK U n := fun φ =>
        exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
      choose k hk using hex
      exact ⟨J.sup k, fun φ hφ => (hk φ).trans (exhaustK_mono U (Finset.le_sup hφ))⟩
    obtain ⟨C, N, h0⟩ := exists_polar U h₀ n
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 8 by positivity)
    choose! p hp0 hp using fun φ (hφ : φ ∈ J) => one_test U φ (hn φ hφ) hε hm h0
    let i : I := ((n, C, N, m, J.image p), ⟨B', hB'⟩)
    have hi : A i ⊆ W := by
      rintro ⟨h, y⟩ ⟨⟨h1, h2⟩, hy⟩
      refine hVB ⟨hVV (hJt fun φ hφ => he φ ?_), hBB hy⟩
      rw [Metric.mem_ball, Real.dist_eq]
      exact (hp φ hφ h h1 (h2 _ (Finset.mem_image_of_mem p hφ))).trans_le (hεe φ hφ)
    refine mem_iUnion.2 ⟨⟨i, hi⟩, ⟨h0, fun q hq => ?_⟩, hyB⟩
    obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hq
    exact hp0 φ hφ
  rw [hcover]
  have : Countable I := inferInstance
  exact MeasurableSet.iUnion fun i => hA i

theorem measurable_of_weakStar {Y Z : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] {f : DistOn U × Y → Z}
    (hf : @Continuous _ _ (@instTopologicalSpaceProd _ _ (weakStarTop U) _) _ f) :
    Measurable f :=
  measurable_of_isOpen fun O hO => measurableSet_open U 
    (@Continuous.isOpen_preimage _ _ (@instTopologicalSpaceProd _ _ (weakStarTop U) _) _ f hf O hO)

/-- The discrete approximation of a finite measure along simple functions. -/
theorem fm_approx {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (s : ℕ → SimpleFunc X X) (hs : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 x)) (μ : FiniteMeasure X) :
    Tendsto (fun n => μ.map (s n)) atTop (𝓝 μ) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g => ?_
  have h n : ∫ x, g x ∂(μ.map (s n) : Measure X) = ∫ x, g (s n x) ∂(μ : Measure X) := by
    rw [FiniteMeasure.toMeasure_map, integral_map (s n).measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable]
  simp only [h]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
    (fun n => (g.continuous.measurable.comp (s n).measurable).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => g.norm_coe_le_norm _)
    (ae_of_all _ fun x => (g.continuous.tendsto x).comp (hs x))

/-- Combination of point masses, continuous in the weights. -/
def atoms {X : Type*} [MeasurableSpace X] (F : Finset X) (c : F → ℝ≥0) : FiniteMeasure X :=
  ∑ x, c x • ⟨Measure.dirac x.1, inferInstance⟩

theorem continuous_atoms {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (F : Finset X) : Continuous (atoms F) :=
  continuous_finsetSum _ fun x _ => (continuous_apply x).smul continuous_const

theorem map_eq_atoms {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (s : SimpleFunc X X) (μ : FiniteMeasure X) :
    μ.map s = atoms s.range fun x => μ (s ⁻¹' {x.1}) := by
  apply Subtype.ext
  ext B hB
  change (μ.map s : Measure X) B = (atoms s.range _ : Measure X) B
  unfold atoms
  rw [FiniteMeasure.toMeasure_map, Measure.map_apply s.measurable hB, FiniteMeasure.toMeasure_sum]
  have h1 : (μ : Measure X) (s ⁻¹' B) = ∑ x ∈ s.range, B.indicator 1 x * (μ : Measure X) (s ⁻¹' {x}) := by
    rw [← SimpleFunc.map_lintegral, ← SimpleFunc.lintegral_eq_lintegral,
      ← lintegral_indicator_one (s.measurable hB)]
    rfl
  rw [h1, Measure.finsetSum_apply, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = (μ (s ⁻¹' {x.1}) • Measure.dirac x.1 : Measure X) B
  rw [Measure.smul_apply, Measure.dirac_apply' _ hB, ENNReal.smul_def, smul_eq_mul, mul_comm,
    FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- Functions of a distribution and two finite measures which are continuous for the weak
topologies are measurable for the evaluation sigma algebras. -/
theorem measurable_weak_state {X : Type*} [MetricSpace X] [SeparableSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : DistOn U × FiniteMeasure X × FiniteMeasure X → ℝ}
    (hf : @Continuous _ _ (@instTopologicalSpaceProd _ _ (weakStarTop U) _) _ f) :
    Measurable f := by
  let _ : TopologicalSpace (DistOn U) := weakStarTop U
  rcases isEmpty_or_nonempty X with hX | hX
  · have hc : ∀ μ : FiniteMeasure X, μ = 0 := fun μ => by
      apply Subtype.ext; exact Measure.eq_zero_of_isEmpty _
    have h2 : Measurable fun p : DistOn U × ℝ => f (p.1, 0, 0) :=
      measurable_of_weakStar U (hf.comp (continuous_fst.prodMk continuous_const))
    have h3 : f = (fun p : DistOn U × ℝ => f (p.1, 0, 0)) ∘ fun q => (q.1, 0) := by
      funext ⟨h, μ, ν⟩; rw [hc μ, hc ν]; rfl
    rw [h3]; exact h2.comp (measurable_fst.prodMk measurable_const)
  obtain ⟨x₀⟩ := hX
  let s : ℕ → SimpleFunc X X := fun n =>
    SimpleFunc.approxOn id measurable_id univ x₀ (mem_univ _) n
  have hs : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 x) := fun x =>
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (by simp)
  have hlim : ∀ q, Tendsto (fun n => f (q.1, q.2.1.map (s n), q.2.2.map (s n))) atTop (𝓝 (f q)) :=
    fun q => (hf.tendsto q).comp (tendsto_const_nhds.prodMk_nhds
      ((fm_approx s hs q.2.1).prodMk_nhds (fm_approx s hs q.2.2)))
  refine measurable_of_tendsto_metrizable (fun n => ?_) (tendsto_pi_nhds.2 hlim)
  let Y := ((s n).range → ℝ≥0) × ((s n).range → ℝ≥0)
  let g : DistOn U × Y → ℝ := fun p => f (p.1, atoms _ p.2.1, atoms _ p.2.2)
  have hg : Measurable g := measurable_of_weakStar U (hf.comp (continuous_fst.prodMk
    (((continuous_atoms _).comp continuous_snd.fst).prodMk
      ((continuous_atoms _).comp continuous_snd.snd))))
  have hw : Measurable fun (μ : FiniteMeasure X) (x : (s n).range) => μ (s n ⁻¹' {x.1}) :=
    measurable_pi_iff.2 fun x => ((Measure.measurable_coe
      ((s n).measurable (measurableSet_singleton _))).comp measurable_subtype_coe).ennreal_toNNReal
  have he : (fun q : DistOn U × FiniteMeasure X × FiniteMeasure X =>
      f (q.1, q.2.1.map (s n), q.2.2.map (s n))) =
      g ∘ fun q => (q.1, (fun x => q.2.1 (s n ⁻¹' {x.1})), fun x => q.2.2 (s n ⁻¹' {x.1})) := by
    funext q; simp only [g, Function.comp_apply, map_eq_atoms]
  rw [he]
  exact hg.comp (measurable_fst.prodMk
    ((hw.comp measurable_snd.fst).prodMk (hw.comp measurable_snd.snd)))

end CriticalFK.P98
