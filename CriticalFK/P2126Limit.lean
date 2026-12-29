import CriticalFK.P2126Settle
import CriticalFK.P2126Mass
import CriticalFK.P2126Product
import CriticalFK.P1893Seq

/-! P2126: the averages over new labels converge, uniformly over all samples which are close to the limit; the limit is the uniform law, conditioned to
the event that infinitely many new labels fit to one sequence of samples. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192 P1893 P2164
open P1649 (Settles)

abbrev Slot := S12.Address × ℕ

/-- Independent uniform labels. -/
abbrev allSeeds : Measure (Slot → ℝ) := Measure.infinitePi fun _ => seedLaw

/-- What is fixed near one typical scale. -/
structure Site (c : FiniteChartCode) (s : ChartScales) (g : S12.Address → EntryFrame) (ε : ℝ) (P : ℕ → ℝ) (A : Finset S12.Address)
    (V : ℕ → Set ChartScales) : Prop where
  sep : c.Separable
  start : Started c
  chart : ∃ x P m, P2122.Chart c x P m
  one : ∀ j, 1 < P j
  large : Tendsto P atTop atTop
  typ : Generic c s
  pos : 0 < ε
  named : ∀ a ∈ A, a ∈ chartCallers c
  pools : ∀ a ∈ chartCallers c, (g a).pool ∈ A
  wide : ∀ a ∈ chartCallers c, 0 < width g a
  arc : ∀ a ∈ chartCallers c, 0 ≤ (g a).lo ∧ (g a).lo < (g a).hi ∧ (g a).hi ≤ 1
  basis : (𝓝 s).HasAntitoneBasis V

variable {c : FiniteChartCode} {bound : ℕ} {s : ChartScales} {g : S12.Address → EntryFrame} {ε : ℝ} {P : ℕ → ℝ} {A : Finset S12.Address}
    {V : ℕ → Set ChartScales}

/-- Error number n. -/
def err (ε : ℝ) (n : ℕ) : ℝ := ε / 4 * (1 / ((n : ℝ) + 1))

theorem err_pos (hε : 0 < ε) (n : ℕ) : 0 < err ε n := by unfold err; positivity

theorem err_lt (hε : 0 < ε) (n : ℕ) : 2 * err ε n < ε := by
  have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  unfold err; nlinarith

theorem err_tends (ε : ℝ) : Tendsto (err ε) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 4)
  rw [mul_zero] at this
  exact this

/-- Number n, size, marks and map. -/
abbrev Pick := ℕ × ℕ × MosaicMarks × PalmSample

/-- A sample which is close to the limit, at stage n. -/
structure Near (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (g : S12.Address → EntryFrame) (ε : ℝ) (P : ℕ → ℝ) (A : Finset S12.Address)
    (V : ℕ → Set ChartScales) (t : Pick) : Prop where
  late : t.1 ≤ t.2.1
  usable : Usable c bound (P t.2.1) t.2.2.1 t.2.2.2
  close : Close c s g (err ε t.1) ε t.2.2.2 (P t.2.1) t.2.2.1
  born : ∀ e ∈ firstLabels c A t.1, P2126.Born t.2.2.2 e.1
  near : keyScales c (P t.2.1) (keyOf c (P t.2.1) t.2.2.1 t.2.2.2) ∈ V t.1

theorem Near.tends (D : Site c s g ε P A V) {u : ℕ → Pick} (hu : Tendsto (fun i => (u i).1) atTop atTop) (h : ∀ i, Near c bound s g ε P A V (u i)) :
    Tends c bound s g ε P (fun i => (u i).2.1) (fun i => (u i).2.2.1) (fun i => (u i).2.2.2) (fun i => firstLabels c A (u i).1) (fun i => err ε (u i).1) where
  late := tendsto_atTop_mono (fun i => (h i).late) hu
  small := (err_tends ε).comp hu
  usable i := (h i).usable
  close i := (h i).close
  born i := (h i).born
  free i e he := ⟨D.named _ (mem_first.1 he).1.1, (mem_first.1 he).2⟩
  full a ha k hk := (hu.eventually_gt_atTop k).mono fun i hi => mem_first.2 ⟨⟨D.pools a ha, hi⟩, hk⟩
  near := D.basis.toHasBasis.tendsto_right_iff.2 fun n _ => (hu.eventually_ge_atTop n).mono fun i hi => D.basis.antitone hi (h i).near

/-- The labels ρ fit to the sample t. -/
def Fit (c : FiniteChartCode) (P : ℕ → ℝ) (A : Finset S12.Address) (t : Pick) (ρ : Slot → ℝ) : Prop :=
  (firstLabels c A t.1).restrict ρ ∈ Fits c (firstLabels c A t.1) t.2.2.2 (P t.2.1) t.2.2.1

/-- The labels which fit in the limit, read off one sequence of samples. -/
def Fitting (c : FiniteChartCode) (P : ℕ → ℝ) (A : Finset S12.Address) (r : ℕ → Pick) : Set (Slot → ℝ) := {ρ | ∀ᶠ n in atTop, Fit c P A (r n) ρ}

theorem Site.first (D : Site c s g ε P A V) (n : ℕ) : ∀ e ∈ firstLabels c A n, e.1 ∈ chartCallers c := fun e he => D.named _ (mem_first.1 he).1.1

theorem fit_measurable (D : Site c s g ε P A V) (t : Pick) : MeasurableSet {ρ | Fit c P A t ρ} :=
  (Finset.measurable_restrict _) (fits_set (D.first t.1) t.2.2.2 (P t.2.1) t.2.2.1)

theorem fitting_measurable (D : Site c s g ε P A V) (r : ℕ → Pick) : MeasurableSet (Fitting c P A r) := by
  have e : Fitting c P A r = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {ρ | Fit c P A (r n) ρ} := by
    ext ρ; simp [Fitting, eventually_atTop]
  rw [e]
  exact .iUnion fun N => .iInter fun n => .iInter fun _ => fit_measurable D _

/-- **All sequences of close samples agree with the first one.** -/
theorem fit_same (D : Site c s g ε P A V) {r : ℕ → Pick} (hr1 : ∀ n, (r n).1 = n) (hr : ∀ n, Near c bound s g ε P A V (r n))
    {u : ℕ → Pick} (hu : Tendsto (fun i => (u i).1) atTop atTop) (h : ∀ i, Near c bound s g ε P A V (u i)) {ρ : Slot → ℝ} (G : General c s g ρ) :
    ∀ᶠ i in atTop, (Fit c P A (u i) ρ ↔ ρ ∈ Fitting c P A r) := by
  obtain ⟨x₀, P₀, m₀, H⟩ := D.chart
  have hr2 : Tendsto (fun i => (r i).1) atTop atTop := by simp only [hr1]; exact tendsto_id
  have T := Near.tends D (u := P1893.inter r u) (by
    have := inter_tendsto hr2 hu
    rwa [show P1893.inter (fun i => (r i).1) (fun i => (u i).1) = fun i => (P1893.inter r u i).1 from (inter_comp Prod.fst r u).symm] at this)
    (inter_all (by intro i; rw [inter_even]; exact hr i) (by intro i; rw [inter_odd]; exact h i))
  have hsz : ∀ a ∈ chartCallers c, (g a).size ≠ 0 := fun a ha h0 => by
    have := D.wide a ha; rw [width, h0, zero_mul] at this; exact lt_irrefl _ this
  have key := T.settle G D.sep D.start H D.one D.large D.typ hsz
  have e2 : Tendsto (fun i : ℕ => 2 * i) atTop atTop := tendsto_atTop_mono (fun i => by change i ≤ 2 * i; omega) tendsto_id
  have e3 : Tendsto (fun i : ℕ => 2 * i + 1) atTop atTop := tendsto_atTop_mono (fun i => by change i ≤ 2 * i + 1; omega) tendsto_id
  rcases key with k | k
  · have k : ∀ᶠ i in atTop, Fit c P A (P1893.inter r u i) ρ := k
    have k1 := e2.eventually k
    have k2 := e3.eventually k
    simp only [inter_even, inter_odd] at k1 k2
    exact k2.mono fun i hi => iff_of_true hi k1
  · have k : ∀ᶠ i in atTop, ¬ Fit c P A (P1893.inter r u i) ρ := k
    have k1 := e2.eventually k
    have k2 := e3.eventually k
    simp only [inter_even, inter_odd] at k1 k2
    refine k2.mono fun i hi => iff_of_false hi fun hf => ?_
    obtain ⟨n, a1, a2⟩ := (k1.and hf).exists
    exact a1 a2

/-- Almost all labels are in general position. -/
theorem general_ae (D : Site c s g ε P A V) : ∀ᵐ ρ ∂allSeeds, General c s g ρ := by
  have := seed_prob
  have hC : (chartCallers c).Countable := (chart_finite c).countable
  have h1 : ∀ᵐ ρ ∂allSeeds, ∀ e : Slot, 0 < ρ e ∧ ρ e < 1 := ae_all_iff.2 fun e => coordinate_ae (μ := fun _ => seedLaw) e (A := fun u => 0 < u ∧ u < 1) (by
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (Measure.ae_ne volume (0:ℝ))] with u hu h0
    exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h0), hu.2⟩)
  have h2 : ∀ᵐ ρ ∂allSeeds, ∀ e : Slot, ∀ a ∈ chartCallers c, ρ e ≠ (g a).lo ∧ ρ e ≠ (g a).hi := ae_all_iff.2 fun e => (ae_ball_iff hC).2 fun a _ =>
    coordinate_ae (μ := fun _ => seedLaw) e (A := fun u => u ≠ (g a).lo ∧ u ≠ (g a).hi)
      (ae_restrict_of_ae ((Measure.ae_ne volume _).and (Measure.ae_ne volume _)))
  have h3 : ∀ᵐ ρ ∂allSeeds, ∀ e : Slot, ∀ a ∈ chartCallers c, ρ e * width g a ∉ P2020.Sums c s := ae_all_iff.2 fun e => (ae_ball_iff hC).2 fun a ha =>
    coordinate_ae (μ := fun _ => seedLaw) e (A := fun u => u * width g a ∉ P2020.Sums c s) (by
      have hz : ((fun v => v / width g a) '' P2020.Sums c s).Countable := (P2020.sums_countable c s).image _
      refine ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 (hz.measure_zero volume)).mono fun u hu hs => hu ⟨_, hs, ?_⟩)
      exact mul_div_cancel_right₀ _ (D.wide a ha).ne')
  have h4 : ∀ᵐ ρ ∂allSeeds, ∀ a ∈ chartCallers c, ∃ k, ((g a).pool,k+1) ∉ c.key.marks ∧ ρ ((g a).pool,k) ∈ Ioo (g a).lo (g a).hi :=
    (ae_ball_iff hC).2 fun a ha => by
      have hfree : ∀ᶠ k in atTop, ((g a).pool,k+1) ∉ c.key.marks := by
        have : {k | ((g a).pool,k+1) ∈ c.key.marks}.Finite := (c.key.marks.finite_toSet.image fun e => e.2 - 1).subset fun k hk => ⟨_,hk,rfl⟩
        exact Nat.cofinite_eq_atTop ▸ this.compl_mem_cofinite
      obtain ⟨N, hN⟩ := eventually_atTop.1 hfree
      have hk : Function.Injective fun n : ℕ => (((g a).pool,N+n) : Slot) := fun n m e => by
        have := congrArg Prod.snd e; simpa using this
      filter_upwards [big_hit (μ := fun _ : Slot => seedLaw) hk (fun _ => rfl) (D.arc a ha).1 (D.arc a ha).2.1 (D.arc a ha).2.2] with ρ ⟨n, hn⟩
      exact ⟨N+n, hN _ (Nat.le_add_right _ _), hn⟩
  filter_upwards [h1, h2, h3, h4] with ρ a1 a2 a3 a4
  exact ⟨a1, a2, a3, a4⟩

/-! ### Averages -/

/-- A test on the labels in T, as a test on the labels in S. -/
def lift (T S : Finset Slot) (f : (T → ℝ) × Bool → ℝ) (y : (S → ℝ) × Bool) : ℝ := f (fun e => if h : e.1 ∈ S then y.1 ⟨e.1,h⟩ else 0,y.2)

theorem lift_measurable (T S : Finset Slot) {f : (T → ℝ) × Bool → ℝ} (hf : Measurable f) : Measurable (lift T S f) := by
  refine hf.comp ((measurable_pi_iff.2 fun e => ?_).prodMk measurable_snd)
  by_cases h : e.1 ∈ S
  · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h, dite_false]; exact measurable_const

/-- What the test sees at the sample t. -/
def look (c : FiniteChartCode) (A : Finset S12.Address) (T : Finset Slot) (f : (T → ℝ) × Bool → ℝ) (t : Pick) (w : (Slot → ℝ) × ℝ) : ℝ :=
  f (fun e => if e.1 ∈ firstLabels c A t.1 then seedLabel t.2.2.2 e.1.1 (w.1 e.1) else 0,decide (w.2 < 1 / 2))

theorem restrict_law (S : Finset Slot) : (allSeeds.prod seedLaw).map (Prod.map S.restrict id) = (pool S).prod seedLaw := by
  have := seed_prob
  rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict S) measurable_id, Measure.map_id, Measure.infinitePi_map_restrict]

theorem fit_mass (D : Site c s g ε P A V) (t : Pick) : pool (firstLabels c A t.1) (Fits c (firstLabels c A t.1) t.2.2.2 (P t.2.1) t.2.2.1) =
    allSeeds {ρ | Fit c P A t ρ} := by
  have := seed_prob
  rw [pool, ← Measure.infinitePi_map_restrict (μ := fun _ : Slot => seedLaw),
    Measure.map_apply (Finset.measurable_restrict _) (fits_set (D.first t.1) _ _ _)]
  rfl

theorem big_mean (D : Site c s g ε P A V) (T : Finset Slot) {f : (T → ℝ) × Bool → ℝ} (hf : Measurable f) (t : Pick) :
    P2164.freeMean c (firstLabels c A t.1) (lift T _ f) t.2.2.2 (P t.2.1) t.2.2.1 = (allSeeds {ρ | Fit c P A t ρ}).toReal⁻¹ *
      ∫ w, ({ρ | Fit c P A t ρ} ×ˢ univ).indicator (look c A T f t) w ∂allSeeds.prod seedLaw := by
  have := seed_prob
  have hS := D.first t.1
  have hl := lift_measurable T (firstLabels c A t.1) hf
  rw [mean_eq hS hl, fit_mass D t, ← restrict_law]
  congr 1
  have hm : Measurable fun w => lift T (firstLabels c A t.1) f (seen (firstLabels c A t.1) t.2.2.2 w) :=
    hl.comp ((seen_measurable hS).comp measurable_prodMk_left)
  rw [integral_map ((Finset.measurable_restrict _).prodMap measurable_id).aemeasurable
    (hm.indicator ((fits_set hS _ _ _).prod .univ)).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun w => ?_)
  by_cases hw : Fit c P A t w.1
  · rw [indicator_of_mem (show w ∈ {ρ | Fit c P A t ρ} ×ˢ univ from ⟨hw, mem_univ _⟩)]
    dsimp only
    rw [indicator_of_mem (show Prod.map (firstLabels c A t.1).restrict id w ∈ _ ×ˢ univ from ⟨hw, mem_univ _⟩)]
    rfl
  · rw [indicator_of_notMem (show w ∉ {ρ | Fit c P A t ρ} ×ˢ univ from fun h => hw h.1)]
    dsimp only
    rw [indicator_of_notMem (show Prod.map (firstLabels c A t.1).restrict id w ∉ _ ×ˢ univ from fun h => hw h.1)]

/-- The limit of the averages. -/
def limitMean (c : FiniteChartCode) (P : ℕ → ℝ) (A : Finset S12.Address) (r : ℕ → Pick) (T : Finset Slot) (f : (T → ℝ) × Bool → ℝ) : ℝ :=
  (allSeeds (Fitting c P A r)).toReal⁻¹ * ∫ w, (Fitting c P A r ×ˢ univ).indicator (fun w : (Slot → ℝ) × ℝ => f (fun e => w.1 e.1,decide (w.2 < 1 / 2))) w
    ∂allSeeds.prod seedLaw

section
variable (D : Site c s g ε P A V) {r : ℕ → Pick} (hr1 : ∀ n, (r n).1 = n) (hr : ∀ n, Near c bound s g ε P A V (r n))
    {u : ℕ → Pick} (hu : Tendsto (fun i => (u i).1) atTop atTop) (h : ∀ i, Near c bound s g ε P A V (u i))
include D hr1 hr hu h

/-- The mass of the labels which fit. -/
theorem mass_tends : Tendsto (fun i => (allSeeds {ρ | Fit c P A (u i) ρ}).toReal) atTop (𝓝 (allSeeds (Fitting c P A r)).toReal) := by
  have := seed_prob
  have e : ∀ B : Set (Slot → ℝ), MeasurableSet B → (allSeeds B).toReal = ∫ ρ, B.indicator (fun _ => (1:ℝ)) ρ ∂allSeeds := fun B hB => by
    rw [integral_indicator hB]; simp [measureReal_def]
  rw [e _ (fitting_measurable D r)]
  simp only [e _ (fit_measurable D _)]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun i => ((measurable_const).indicator (fit_measurable D _)).aestronglyMeasurable)
    (integrable_const _) (fun i => .of_forall fun ρ => (norm_indicator_le_norm_self _ _).trans (by simp)) ?_
  filter_upwards [general_ae D] with ρ hρ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [fit_same D hr1 hr hu h hρ] with i hi
  by_cases q : ρ ∈ Fitting c P A r
  · rw [indicator_of_mem q, indicator_of_mem (show ρ ∈ {ρ | Fit c P A (u i) ρ} from hi.2 q)]
  · rw [indicator_of_notMem q, indicator_of_notMem (show ρ ∉ {ρ | Fit c P A (u i) ρ} from fun k => q (hi.1 k))]

/-- **The averages converge.** -/
theorem mean_tends (h0 : allSeeds (Fitting c P A r) ≠ 0) (T : Finset Slot) (hT : ∀ e ∈ T, e.1 ∈ A ∧ (e.1,e.2+1) ∉ c.key.marks)
    (f : ((T → ℝ) × Bool) →ᵇ ℝ) :
    Tendsto (fun i => P2164.freeMean c (firstLabels c A (u i).1) (lift T _ f) (u i).2.2.2 (P (u i).2.1) (u i).2.2.1) atTop (𝓝 (limitMean c P A r T f)) := by
  have := seed_prob
  simp only [big_mean D T f.continuous.measurable, limitMean]
  refine ((mass_tends D hr1 hr hu h).inv₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩)).mul ?_
  have hin : ∀ᶠ i in atTop, ∀ e ∈ T, e ∈ firstLabels c A (u i).1 := (Filter.eventually_all_finset T).2 fun e he =>
    (hu.eventually_gt_atTop e.2).mono fun i hi => mem_first.2 ⟨⟨(hT e he).1, hi⟩, (hT e he).2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hin
  have hlab : ∀ᵐ ρ ∂allSeeds, ∀ e ∈ T, Tendsto (fun i => seedLabel (u i).2.2.2 e.1 (ρ e)) atTop (𝓝 (ρ e)) := by
    refine (ae_ball_iff T.countable_toSet).2 fun e he => coordinate_ae (μ := fun _ => seedLaw) e
      (A := fun v => Tendsto (fun i => seedLabel (u i).2.2.2 e.1 v) atTop (𝓝 v)) ?_
    have := seeds_converge (c := c) (s := s) (g := g) (ε := ε) (η := fun i => err ε (u (i+N)).1) (x := fun i => (u (i+N)).2.2.2)
      (P := fun i => P (u (i+N)).2.1) (m := fun i => (u (i+N)).2.2.1) (a := e.1) (fun i => (h _).close)
      ((err_tends ε).comp (hu.comp (tendsto_add_atTop_nat N))) (D.named _ (hT e he).1)
      (fun i => (h _).born e (hN _ (Nat.le_add_left _ _) e he)) e.2
    filter_upwards [this] with v hv
    exact (tendsto_add_atTop_iff_nat N).1 hv.2
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun i => ?_) (integrable_const _)
    (fun i => .of_forall fun w => (norm_indicator_le_norm_self _ _).trans (f.norm_coe_le_norm _)) ?_
  · have hd : Measurable fun u : ℝ => decide (u < 1 / 2) := measurable_to_bool (by
      convert measurableSet_Iio (a := (1:ℝ)/2) using 1
      ext u; simp)
    refine Measurable.aestronglyMeasurable (Measurable.indicator (f.continuous.measurable.comp ((measurable_pi_iff.2 fun e => ?_).prodMk
      (hd.comp measurable_snd))) ((fit_measurable D _).prod .univ))
    by_cases he : e.1 ∈ firstLabels c A (u i).1
    · simp only [he, ite_true]; exact (seedLabel_measurable _ _).comp ((measurable_pi_apply _).comp measurable_fst)
    · simp only [he, ite_false]; exact measurable_const
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((general_ae D).and hlab)] with w ⟨hw, hl⟩
    have h1 : Tendsto (fun i => look c A T f (u i) w) atTop (𝓝 (f (fun e => w.1 e.1,decide (w.2 < 1 / 2)))) := by
      refine (f.continuous.tendsto _).comp ((tendsto_pi_nhds.2 fun e => ?_).prodMk_nhds tendsto_const_nhds)
      refine (hl e.1 e.2).congr' ?_
      filter_upwards [hin] with i hi
      rw [ite_eq_left (hi _ e.2)]
    by_cases q : w.1 ∈ Fitting c P A r
    · rw [indicator_of_mem (show w ∈ Fitting c P A r ×ˢ univ from ⟨q, mem_univ _⟩)]
      refine h1.congr' ?_
      filter_upwards [fit_same D hr1 hr hu h hw] with i hi
      rw [indicator_of_mem (show w ∈ {ρ | Fit c P A (u i) ρ} ×ˢ univ from ⟨hi.2 q, mem_univ _⟩)]
    · rw [indicator_of_notMem (show w ∉ Fitting c P A r ×ˢ univ from fun k => q k.1)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [fit_same D hr1 hr hu h hw] with i hi
      rw [indicator_of_notMem (show w ∉ {ρ | Fit c P A (u i) ρ} ×ˢ univ from fun k => q (hi.1 k.1))]

end

/-- From sequences to all samples of late stages. -/
theorem uniform {K : Pick → Prop} (hK : ∀ u : ℕ → Pick, Tendsto (fun i => (u i).1) atTop atTop → (∀ i, Near c bound s g ε P A V (u i)) → ∃ i, K (u i)) :
    ∃ N, ∀ t : Pick, N ≤ t.1 → Near c bound s g ε P A V t → K t := by
  by_contra hno
  push Not at hno
  choose u h1 h2 h3 using hno
  obtain ⟨i, hi⟩ := hK u (tendsto_atTop_mono h1 tendsto_id) h2
  exact h3 i hi

end CriticalFK.P2126
#print axioms CriticalFK.P2126.mean_tends
#print axioms CriticalFK.P2126.uniform
