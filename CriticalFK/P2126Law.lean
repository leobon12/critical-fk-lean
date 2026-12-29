import CriticalFK.P2126Apart
import CriticalFK.P2126Weak

/-! P2126: the limit law of the free labels and of the central coin given one key, from the exact law at every size. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales}

theorem born_surely (h : IsBlockExtraction p F L) {a : S12.Address} (ha : PoolLives p c bound s a) :
    Surely p c bound s fun j z => Born (p.finite j z.1) a := by
  obtain ⟨-,δ,hδ,h1⟩ := ha
  refine (h1.and (surely_large h 0)).mono fun j z ⟨⟨d,h2,h3,h4⟩,hP⟩ => ⟨d,h2,h3,?_⟩
  exact_mod_cast (mul_pos hδ hP).trans_le h4

/-- **The free seeds have positive mass in the limit.** -/
theorem holes_mass (g2 : ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (e : S12.Address × ℕ) (ε : ℝ), Free c e → 0 < ε →
      finiteChartMeasure p c bound j {z | Born (p.finite j z.1) e.1 ∧ seedLaw (freeSeeds c (p.finite j z.1) e.1 e.2) < ENNReal.ofReal ε} ≤ C * ENNReal.ofReal ε)
    (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) :
    ∀ᵐ s ∂scaleLaw p L c bound, ∀ g : S12.Address → EntryFrame, (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) →
      ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∉ c.key.marks → seedLaw (holes c s g a k)ᶜ ≠ 0 := by
  obtain ⟨C,hC,g2⟩ := g2
  have := seed_prob
  let T : S12.Address → ℕ → Set ChartScales := fun a k => {s | ∃ g : S12.Address → EntryFrame,
    (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) ∧ PoolLives p c bound s a ∧ seedLaw (holes c s g a k)ᶜ = 0}
  suffices hT : ∀ a k, (a,k+1) ∉ c.key.marks → ∀ᵐ s ∂scaleLaw p L c bound, s ∉ T a k by
    have h1 : ∀ᵐ s ∂scaleLaw p L c bound, ∀ a k, (a,k+1) ∉ c.key.marks → s ∉ T a k :=
      ae_all_iff.2 fun a => ae_all_iff.2 fun k => by
        by_cases hk : (a,k+1) ∈ c.key.marks
        · exact .of_forall fun s h => absurd hk h
        · exact (hT a k hk).mono fun s h _ => h
    filter_upwards [h1] with s hs g hg a ha k hk h0
    exact hs a k hk ⟨g,hg,ha,h0⟩
  intro a k hk
  by_cases ha : a ∈ chartCallers c
  swap
  · exact .of_forall fun s ⟨g,_,h2,_⟩ => ha h2.1
  refine rare_null h hc B bound (A := fun ε j z => Born (p.finite j z.1) a ∧ seedLaw (freeSeeds c (p.finite j z.1) a k) < ENNReal.ofReal ε)
    ?_ hC fun ε hε => .of_forall fun j => g2 j (a,k) ε ⟨ha,hk⟩ hε
  rintro s ⟨g,hg,hl,h0⟩ ε hε
  obtain ⟨ε0,h1,h2⟩ := close_surely h hc B hg
  obtain ⟨η,h3,h4,h5⟩ := mass_near (c := c) (s := s) (g := g) h1 ha k hε
  refine ((h2 η h3 h4).and (born_surely h hl)).mono fun j z ⟨h6,h7⟩ => ⟨h7,?_⟩
  have h8 := h5 _ _ _ h6 h7
  rw [measureReal_def (s := (holes c s g a k)ᶜ), h0, ENNReal.toReal_zero, sub_zero, abs_of_nonneg measureReal_nonneg, measureReal_def] at h8
  exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h8

theorem freeMean_le (S : Finset (S12.Address × ℕ)) {f : (S → ℝ) × Bool → ℝ} (hf : ∀ y, |f y| ≤ 1) (x : PalmSample) : |freeMean c S f x| ≤ 1 := by
  have := seed_prob
  have := fair_prob
  have hz : ∀ e : S, IsZeroOrProbabilityMeasure (freeLaw c x e.1.1 e.1.2) := fun e => by unfold freeLaw; infer_instance
  have h1 := norm_integral_le_of_norm_le_const (f := f) (μ := (Measure.pi fun e : S => freeLaw c x e.1.1 e.1.2).prod fairCoin) (C := 1) (.of_forall hf)
  refine h1.trans ?_
  rw [one_mul, measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := fairCoin), mul_one, Measure.pi_univ]
  exact Finset.prod_le_one' fun e _ => prob_le_one

theorem mean_bound {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {G : Z → ℝ} (hG : Measurable G) (h1 : ∀ z, |G z| ≤ 1) {I δ : ℝ}
    (hI : |I| ≤ 1) (hδ : 0 < δ) : |∫ z, G z ∂μ - I| ≤ δ + 2 * (μ {z | ¬ |G z - I| < δ}).toReal := by
  have hm : MeasurableSet {z | ¬ |G z - I| < δ} := (measurableSet_lt (hG.sub_const I).abs measurable_const).compl
  have hi : Integrable G μ := .of_bound hG.aestronglyMeasurable 1 (.of_forall h1)
  have e : ∫ z, G z ∂μ - I = ∫ z, (G z - I) ∂μ := by rw [integral_sub hi (integrable_const _)]; simp
  rw [e]
  refine (abs_integral_le_integral_abs).trans ?_
  have h2 : ∫ z, |G z - I| ∂μ ≤ ∫ z, (δ + {z | ¬ |G z - I| < δ}.indicator (fun _ => (2:ℝ)) z) ∂μ := by
    refine integral_mono (hi.sub (integrable_const _)).abs ((integrable_const _).add ((integrable_const _).indicator hm)) fun z => ?_
    by_cases hz : |G z - I| < δ
    · simp only [indicator_of_notMem (show z ∉ {z | ¬ |G z - I| < δ} from fun h => h hz)]; linarith
    · simp only [indicator_of_mem (show z ∈ {z | ¬ |G z - I| < δ} from hz)]
      have := (abs_sub (G z) I).trans (add_le_add (h1 z) hI)
      linarith
  refine h2.trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm), integral_indicator_const _ hm]
  simp [measureReal_def, mul_comm]

/-- Laws of the labels in the limit. -/
def limitLaw (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (g : S12.Address → EntryFrame) (a : S12.Address) (k : ℕ) : Measure ℝ :=
  if PoolLives p c bound s a ∧ (a,k+1) ∉ c.key.marks then seedLaw[|(holes c s g a k)ᶜ] else seedLaw

/-- **The limit law of the free labels and of the coin.** -/
theorem label_limit (B : BorelReads) (h : IsBlockExtraction p F L) (hc : c.Separable)
    (g1 : ∀ (bound j : ℕ) (κ : RawChartKey c) (S : Finset (S12.Address × ℕ)),
      (∀ e ∈ S, Free c e) → ∀ f : (S → ℝ) × Bool → ℝ, Measurable f → (∀ y, |f y| ≤ 1) → Measurable (freeMean c S f) ∧
        |∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1)) ∂givenKey p c bound j κ -
          ∫ z, freeMean c S f (p.finite j z.1) ∂givenKey p c bound j κ| ≤ 2 * (givenKey p c bound j κ {z | ¬ ∀ e ∈ S, Born (p.finite j z.1) e.1}).toReal)
    {g : S12.Address → EntryFrame} (hg : ∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a))
    (hmass : ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∉ c.key.marks → seedLaw (holes c s g a k)ᶜ ≠ 0)
    (hap : ∀ a ∈ chartCallers c, ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place c s g a k = place c s g a l → k = l) :
    LabelLimit p c bound s (place c s g) (limitLaw p c bound s g) := by
  have := seed_prob
  have := fair_prob
  have hac : ∀ a k, limitLaw p c bound s g a k ≪ seedLaw := fun a k => by
    unfold limitLaw; split_ifs
    · exact cond_absolutelyContinuous
    · exact .rfl
  have hprob : ∀ a k, IsProbabilityMeasure (limitLaw p c bound s g a k) := fun a k => by
    unfold limitLaw; split_ifs with hk
    · exact cond_isProbabilityMeasure (hmass a hk.1 k hk.2)
    · infer_instance
  refine ⟨hprob,fun a k u => hac a k ?_,fun a k => hac a k ?_,fun a => ?_,fun a ha => hap a ha.1,fun a ha k hk ε hε => surely_place h hc B hg ha.1 hk hε,?_⟩
  · exact Measure.restrict_le_self.absolutelyContinuous (by simp)
  · rw [seedLaw, Measure.restrict_apply measurableSet_Icc.compl]
    convert measure_empty (μ := volume)
    ext u; simp only [mem_inter_iff, mem_compl_iff, mem_Icc, mem_Ico, mem_empty_iff_false, iff_false]
    rintro ⟨h1,h2,h3⟩
    exact h1 ⟨h2,h3.le⟩
  · obtain ⟨K,hK⟩ := ((chart_finite c).image (aim c s g)).bddAbove
    filter_upwards [eventually_ge_atTop K] with k hk
    have : holes c s g a k = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      simp only [holes, mem_iUnion, mem_ofPred_eq, exists_prop] at hu
      obtain ⟨b,⟨h1,-,h2⟩,-⟩ := hu
      have := hK (mem_image_of_mem _ h1.chart)
      omega
    unfold limitLaw
    split_ifs
    · rw [this, compl_empty, cond_univ]
    · rfl
  intro κ hκ S hS
  let I : ((S → ℝ) × Bool →ᵇ ℝ) → ℝ := fun f => ∫ y, f y ∂(Measure.pi fun e : S => limitLaw p c bound s g e.1.1 e.1.2).prod fairCoin
  have small : ∀ f : (S → ℝ) × Bool →ᵇ ℝ, (∀ y, |f y| ≤ 1) → Tendsto (fun j => ∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1))
      ∂givenKey p c bound j (κ j)) atTop (𝓝 (I f)) := by
    intro f hf
    have hI : |I f| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (f := f) (μ := (Measure.pi fun e : S => limitLaw p c bound s g e.1.1 e.1.2).prod fairCoin) (C := 1) (.of_forall hf)
      simpa using this
    have e : (fun e : S => limitLaw p c bound s g e.1.1 e.1.2) = fun e : S => seedLaw[|(holes c s g e.1.1 e.1.2)ᶜ] := by
      funext e; unfold limitLaw; rw [ite_eq_left (hS _ e.2)]
    have hborn : Surely p c bound s fun j z => ∀ e ∈ S, Born (p.finite j z.1) e.1 :=
      surely_all S.finite_toSet fun e he => born_surely h (hS e he).1
    obtain ⟨ε0,h1,h2⟩ := close_surely h hc B hg
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨η,h3,h4,h5⟩ := mean_near (c := c) (s := s) (g := g) h1 S (fun e he => (hS e he).1.1) (fun e he => hmass _ (hS e he).1 _ (hS e he).2) f
      (half_pos hδ)
    rw [← e] at h5
    have hgood : Surely p c bound s fun j z => |freeMean c S f (p.finite j z.1) - I f| < δ / 2 :=
      ((h2 η h3 h4).and hborn).mono fun j z ⟨h6,h7⟩ => h5 _ _ _ h6 h7
    have r1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hborn κ hκ)
    have r2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hgood κ hκ)
    obtain ⟨N,hN⟩ := given_probability (finite_law h c bound) hκ
    filter_upwards [r1.eventually (gt_mem_nhds (show (0:ℝ≥0∞).toReal < δ / 8 by simpa using hδ)),
      r2.eventually (gt_mem_nhds (show (0:ℝ≥0∞).toReal < δ / 8 by simpa using hδ)), eventually_ge_atTop N] with j j1 j2 j3
    have := hN j j3
    obtain ⟨m1,m2⟩ := g1 bound j (κ j) S (fun e he => ⟨(hS e he).1.1,(hS e he).2⟩) f f.continuous.measurable hf
    have m3 := mean_bound (μ := givenKey p c bound j (κ j)) (G := fun z => freeMean c S f (p.finite j z.1))
      (m1.comp ((h.1.1.2.1 j).2.1.comp measurable_fst)) (fun z => freeMean_le S hf _) hI (half_pos hδ)
    simp only [Function.comp_apply] at j1 j2
    rw [Real.dist_eq]
    refine (abs_sub_le _ (∫ z, freeMean c S f (p.finite j z.1) ∂givenKey p c bound j (κ j)) _).trans_lt ?_
    linarith
  intro f
  have hC : 0 < ‖f‖ + 1 := by positivity
  have h1 := (small ((‖f‖ + 1)⁻¹ • f) fun y => by
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]
    exact (f.norm_coe_le_norm y).trans (by linarith)).const_mul (‖f‖ + 1)
  simpa only [I, BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul, mul_inv_cancel_left₀ hC.ne'] using h1

#print axioms label_limit
#print axioms holes_mass
end CriticalFK.P2126
