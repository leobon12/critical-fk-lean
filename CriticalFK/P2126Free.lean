import CriticalFK.P2126Limit
import CriticalFK.P2126Balance
import CriticalFK.P2126World

/-! P2126: the limit law of the free labels and of the central coin given one key, for the corrected law at every size (`P2164.Gap1`): uniform labels
which are conditioned to fit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192 P1893 P2164

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}
  {bound : ℕ} {s : ChartScales} {g : S12.Address → EntryFrame} {ε : ℝ} {P : ℕ → ℝ} {A : Finset S12.Address} {V : ℕ → Set ChartScales}

theorem surely_late (N : ℕ) {A : ℕ → Prop} (hA : ∀ j ≥ N, A j) : Surely p c bound s fun j _ => A j := fun κ _ => by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with j hj
  simp [hA j hj]

/-- What holds surely holds somewhere. -/
theorem surely_exists (h : IsBlockExtraction p F L) {κ : ℕ → RawChartKey c} (hκ : AlongKeys p c bound s κ) {A : ℕ → Ω × MosaicMarks → Prop}
    (hA : Surely p c bound s A) : ∃ j z, A j z := by
  obtain ⟨N, hN⟩ := given_probability (finite_law h c bound) hκ
  obtain ⟨j, h1, h2⟩ := (((hA κ hκ).eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop N)).exists
  have := hN j h2
  by_contra hno
  push Not at hno
  have : {z | ¬ A j z} = univ := eq_univ_of_forall fun z => hno j z
  rw [this, measure_univ] at h1
  exact lt_irrefl _ h1

/-- The marked labels, in one sample. -/
def pick (p : PrimaryData Ω) (n j : ℕ) (z : Ω × MosaicMarks) : Pick := (n,j,z.2,p.finite j z.1)

/-- The limit law on all slots. -/
def slotLaw (G : Set (Slot → ℝ)) : Measure ((Slot → ℝ) × Bool) := (allSeeds[|G]).prod fairCoin

theorem limitMean_eq (D : Site c s g ε P A V) (r : ℕ → Pick) (T : Finset Slot) (f : ((T → ℝ) × Bool) →ᵇ ℝ) :
    limitMean c P A r T f = ∫ x, f (fun e => x.1 e.1,x.2) ∂slotLaw (Fitting c P A r) := by
  have := seed_prob
  have := fair_prob
  have hG := fitting_measurable D r
  have hd : Measurable fun u : ℝ => decide (u < 1 / 2) := measurable_to_bool (by
    convert measurableSet_Iio (a := (1:ℝ)/2) using 1
    ext u; simp)
  have hf : Measurable fun x : (Slot → ℝ) × Bool => f (fun e : T => x.1 e.1,x.2) :=
    f.continuous.measurable.comp ((measurable_pi_iff.2 fun e => (measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)
  have e1 : slotLaw (Fitting c P A r) = ((allSeeds[|Fitting c P A r]).prod seedLaw).map (Prod.map id fun u => decide (u < 1 / 2)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hd, Measure.map_id]; rfl
  rw [e1, integral_map (measurable_id.prodMap hd).aemeasurable hf.aestronglyMeasurable, ProbabilityTheory.cond, Measure.prod_smul_left,
    integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, limitMean, integral_indicator (hG.prod .univ)]
  congr 2
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- The limit law of the free labels and of the coin: absolutely continuous to independent uniform labels. -/
structure FreeLimit (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales) (place : S12.Address → ℕ → ℝ)
    (Λ : Measure ((Slot → ℝ) × Bool)) : Prop where
  prob : IsProbabilityMeasure Λ
  ac : Λ ≪ bigLaw fun _ : Slot => seedLaw
  apart : ∀ a, PoolLives p c bound s a → ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place a k = place a l → k = l
  marked : ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∈ c.key.marks → ∀ ε : ℝ, 0 < ε →
    Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - place a k| < ε
  free : ∀ κ, AlongKeys p c bound s κ → ∀ S : Finset Slot, (∀ e ∈ S, PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∉ c.key.marks) →
    ∀ f : ((S → ℝ) × Bool) →ᵇ ℝ, Tendsto (fun j => ∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1))
      ∂givenKey p c bound j (κ j)) atTop (𝓝 (∫ x, f (fun e => x.1 e.1,x.2) ∂Λ))

/-- **The limit law of the free labels and of the coin.** -/
theorem free_limit (h : IsBlockExtraction p F L) (B : BorelReads) (hP : ∀ᶠ j in atTop, P j = p.scale j) (D : Site c s g ε P A V)
    (hA : ∀ a, a ∈ A ↔ PoolLives p c bound s a)
    (hg : ∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a))
    (hclose : ∀ η : ℝ, 0 < η → 2 * η < ε → Surely p c bound s fun j z => Close c s g η ε (p.finite j z.1) (p.scale j) z.2)
    (huse : Surely p c bound s fun j z => Usable c bound (p.scale j) z.2 (p.finite j z.1))
    (hmass : ∃ ε : ℝ, 0 < ε ∧ ∀ N, ∃ n ≥ N, ¬ Surely p c bound s fun j z => (∀ e ∈ firstLabels c A n, P2126.Born (p.finite j z.1) e.1) ∧
        pool (firstLabels c A n) (Fits c (firstLabels c A n) (p.finite j z.1) (p.scale j) z.2) < ENNReal.ofReal ε)
    (hap : ∀ a ∈ chartCallers c, ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place c s g a k = place c s g a l → k = l)
    (hk : ∃ κ, AlongKeys p c bound s κ) : ∃ Λ, FreeLimit p c bound s (place c s g) Λ := by
  have := seed_prob
  have := fair_prob
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hP
  -- samples of every stage
  have near : ∀ n, Surely p c bound s fun j z => Near c bound s g ε P A V (pick p n j z) := by
    intro n
    have a1 : Surely p c bound s fun j z => ∀ e ∈ firstLabels c A n, P2126.Born (p.finite j z.1) e.1 :=
      surely_all (firstLabels c A n).finite_toSet fun e he => born_surely h ((hA _).1 (mem_first.1 he).1.1)
    have a2 : Surely p c bound s fun j z => finiteScales c (p.finite j z.1) (p.scale j) z.2 ∈ V n :=
      surely_of_key h D.sep B (T := fun _ _ => True) (fun _ => .of_forall fun _ => trivial) fun σ hσ => by
        filter_upwards [hσ (D.basis.mem n)] with j hj z _ _ hz
        rw [hz]; exact hj
    have a3 : Surely p c bound s fun j _ => n ≤ j ∧ P j = p.scale j :=
      surely_late (max n j₀) fun j hj => ⟨(le_max_left _ _).trans hj, hj₀ j ((le_max_right _ _).trans hj)⟩
    refine ((((a1.and a2).and a3).and huse).and (hclose _ (err_pos D.pos n) (err_lt D.pos n))).mono fun j z ⟨⟨⟨⟨b1, b2⟩, b3, b4⟩, b5⟩, b6⟩ => ?_
    refine ⟨b3, ?_, ?_, b1, ?_⟩
    · change Usable c bound (P j) z.2 (p.finite j z.1); rw [b4]; exact b5
    · change Close c s g (err ε n) ε (p.finite j z.1) (P j) z.2; rw [b4]; exact b6
    · change keyScales c (P j) (rawChartKey c (p.finite j z.1) (P j) z.2) ∈ V n
      rw [b4, P562.KeyScalesExact_of c _ _ _ D.sep b5.real]; exact b2
  have hr : ∀ n, ∃ t : Pick, t.1 = n ∧ Near c bound s g ε P A V t := fun n => by
    obtain ⟨κ, hκ⟩ := hk
    obtain ⟨j, z, hz⟩ := surely_exists h hκ (near n)
    exact ⟨_, rfl, hz⟩
  choose r hr1 hr2 using hr
  set G := Fitting c P A r with hG
  have hGm : MeasurableSet G := fitting_measurable D r
  -- the mass is positive
  have h0 : allSeeds G ≠ 0 := by
    intro h0
    obtain ⟨δ, hδ, hno⟩ := hmass
    obtain ⟨N, hN⟩ := uniform (c := c) (bound := bound) (s := s) (g := g) (ε := ε) (P := P) (A := A) (V := V)
      (K := fun t => (allSeeds {ρ | Fit c P A t ρ}).toReal < δ) fun u hu h => by
        have := mass_tends D hr1 hr2 hu h
        rw [← hG, h0, ENNReal.toReal_zero] at this
        exact (this.eventually (gt_mem_nhds hδ)).exists
    obtain ⟨n, hn, hno⟩ := hno N
    refine hno (((near n).and (surely_late j₀ hj₀)).mono fun j z ⟨b1, b2⟩ => ⟨b1.born, ?_⟩)
    have b3 := hN _ hn b1
    rw [← fit_mass D] at b3
    change (pool (firstLabels c A n) (Fits c (firstLabels c A n) (p.finite j z.1) (P j) z.2)).toReal < δ at b3
    rw [b2] at b3
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 b3
  have hcp : IsProbabilityMeasure (allSeeds[|G]) := cond_isProbabilityMeasure h0
  have hΛ : IsProbabilityMeasure (slotLaw G) := by unfold slotLaw; infer_instance
  refine ⟨slotLaw G, hΛ, Measure.AbsolutelyContinuous.prod cond_absolutelyContinuous .rfl, fun a ha => hap a ha.1,
    fun a ha k hk ε hε => surely_place h D.sep B hg ha.1 hk hε, ?_⟩
  intro κ hκ T hT
  have hT' : ∀ e ∈ T, e.1 ∈ A ∧ (e.1,e.2+1) ∉ c.key.marks := fun e he => ⟨(hA _).2 (hT e he).1, (hT e he).2⟩
  let I : ((T → ℝ) × Bool →ᵇ ℝ) → ℝ := fun f => ∫ x, f (fun e => x.1 e.1,x.2) ∂slotLaw G
  have small : ∀ f : (T → ℝ) × Bool →ᵇ ℝ, (∀ y, |f y| ≤ 1) → Tendsto (fun j => ∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1))
      ∂givenKey p c bound j (κ j)) atTop (𝓝 (I f)) := by
    intro f hf
    have hI : |I f| ≤ 1 := by
      have := norm_integral_le_of_norm_le_const (f := fun x : (Slot → ℝ) × Bool => f (fun e : T => x.1 e.1,x.2)) (μ := slotLaw G) (C := 1)
        (.of_forall fun x => hf _)
      simpa using this
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    obtain ⟨N₁, h1⟩ := uniform (c := c) (bound := bound) (s := s) (g := g) (ε := ε) (P := P) (A := A) (V := V)
      (K := fun t => |P2164.freeMean c (firstLabels c A t.1) (lift T _ f) t.2.2.2 (P t.2.1) t.2.2.1 - I f| < δ / 2) fun u hu h => by
        have := mean_tends D hr1 hr2 hu h h0 T hT' f
        rw [limitMean_eq D] at this
        obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 this (δ / 2) (half_pos hδ)).exists
        exact ⟨i, by rw [Real.dist_eq] at hi; exact hi⟩
    -- a late stage which contains all labels of the test
    set n := max N₁ (T.sup Prod.snd + 1) with hn
    set S := firstLabels c A n with hS
    have hTS : ∀ e ∈ T, e ∈ S := fun e he => mem_first.2 ⟨⟨(hT' e he).1, by
      have := Finset.le_sup (f := Prod.snd) he
      omega⟩, (hT' e he).2⟩
    have hF : ∀ e ∈ S, Free c e := fun e he => ⟨D.named _ (mem_first.1 he).1.1, (mem_first.1 he).2⟩
    let φ : (S → ℝ) × Bool → ℝ := lift T S f
    have hφ : ∀ j (z : Ω × MosaicMarks), φ (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1)) =
        f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1)) := fun j z => by
      refine congrArg f (Prod.ext (funext fun e => ?_) rfl)
      simp only [hTS _ e.2, dite_true]
    have hborn : Surely p c bound s fun j z => ∀ e ∈ S, P2126.Born (p.finite j z.1) e.1 := (near n).mono fun j z b => b.born
    have hgood : Surely p c bound s fun j z => |P2164.freeMean c S φ (p.finite j z.1) (p.scale j) z.2 - I f| < δ / 2 :=
      ((near n).and (surely_late j₀ hj₀)).mono fun j z ⟨b1, b2⟩ => by
        have := h1 _ (le_max_left _ _) b1
        rw [← b2]; exact this
    have r1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hborn κ hκ)
    have r2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hgood κ hκ)
    obtain ⟨N,hN⟩ := given_probability (finite_law h c bound) hκ
    filter_upwards [r1.eventually (gt_mem_nhds (show (0:ℝ≥0∞).toReal < δ / 8 by simpa using hδ)),
      r2.eventually (gt_mem_nhds (show (0:ℝ≥0∞).toReal < δ / 8 by simpa using hδ)), eventually_ge_atTop N] with j j1 j2 j3
    have := hN j j3
    obtain ⟨m1,m2⟩ := P2164.Gap1_repaired Ω p F L h c D.sep D.start bound j (κ j) S hF φ (lift_measurable T S f.continuous.measurable) fun y => hf _
    have m3 := mean_bound (μ := givenKey p c bound j (κ j)) (G := fun z => P2164.freeMean c S φ (p.finite j z.1) (p.scale j) z.2)
      (m1.comp (((h.1.1.2.1 j).2.1.comp measurable_fst).prodMk measurable_snd)) (fun z => mean_le (fun e he => (hF e he).1) (fun y => hf _) _ _ _) hI (half_pos hδ)
    simp only [Function.comp_apply] at j1 j2
    simp only [hφ] at m2
    rw [Real.dist_eq]
    refine (abs_sub_le _ (∫ z, P2164.freeMean c S φ (p.finite j z.1) (p.scale j) z.2 ∂givenKey p c bound j (κ j)) _).trans_lt ?_
    linarith
  intro f
  have hC : 0 < ‖f‖ + 1 := by positivity
  have h1 := (small ((‖f‖ + 1)⁻¹ • f) fun y => by
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hC), inv_mul_le_iff₀ hC, mul_one]
    exact (f.norm_coe_le_norm y).trans (by linarith)).const_mul (‖f‖ + 1)
  simpa only [I, BoundedContinuousFunction.smul_apply, smul_eq_mul, integral_const_mul, mul_inv_cancel_left₀ hC.ne'] using h1

end CriticalFK.P2126
#print axioms CriticalFK.P2126.free_limit
