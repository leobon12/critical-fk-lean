import CriticalFK.P1302Tape
import CriticalFK.P1160Conv
import CriticalFK.P1311Birth
import CriticalFK.P1681Prob

/-! P1688: one seed drawn again. The two finite laws do not change; so an event which asks one seed to be near finitely many places
has small probability, if the places and the key of the seed do not read this seed. Then the step from all sizes to the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1688
open I01 P562

/-- The sample with a new value `r` of the seed `κ`. -/
def redraw (κ : SeedKey) (x : PalmSample) (r : ℝ) : PalmSample := P1302.setTape x (Function.update (palmTape x) κ r)

theorem redraw_back (κ : SeedKey) (x : PalmSample) (r : ℝ) : redraw κ (redraw κ x r) (palmTape x κ) = x := by
  have h : Function.update (Function.update (palmTape x) κ r) κ (palmTape x κ) = palmTape x := by simp
  change P1302.setTape x (Function.update (Function.update (palmTape x) κ r) κ (palmTape x κ)) = x
  rw [h]; rfl

theorem update_measurable (κ : SeedKey) : Measurable fun z : Seeds × ℝ => (Function.update z.1 κ z.2 : Seeds) := by
  refine measurable_pi_iff.2 fun i => ?_
  by_cases h : i = κ
  · have e : (fun z : Seeds × ℝ => (Function.update z.1 κ z.2 : Seeds) i) = fun z => z.2 := funext fun z => by rw [h]; exact Function.update_self ..
    rw [e]; exact measurable_snd
  · have e : (fun z : Seeds × ℝ => (Function.update z.1 κ z.2 : Seeds) i) = fun z => z.1 i := funext fun z => Function.update_of_ne h ..
    rw [e]; exact (measurable_pi_apply i).comp measurable_fst

theorem update_law (κ : SeedKey) : (seedsLaw.prod seedLaw).map (fun z : Seeds × ℝ => Function.update z.1 κ z.2) = seedsLaw := by
  have hm := update_measurable κ
  apply Measure.eq_infinitePi
  intro s t ht
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hs : κ ∈ s
  · have e : (fun z : Seeds × ℝ => Function.update z.1 κ z.2) ⁻¹' (s : Set _).pi t = ((s.erase κ : Finset SeedKey) : Set SeedKey).pi t ×ˢ t κ := by
      ext ⟨u, r⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_erase]
      constructor
      · exact fun h => ⟨fun i hi => by simpa [Function.update_of_ne hi.1] using h i hi.2, by simpa using h κ hs⟩
      · rintro ⟨h1, h2⟩ i hi
        by_cases hk : i = κ
        · subst hk; simpa using h2
        · simpa [Function.update_of_ne hk] using h1 i ⟨hk, hi⟩
    rw [e, Measure.prod_prod, seedsLaw, Measure.infinitePi_pi _ (fun i _ => ht i), mul_comm, Finset.mul_prod_erase s (fun i => seedLaw (t i)) hs]
  · have e : (fun z : Seeds × ℝ => Function.update z.1 κ z.2) ⁻¹' (s : Set _).pi t = (s : Set SeedKey).pi t ×ˢ univ := by
      ext ⟨u, r⟩
      simp only [mem_preimage, Set.mem_pi, mem_prod, mem_univ, and_true, Finset.mem_coe]
      refine forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (by rintro rfl; exact hs hi)]
    rw [e, Measure.prod_prod, seedsLaw, Measure.infinitePi_pi _ (fun i _ => ht i), measure_univ, mul_one]

theorem redraw_measurable (κ : SeedKey) : Measurable fun z : PalmSample × ℝ => redraw κ z.1 z.2 := by
  exact P1302.setTape_measurable.comp (measurable_fst.prodMk
    ((update_measurable κ).comp ((palmTape_measurable.comp measurable_fst).prodMk measurable_snd)))

/-- A law which does not change if one seed is drawn again. -/
def Fair (ν : Measure PalmSample) : Prop :=
  ∀ (κ : SeedKey) (F : PalmSample → ℝ≥0∞), Measurable F → ∫⁻ x, ∫⁻ r, F (redraw κ x r) ∂seedLaw ∂ν = ∫⁻ x, F x ∂ν

theorem fair_size (k : ℕ) : Fair (((finiteLaw k).prod Measure.count).map (Sigma.mk k)) := by
  intro κ F hF
  have hk : Measurable fun z : FiniteSample k × ST1.Flag (ST4.size k) => (⟨k, z⟩ : PalmSample) :=
    P191.measurable_sigma_in (E := fun k => FiniteSample k × ST1.Flag (ST4.size k)) k
  have : SFinite (finiteLaw k) := by unfold finiteLaw; infer_instance
  have key : ∀ G : PalmSample → ℝ≥0∞, Measurable G → ∫⁻ x, G x ∂(((finiteLaw k).prod Measure.count).map (Sigma.mk k)) =
      ∫⁻ t, ∫⁻ s, ∫⁻ u, G ⟨k, ((s, u), t)⟩ ∂seedsLaw ∂(ST1.sampleMeasure (ST4.size k)) ∂Measure.count := by
    intro G hG
    rw [lintegral_map hG hk]
    refine (lintegral_prod_symm _ (hG.comp hk).aemeasurable).trans (lintegral_congr fun t => ?_)
    have hj : Measurable fun y : FiniteSample k => (y, t) := by fun_prop
    rw [finiteLaw]
    exact lintegral_prod _ ((hG.comp hk).comp hj).aemeasurable
  have hG : Measurable fun z : PalmSample × ℝ => F (redraw κ z.1 z.2) := hF.comp (redraw_measurable κ)
  rw [key _ hG.lintegral_prod_right', key _ hF]
  refine lintegral_congr fun t => lintegral_congr fun s => ?_
  have hs : Measurable fun u : Seeds => F ⟨k, ((s, u), t)⟩ := by
    refine hF.comp (hk.comp ?_); fun_prop
  have hm := update_measurable κ
  conv_rhs => rw [← update_law κ, lintegral_map hs hm]
  exact (lintegral_prod _ (hs.comp hm).aemeasurable).symm

theorem Fair.weight {ν : Measure PalmSample} (h : Fair ν) (P : ℝ) : Fair (S15.weightedPrototype ν (palmWeight P)) := by
  intro κ F hF
  have hw := P659.palmWeight_measurable P
  have hG : Measurable fun z : PalmSample × ℝ => F (redraw κ z.1 z.2) := hF.comp (redraw_measurable κ)
  unfold S15.weightedPrototype
  rw [lintegral_smul_measure, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hw hG.lintegral_prod_right',
    lintegral_withDensity_eq_lintegral_mul _ hw hF, ← h κ _ (hw.mul hF)]
  congr 1
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  exact (lintegral_const_mul (palmWeight P x) (hG.comp measurable_prodMk_left)).symm

theorem fair_pair (P : ℝ) : Fair (pairLaw P) := by
  have h : Fair palmSource := by
    intro κ F hF
    rw [palmSource, lintegral_sum_measure, lintegral_sum_measure]
    exact tsum_congr fun k => fair_size k κ F hF
  exact h.weight P

theorem fair_exact (n : ℕ) (P : ℝ) : Fair (exactPalmLaw n P) := (fair_size n).weight P

/-- The marks with the list `l` of ranks. -/
def marksWith (l : List ℕ) : Measure MosaicMarks := seedsLaw.map fun u => (u, l)

instance (l : List ℕ) : IsProbabilityMeasure (marksWith l) := by
  have := P657.seeds_probability
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

theorem null_marks {A : Type*} [MeasurableSpace A] {μ : Measure A} [SFinite μ] {N : Set (A × MosaicMarks)}
    (h : ∀ l, (μ.prod (marksWith l)) N = 0) : (μ.prod mosaicMarkLaw) N = 0 := by
  have := P657.seeds_probability
  have e : mosaicMarkLaw = Measure.sum marksWith := by
    rw [mosaicMarkLaw, Measure.count, Measure.prod_sum_right]
    exact congrArg Measure.sum (funext fun l => Measure.prod_dirac l)
  rw [e, Measure.prod_sum_right]
  exact Measure.sum_apply_eq_zero.2 h

/-- **One seed near few places.** -/
theorem hit_le {ν : Measure PalmSample} [IsProbabilityMeasure ν] (hν : Fair ν) {E : Set (PalmSample × MosaicMarks)} (hE : MeasurableSet E)
    {q : PalmSample → SeedKey} (hq : Measurable q) (h1 : ∀ z ∈ E, ∀ r, q (redraw (q z.1) z.1 r) = q z.1) {β : ℝ≥0∞}
    (ρ : Measure MosaicMarks) [IsProbabilityMeasure ρ] (h2 : ∀ x m κ, q x = κ → seedLaw {r | (redraw κ x r, m) ∈ E ∧ q (redraw κ x r) = κ} ≤ β) : (ν.prod ρ) E ≤ β := by
  rw [Measure.prod_apply_symm hE]
  refine (lintegral_mono (g := fun _ => β) fun m => ?_).trans (by simp)
  have hm : MeasurableSet ((fun x => (x, m)) ⁻¹' E) := hE.preimage (by fun_prop)
  have hκ : ∀ κ, MeasurableSet {x | q x = κ} := fun κ => hq (measurableSet_singleton κ)
  have e : (fun x => (x, m)) ⁻¹' E = ⋃ κ, ((fun x => (x, m)) ⁻¹' E ∩ {x | q x = κ}) := by ext x; simp
  have step : ∀ κ, ν ((fun x => (x, m)) ⁻¹' E ∩ {x | q x = κ}) ≤ β * ν {x | q x = κ} := by
    intro κ
    have hA := hm.inter (hκ κ)
    rw [← lintegral_indicator_one hA, ← hν κ _ (measurable_one.indicator hA), ← lintegral_indicator_const (hκ κ)]
    refine lintegral_mono fun x => ?_
    have hr : MeasurableSet {r | redraw κ x r ∈ (fun x => (x, m)) ⁻¹' E ∩ {x | q x = κ}} :=
      ((redraw_measurable κ).comp measurable_prodMk_left) hA
    have e1 : ∫⁻ r, ((fun x => (x, m)) ⁻¹' E ∩ {x | q x = κ}).indicator (1 : PalmSample → ℝ≥0∞) (redraw κ x r) ∂seedLaw =
        seedLaw {r | redraw κ x r ∈ (fun x => (x, m)) ⁻¹' E ∩ {x | q x = κ}} := by
      rw [← lintegral_indicator_one hr]; rfl
    dsimp only
    rw [e1]
    by_cases hx : q x = κ
    · rw [indicator_of_mem (show x ∈ {x | q x = κ} from hx)]
      exact h2 x m κ hx
    · rw [indicator_of_notMem (show x ∉ {x | q x = κ} from hx), nonpos_iff_eq_zero]
      convert measure_empty (μ := seedLaw)
      refine eq_empty_of_forall_notMem fun r hr => hx ?_
      have h3 := h1 _ hr.1 (palmTape x κ)
      have h4 : q (redraw κ x r) = κ := hr.2
      simp only [h4, redraw_back] at h3
      exact h3
  rw [e]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum step).trans ?_)
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (fun a b hab => disjoint_left.2 fun x h h' => hab (h.symm.trans h')) hκ]
  exact mul_le_of_le_one_right' prob_le_one

/-- A uniform seed puts a mark near a given place with a small probability. -/
theorem spot_near {p : ℕ} (hp : 0 < p) (S : Finset ℤ) (w : ℝ) :
    seedLaw {r | ∃ e ∈ S, |(e : ℝ) - (P1311.spot p r : ℤ)| ≤ w} ≤ ENNReal.ofReal (S.card * ((2 * w + 1) / p)) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 : ∀ e ∈ S, seedLaw {r | |(e : ℝ) - (P1311.spot p r : ℤ)| ≤ w} ≤ ENNReal.ofReal ((2 * w + 1) / p) := by
    intro e _
    have hr : ∀ᵐ r ∂seedLaw, r ∈ Ico (0:ℝ) 1 := ae_restrict_mem measurableSet_Ico
    refine (measure_mono_ae (t := Icc ((e - w) / p) ((e + w + 1) / p)) ?_).trans ?_
    · filter_upwards [hr] with r hr h
      have h : |(e : ℝ) - (P1311.spot p r : ℤ)| ≤ w := h
      rw [P1311.spot_floor hr, abs_le] at h
      have h3 := Nat.floor_le (mul_nonneg hr.1 hp'.le)
      have h4 := Nat.lt_floor_add_one (r * p)
      push_cast at h
      constructor
      · rw [div_le_iff₀ hp']; linarith [h.2]
      · rw [le_div_iff₀ hp']; linarith [h.1]
    · refine (Measure.restrict_apply_le _ _).trans ?_
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  have e : {r | ∃ e ∈ S, |(e : ℝ) - (P1311.spot p r : ℤ)| ≤ w} = ⋃ e ∈ S, {r | |(e : ℝ) - (P1311.spot p r : ℤ)| ≤ w} := by ext; simp
  rw [e]
  refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum h1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **From all large sizes to the limit.** -/
theorem never {A : Type*} [MeasurableSpace A] (μ : Measure A) {H : ℕ → ℕ → Set A} {C : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ k, ∀ᶠ j in atTop, μ (H k j) ≤ ENNReal.ofReal (C / (k + 1) + δ j)) : μ {z | ∀ k, ∀ᶠ j in atTop, z ∈ H k j} = 0 := by
  have h1 : ∀ k : ℕ, μ {z | ∀ᶠ j in atTop, z ∈ H k j} ≤ ENNReal.ofReal (C / (k + 1)) := by
    intro k
    have e : {z | ∀ᶠ j in atTop, z ∈ H k j} = ⋃ N, ⋂ j ≥ N, H k j := by ext z; simp [eventually_atTop]
    have hmono : Monotone fun N => ⋂ j ≥ N, H k j := fun N N' hN => iInter₂_mono' fun j hj => ⟨j, hN.trans hj, subset_rfl⟩
    rw [e, hmono.measure_iUnion]
    refine iSup_le fun N => ?_
    have h2 : Tendsto (fun j => ENNReal.ofReal (C / (k + 1) + δ j)) atTop (𝓝 (ENNReal.ofReal (C / (k + 1)))) := by
      have := (tendsto_const_nhds (x := C / ((k:ℝ) + 1))).add hδ
      rw [add_zero] at this
      exact ENNReal.tendsto_ofReal this
    refine ge_of_tendsto h2 ?_
    filter_upwards [h k, eventually_ge_atTop N] with j h3 h4
    exact (measure_mono (iInter₂_subset j h4)).trans h3
  have h2 : Tendsto (fun k : ℕ => ENNReal.ofReal (C / (k + 1))) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1)
    have := ENNReal.tendsto_ofReal this
    simpa [Function.comp_def] using this
  refine le_antisymm (ge_of_tendsto h2 (.of_forall fun k => ?_)) bot_le
  exact (measure_mono (t := {z | ∀ᶠ j in atTop, z ∈ H k j}) fun z (hz : ∀ k, ∀ᶠ j in atTop, z ∈ H k j) => hz k).trans (h1 k)

end CriticalFK.P1688
