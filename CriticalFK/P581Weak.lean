import CriticalFK.P580Null
import CriticalFK.P580Near
import CriticalFK.P572
import CriticalFK.P574Assemble
import CriticalFK.P511Levels
import CriticalFK.P511Topology

/-! P581: from almost sure properties of a joint limit of the readings to events of the finite
experiments, the shift invariance of the limits, and recurrence (pp. 183, 198). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P581
open I01

theorem open_lower {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    {U : Set X} (hU : IsOpen U) {a : ℝ≥0∞} (ha : a < ν U) : ∀ᶠ n in atTop, a < μ n U := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 hμ
  let G : ℕ → ProbabilityMeasure X := fun n => ⟨μ (n+n₀), hn _ (Nat.le_add_left _ _)⟩
  let ν' : ProbabilityMeasure X := ⟨ν,hν⟩
  have ht : Tendsto G atTop (𝓝 ν') := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact fun f => (h.2.2 f).comp (tendsto_add_atTop_nat n₀)
  have h1 := ha.trans_le (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU)
  have h2 := eventually_lt_of_lt_liminf h1
  obtain ⟨m,hm⟩ := eventually_atTop.1 h2
  refine eventually_atTop.2 ⟨m+n₀, fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show n₀ ≤ n by omega)
  exact hm k (by omega)

/-- If near almost every limit point all late samples lie in `S n` or in an event of vanishing
probability (of one of countably many types), then `S n` has probability tending to one. -/
theorem full_of_local {X Ω I : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace Ω] [Countable I]
    {μ : ℕ → Measure Ω} (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : Measure X}
    (hν : IsProbabilityMeasure ν) (h : S03.WeakLimit (fun n => (μ n).map (f n)) ν)
    (G : I → ℕ → Set Ω) (hG : ∀ e, Tendsto (fun n => μ n (G e n)) atTop (𝓝 0))
    (S : ℕ → Set Ω)
    (hE : ∀ᵐ x ∂ν, ∃ e, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ z, f n z ∈ U → z ∈ S n ∨ z ∈ G e n) :
    Tendsto (fun n => μ n (S n)ᶜ) atTop (𝓝 0) := by
  let W : I × ℕ → Set X := fun q => ⋃₀ {V | IsOpen V ∧ ∀ n ≥ q.2, ∀ z, f n z ∈ V →
    z ∈ S n ∨ z ∈ G q.1 n}
  have hWo : ∀ q, IsOpen (W q) := fun q => isOpen_sUnion fun V hV => hV.1
  have hWp : ∀ q, ∀ n ≥ q.2, ∀ z, f n z ∈ W q → z ∈ S n ∨ z ∈ G q.1 n := by
    rintro q n hn z ⟨V,hV,hz⟩; exact hV.2 n hn z hz
  have hcov : ∀ᵐ x ∂ν, x ∈ ⋃ q, W q := by
    filter_upwards [hE] with x ⟨e,U,hU,hn⟩
    obtain ⟨m,hm⟩ := eventually_atTop.1 hn
    obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.1 hU
    exact mem_iUnion.2 ⟨(e,m), V, ⟨hV, fun n hn z hz => hm n hn z (hVU hz)⟩, hxV⟩
  have h1 : ν (⋃ q, W q) = 1 := prob_compl_eq_zero_iff (MeasurableSet.iUnion fun q => (hWo q).measurableSet) |>.1 hcov
  have hne : Nonempty (I × ℕ) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    rw [iUnion_of_empty, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨g,hg⟩ := exists_surjective_nat (I × ℕ)
  have h2 : ν (⋃ k, W (g k)) = 1 := by rw [hg.iUnion_comp W]; exact h1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have h3 : ∃ N, 1 - ε/2 < ν (accumulate (fun k => W (g k)) N) ∨ ε/2 ≥ 1 := by
    by_cases h1ε : 1 ≤ ε/2
    · exact ⟨0, Or.inr h1ε⟩
    have h4 : 1 - ε/2 < ν (⋃ k, W (g k)) := by
      rw [h2]; exact ENNReal.sub_lt_self (by simp) (by simp) hε2.ne'
    rw [measure_iUnion_eq_iSup_accumulate] at h4
    obtain ⟨N,hN⟩ := lt_iSup_iff.1 h4
    exact ⟨N, Or.inl hN⟩
  obtain ⟨N,hN⟩ := h3
  rcases hN with hN | hN
  swap
  · filter_upwards [hμ] with n hn
    exact prob_le_one.trans (hN.trans ENNReal.half_le_self)
  have hAo : IsOpen (accumulate (fun k => W (g k)) N) :=
    isOpen_biUnion fun k _ => hWo _
  have h5 := open_lower h (hμ.mono fun n hn =>
    (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 hn) hν hAo hN
  have h6 : Tendsto (fun n => ∑ k ∈ Finset.range (N+1), μ n (G (g k).1 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (N+1)) fun k _ => hG (g k).1
  filter_upwards [hμ, h5, (ENNReal.tendsto_nhds_zero.1 h6) _ hε2,
    eventually_ge_atTop ((Finset.range (N+1)).sup fun k => (g k).2)] with n hn h7 h8 h9
  have hsub : (S n)ᶜ ⊆ (f n ⁻¹' accumulate (fun k => W (g k)) N)ᶜ ∪
      ⋃ k ∈ Finset.range (N+1), G (g k).1 n := by
    intro z hz
    by_cases hzA : f n z ∈ accumulate (fun k => W (g k)) N
    · right
      obtain ⟨k,hk,hzk⟩ := mem_iUnion₂.1 hzA
      have hk' : k ∈ Finset.range (N+1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
      exact mem_iUnion₂.2 ⟨k, hk', (hWp _ n
        ((Finset.le_sup (f := fun k => (g k).2) hk').trans h9) z hzk).resolve_left hz⟩
    · exact Or.inl hzA
  rw [Measure.map_apply (hf n) hAo.measurableSet] at h7
  calc μ n (S n)ᶜ ≤ μ n (f n ⁻¹' accumulate (fun k => W (g k)) N)ᶜ +
        ∑ k ∈ Finset.range (N+1), μ n (G (g k).1 n) :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ ε/2 + ε/2 := by
        refine add_le_add ?_ h8
        rw [prob_compl_eq_one_sub (hf n hAo.measurableSet)]
        rw [tsub_le_iff_right]
        exact tsub_le_iff_left.1 h7.le
    _ = ε := ENNReal.add_halves ε

/-- Recurrence: an event which almost surely does not come back is null. -/
theorem null_of_recur {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {T : X → X} (hT : MeasurePreserving T ν ν) {E : Set X} (hE : MeasurableSet E)
    (h : ∀ m : ℕ, m ≠ 0 → ν (E ∩ T^[m] ⁻¹' E) = 0) : ν E = 0 := by
  by_contra h0
  let B : Set X := ⋃ m : {m : ℕ // m ≠ 0}, E ∩ T^[m.1] ⁻¹' E
  have hB : ν B = 0 := measure_iUnion_null fun m => h m.1 m.2
  have hBm : MeasurableSet B :=
    MeasurableSet.iUnion fun m => hE.inter ((hT.measurable.iterate m.1) hE)
  have h1 : ν (E \ B) ≠ 0 := by rwa [measure_sdiff_null hB]
  obtain ⟨x,hx,m,hm,hxm⟩ := hT.exists_mem_iterate_mem (hE.diff hBm).nullMeasurableSet h1
  exact hx.2 (mem_iUnion.2 ⟨⟨m,hm⟩, hx.1, hxm.1⟩)

/-! ### Shift invariance -/

def shift {d : ℕ} (w : PassageArray d) : PassageArray d := fun h => w (h+1)

theorem continuous_shift {d : ℕ} : Continuous (shift (d := d)) :=
  continuous_pi fun h => continuous_apply (h+1)

theorem shift_iterate {d : ℕ} (m : ℕ) (w : PassageArray d) (h : ℤ) :
    shift^[m] w h = w (h + m) := by
  induction m generalizing w with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih]; unfold shift; congr 1; push_cast; ring

variable {c : S20.ScaleParameters} {buffers : S19.Buffers} {s : ℕ → S20.LargeParameters}
  {interval : ℕ → ℕ}

theorem reading_shift (n : ℕ) (x : HelperSample × (Fin c.moment → ℤ)) (i : ℤ) :
    shift (passageReading c (s n) (x,i)) = passageReading c (s n) (x,i+1) := by
  funext h a
  simp only [shift, passageReading]
  rw [show i + (h+1) = i + 1 + h by ring]

theorem telescope (g : ℤ → ℝ) (M : ℝ) (hg : ∀ i, |g i| ≤ M) (a b : ℤ) :
    |∑ i ∈ Finset.Icc a b, g (i+1) - ∑ i ∈ Finset.Icc a b, g i| ≤ 2 * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg 0)
  rcases lt_or_ge b a with h | h
  · rw [Finset.Icc_eq_empty (not_le.2 h)]; simpa using hM
  · have key : ∑ i ∈ Finset.Icc a b, g (i+1) - ∑ i ∈ Finset.Icc a b, g i = g (b+1) - g a := by
      induction b, h using Int.le_induction with
      | base => simp
      | succ b hb ih =>
        have e : Finset.Icc a (b+1) = insert (b+1) (Finset.Icc a b) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn : b+1 ∉ Finset.Icc a b := by simp
        rw [e, Finset.sum_insert hn, Finset.sum_insert hn]
        linarith
    rw [key]
    have h1 := abs_le.1 (hg (b+1)); have h2 := abs_le.1 (hg a)
    rw [abs_le]; constructor <;> linarith

theorem typical_integral (n : ℕ) [IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) n)]
    (F : (HelperSample × (Fin c.moment → ℤ)) × ℤ → ℝ) (M : ℝ) (hF : ∀ z, |F z| ≤ M) :
    ∫ z, F z ∂S20.typicalLaw c (helperExperiment c buffers s interval) n =
      ((S20.logLevels c (s n)).card : ℝ)⁻¹ * ∑ i ∈ S20.logLevels c (s n),
        ∫ x, F (x,i) ∂S20.liftedLaw c (helperExperiment c buffers s interval) n := by
  have hFm : Measurable F := measurable_of_countable _
  have hb : ∀ (ρ : Measure ((HelperSample × (Fin c.moment → ℤ)) × ℤ)) [IsFiniteMeasure ρ],
      Integrable F ρ := fun ρ _ =>
    Integrable.of_bound hFm.aestronglyMeasurable M (Eventually.of_forall hF)
  unfold S20.typicalLaw
  have : IsFiniteMeasure (S20.uniformOn (S20.logLevels c
      ((helperExperiment c buffers s interval).parameters n))) := inferInstance
  rw [integral_prod_symm _ (hb _), S20.uniformOn, integral_smul_measure, integral_finsetSum_measure
    (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rfl

/-- The joint limits of all readings are invariant under a shift of the level. -/
theorem shift_invariant (hs : S20.AdmissibleSequence c s)
    (hf : PersistentFailure c buffers s interval) {φ : ℕ → ℕ} {ν : Measure (PassageArray c.moment)}
    (hν : IsPassageExtraction c buffers s interval φ ν) : ν.map shift = ν := by
  obtain ⟨hφ,hp,hw⟩ := hν
  have h1 := P511.weak_map hw (continuous_shift (d := c.moment))
  refine P511.weak_unique h1 ⟨h1.1, inferInstance, fun f => ?_⟩
  have h2 := hw.2.2 f
  have h3 : Tendsto (fun n => 2 * ‖f‖ * ((S20.logLevels c (s (φ n))).card : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((P511.logLevels_card_inv_tendsto hs).comp hφ.tendsto_atTop).const_mul (2 * ‖f‖)
  have h4 : ∀ n, ‖(∫ x, f x ∂(passageArrayLaw c buffers s interval (φ n)).map shift) -
      ∫ x, f x ∂passageArrayLaw c buffers s interval (φ n)‖ ≤
        2 * ‖f‖ * ((S20.logLevels c (s (φ n))).card : ℝ)⁻¹ := by
    intro n
    have := P572.HelperLiftProbability_of
    have hpr : IsProbabilityMeasure (S20.liftedLaw c (helperExperiment c buffers s interval) (φ n)) :=
      (P572.helper_lift c buffers s interval hs hf (φ n)).1
    have hm : Measurable (passageReading c (s (φ n))) := measurable_of_countable _
    unfold passageArrayLaw
    rw [Measure.map_map continuous_shift.measurable hm,
      integral_map (continuous_shift.measurable.comp hm).aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hm.aemeasurable f.continuous.aestronglyMeasurable,
      typical_integral _ _ ‖f‖ (fun z => f.norm_coe_le_norm _),
      typical_integral _ _ ‖f‖ (fun z => f.norm_coe_le_norm _), ← mul_sub, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    simp only [Function.comp_apply, reading_shift]
    refine telescope (fun i => ∫ x, f (passageReading c (s (φ n)) (x,i))
      ∂S20.liftedLaw c (helperExperiment c buffers s interval) (φ n)) ‖f‖ (fun i => ?_) _ _
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => f.norm_coe_le_norm _)).trans ?_
    simp
  have h5 := squeeze_zero_norm h4 h3
  simpa using h5.add h2

end CriticalFK.P581
