import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P1159: two general tools. (1) A property of finite samples which is eventually constant along every
sequence with a good limit is decided by open sets of the limits. (2) An open set which is avoided from
some size on is avoided by the stable limit. -/
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1159

/-- Constant from some index on. -/
def Settles (q : ℕ → Prop) : Prop := (∀ᶠ n in atTop, q n) ∨ ∀ᶠ n in atTop, ¬ q n

section Open
variable {R W : Type*} [TopologicalSpace R]

/-- Limits near which `H` holds for all samples of the class number `n` from size `n` on. -/
def sure (K : ℕ → ℕ → Set W) (r : ℕ → W → R) (H : ℕ → W → Prop) (n : ℕ) : Set R :=
  ⋃₀ {V | IsOpen V ∧ ∀ j ≥ n, ∀ w ∈ K n j, r j w ∈ V → H j w}

theorem sure_open (K : ℕ → ℕ → Set W) (r : ℕ → W → R) (H n) : IsOpen (sure K r H n) :=
  isOpen_sUnion fun _ h => h.1

theorem sure_spec {K : ℕ → ℕ → Set W} {r : ℕ → W → R} {H n j w} (hj : n ≤ j) (hw : w ∈ K n j)
    (h : r j w ∈ sure K r H n) : H j w := by
  obtain ⟨V, hV, h⟩ := h
  exact hV.2 j hj w hw h

/-- **Every good limit is decided.** -/
theorem decided [FirstCountableTopology R] {K : ℕ → ℕ → Set W} {r : ℕ → W → R} {H : ℕ → W → Prop} {ρ : R}
    (hs : ∀ (J : ℕ → ℕ) (w : ℕ → W), Tendsto J atTop atTop → (∀ n, w n ∈ K n (J n)) →
      Tendsto (fun n => r (J n) (w n)) atTop (𝓝 ρ) → Settles fun n => H (J n) (w n)) :
    (∃ n, ρ ∈ sure K r H n) ∨ ∃ n, ρ ∈ sure K r (fun j w => ¬ H j w) n := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h0⟩ := hc
  obtain ⟨U, hU⟩ := (𝓝 ρ).exists_antitone_basis
  have key : ∀ (H' : ℕ → W → Prop) n, ρ ∉ sure K r H' n → ∃ j ≥ n, ∃ w ∈ K n j, r j w ∈ U n ∧ ¬ H' j w := by
    intro H' n hn
    by_contra hc
    push Not at hc
    obtain ⟨V, hV, hVo, hρ⟩ := mem_nhds_iff.1 (hU.1.mem_of_mem (i := n) trivial)
    exact hn ⟨V, ⟨hVo, fun j hj w hw h => hc j hj w hw (hV h)⟩, hρ⟩
  have k2 : ∀ n, ∃ j ≥ n, ∃ w ∈ K n j, r j w ∈ U n ∧ (H j w ↔ Even n) := by
    intro n
    by_cases he : Even n
    · obtain ⟨j, hj, w, hw, h2, h3⟩ := key _ n (h0 n)
      exact ⟨j, hj, w, hw, h2, by simpa [he] using h3⟩
    · obtain ⟨j, hj, w, hw, h2, h3⟩ := key _ n (h1 n)
      exact ⟨j, hj, w, hw, h2, by simpa [he] using h3⟩
  choose J hJ w hw hr hH using k2
  have ht := hs J w (tendsto_atTop_mono hJ tendsto_id) hw (hU.tendsto hr)
  rcases ht with h | h
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have h2 := (hH (2 * N + 1)).1 (hN _ (by omega))
    exact (Nat.not_even_iff_odd.2 ⟨N, rfl⟩) h2
  · obtain ⟨N, hN⟩ := eventually_atTop.1 h
    exact hN (2 * N) (by omega) ((hH (2 * N)).2 (even_two_mul N))

end Open

section Stable
variable {α X : Type*} [MeasurableSpace α] {μ : Measure α} {E : ℕ → Set α} {S : Set α}

/-- The finite events lose nothing outside of the stable one, if their masses converge. -/
theorem outside_small (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j) (hS : NullMeasurableSet S μ) (hSf : μ S ≠ ∞)
    (hm : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ S))) : Tendsto (fun j => μ (E j \ S)) atTop (𝓝 0) := by
  set D : ℕ → Set α := fun j => S ∩ ⋂ i ≥ j, E i
  have hD : Monotone D := fun a b hab z hz =>
    ⟨hz.1, mem_iInter₂.2 fun i hi => mem_iInter₂.1 hz.2 i (le_trans hab hi)⟩
  have hU : ⋃ j, D j = S := by
    refine subset_antisymm (iUnion_subset fun j => inter_subset_left) fun z hz => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hSE z hz)
    exact mem_iUnion.2 ⟨N, hz, mem_iInter₂.2 fun i hi => hN i hi⟩
  have h1 : Tendsto (fun j => μ (D j)) atTop (𝓝 (μ S)) := by
    have := tendsto_measure_iUnion_atTop (μ := μ) hD
    rwa [hU] at this
  have h2 : Tendsto (fun j => μ (E j) - μ (D j)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.sub hm h1 (Or.inl hSf)
    rwa [tsub_self] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) fun j => ?_
  have hDS : D j ⊆ E j ∩ S := fun z hz => ⟨mem_iInter₂.1 hz.2 j le_rfl, hz.1⟩
  have h3 := measure_inter_add_sdiff₀ (μ := μ) (E j) hS
  have h4 : μ (D j) ≠ ∞ := measure_ne_top_of_subset inter_subset_left hSf
  refine ENNReal.le_sub_of_add_le_left h4 ?_
  rw [← h3]
  gcongr

/-- **An open set avoided by the finite readings is avoided by the stable limit.** -/
theorem stable_avoids [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j) (hS : NullMeasurableSet S μ)
    (hSf : μ S ≠ ∞) (hEf : ∀ j, μ (E j) ≠ ∞) (hm : Tendsto (fun j => μ (E j)) atTop (𝓝 (μ S)))
    {G : ℕ → α → X} {F : α → X} (hG : ∀ j, Measurable (G j)) (hF : Measurable F) {A : Set α}
    (hA : NullMeasurableSet A μ) {V : Set X} (hV : IsOpen V)
    (hw : ∀ φ : X →ᵇ ℝ, Tendsto (fun j => ∫ x, φ x ∂((μ.restrict (E j)).restrict A).map (G j)) atTop
      (𝓝 (∫ x, φ x ∂((μ.restrict S).restrict A).map F)))
    (hav : ∀ᵐ z ∂μ.restrict S, z ∈ A → ∀ᶠ j in atTop, G j z ∉ V) :
    ∀ᵐ z ∂μ.restrict S, z ∈ A → F z ∉ V := by
  let := TopologicalSpace.metrizableSpaceMetric X
  have hSf' : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSf
  have hEf' (j) : IsFiniteMeasure (μ.restrict (E j)) := isFiniteMeasure_restrict.2 (hEf j)
  have hac : μ.restrict S ≪ μ := Measure.restrict_le_self.absolutelyContinuous
  rcases eq_or_ne V univ with rfl | hne
  · filter_upwards [hav] with z hz hzA
    obtain ⟨j, hj⟩ := (hz hzA).exists
    exact absurd (mem_univ _) hj
  have hne' : Vᶜ.Nonempty := nonempty_compl.2 hne
  let φ : X →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => min (Metric.infDist x Vᶜ) 1) ((Metric.continuous_infDist_pt _).min continuous_const) 1 fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min Metric.infDist_nonneg zero_le_one)]; exact min_le_right _ _
  have φ0 (x) : 0 ≤ φ x := le_min Metric.infDist_nonneg zero_le_one
  have φ1 (x) : φ x ≤ 1 := min_le_right _ _
  have φV (x) (h : x ∉ V) : φ x = 0 := by
    change min (Metric.infDist x Vᶜ) 1 = 0
    rw [Metric.infDist_zero_of_mem h]; simp
  have φp (x) (h : x ∈ V) : 0 < φ x :=
    lt_min ((hV.isClosed_compl.notMem_iff_infDist_pos hne').1 (by simpa using h)) one_pos
  have mφ : Measurable φ := φ.continuous.measurable
  have mG (j) : Measurable fun z => ENNReal.ofReal (φ (G j z)) := (mφ.comp (hG j)).ennreal_ofReal
  have hle (x) : ENNReal.ofReal (φ x) ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal (φ1 x)
  -- integrals as lower integrals
  have e (j) : ∫ x, φ x ∂((μ.restrict (E j)).restrict A).map (G j) =
      (∫⁻ z, ENNReal.ofReal (φ (G j z)) ∂(μ.restrict (E j)).restrict A).toReal := by
    rw [integral_map (hG j).aemeasurable mφ.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => φ0 _) (mφ.comp (hG j)).aestronglyMeasurable]
  -- the finite integrals vanish in the limit
  have h0 : Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (φ (G j z)) ∂(μ.restrict (E j)).restrict A) atTop (𝓝 0) := by
    have hin : Tendsto (fun j => ∫⁻ z in A, ENNReal.ofReal (φ (G j z)) ∂μ.restrict S) atTop (𝓝 0) := by
      have := tendsto_lintegral_of_dominated_convergence (μ := (μ.restrict S).restrict A)
        (F := fun j z => ENNReal.ofReal (φ (G j z))) (f := fun _ => 0) (fun _ => 1) mG
        (fun j => .of_forall fun z => hle _) (by simp) ?_
      · simpa using this
      · have h1 := (ae_restrict_iff'₀ (hA.mono_ac hac)).2 hav
        filter_upwards [h1] with z hz
        exact tendsto_const_nhds.congr' (hz.mono fun j hj => by simp only [φV _ hj, ENNReal.ofReal_zero])
    have hsum := hin.add (outside_small hSE hS hSf hm)
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun j => ?_
    have h1 : μ.restrict (E j) ≤ μ.restrict S + μ.restrict (E j \ S) := by
      refine (Measure.restrict_mono_set μ (t := S ∪ (E j \ S)) fun z hz => ?_).trans (Measure.restrict_union_le _ _)
      by_cases h : z ∈ S
      exacts [Or.inl h, Or.inr ⟨hz, h⟩]
    calc _ ≤ ∫⁻ z in A, ENNReal.ofReal (φ (G j z)) ∂(μ.restrict S + μ.restrict (E j \ S)) :=
          lintegral_mono' (Measure.restrict_mono subset_rfl h1) le_rfl
      _ = ∫⁻ z in A, ENNReal.ofReal (φ (G j z)) ∂μ.restrict S +
          ∫⁻ z in A, ENNReal.ofReal (φ (G j z)) ∂μ.restrict (E j \ S) := by
          rw [Measure.restrict_add, lintegral_add_measure]
      _ ≤ _ := by
          gcongr
          refine (lintegral_mono' Measure.restrict_le_self fun z => hle _).trans ?_
          rw [lintegral_one, Measure.restrict_apply_univ]
  have h1 := hw φ
  simp_rw [e] at h1
  have h2 := tendsto_nhds_unique h1 ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0)
  rw [ENNReal.toReal_zero, integral_map hF.aemeasurable mφ.aestronglyMeasurable,
    integral_eq_zero_iff_of_nonneg (fun z => φ0 _)] at h2
  · refine (ae_restrict_iff'₀ (hA.mono_ac hac)).1 ?_
    filter_upwards [h2] with z hz hzV
    exact (φp _ hzV).ne' hz
  · exact Integrable.of_bound (mφ.comp hF).aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (φ0 _)]; exact φ1 _)

end Stable
end CriticalFK.P1159
#print axioms CriticalFK.P1159.decided
#print axioms CriticalFK.P1159.stable_avoids
