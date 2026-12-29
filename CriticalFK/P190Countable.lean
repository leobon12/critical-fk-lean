import CriticalFK.S09StatementsJoint
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P190: weak convergence on a countable product from all initial finite
products, for finite measures and without hypotheses. Route: portmanteau with
open sets; an open set of the product is an increasing union of open cylinders. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P190
open CriticalFK.S09

/-- Open half of portmanteau for finite measures. -/
theorem open_le_liminf {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X}
    (h : FiniteWeakly μ ν) {V : Set X} (hV : IsOpen V) :
    ν V ≤ liminf (fun n => μ n V) atTop := by
  obtain ⟨hμ, hν, ht⟩ := h
  let φ := hV.isClosed_compl.apprSeq
  let g : ℕ → X → ℝ := fun k x => 1 - (φ k x : ℝ)
  have hg0 : ∀ k x, 0 ≤ g k x := fun k x => by
    have : (φ k x : ℝ) ≤ 1 := by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hV.isClosed_compl k x
    simp only [g]; linarith
  have hg1 : ∀ k x, g k x ≤ 1 := fun k x => by
    have : 0 ≤ (φ k x : ℝ) := NNReal.coe_nonneg _
    simp only [g]; linarith
  have hgc : ∀ k, Continuous (g k) := fun k => by
    simp only [g]
    fun_prop
  have hgi : ∀ k (m : Measure X) [IsFiniteMeasure m], Integrable (g k) m := fun k m _ =>
    Integrable.of_bound (hgc k).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 k x)]; exact hg1 k x)
  have hle : ∀ k (m : Measure X), ∫⁻ x, ENNReal.ofReal (g k x) ∂m ≤ m V := fun k m => by
    rw [← lintegral_indicator_one hV.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ V
    · simpa [hx] using hg1 k x
    · have : φ k x = 1 := HasOuterApproxClosed.apprSeq_apply_eq_one hV.isClosed_compl k hx
      simp [g, hx, this]
  have hlim : Tendsto (fun k => ∫⁻ x, ENNReal.ofReal (g k x) ∂ν) atTop (𝓝 (ν V)) := by
    rw [← lintegral_indicator_one hV.measurableSet]
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1)
      (fun k => (hgc k).measurable.ennreal_ofReal)
      (fun k => ae_of_all _ fun x => by simpa using hg1 k x) (by simp) ?_
    refine ae_of_all _ fun x => ?_
    have h1 := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hV.isClosed_compl)) x
    have h2 : Tendsto (fun k => (φ k x : ℝ)) atTop
        (𝓝 ((indicator Vᶜ (fun _ => (1 : ℝ≥0)) x : ℝ≥0) : ℝ)) :=
      (NNReal.continuous_coe.tendsto _).comp h1
    have h3 := ENNReal.tendsto_ofReal (h2.const_sub 1)
    by_cases hx : x ∈ V
    · simpa [hx, g] using h3
    · simpa [hx, g] using h3
  refine le_of_tendsto' hlim fun k => ?_
  have hk : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (g k x) ∂μ n) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g k x) ∂ν)) := by
    have h1 := ENNReal.tendsto_ofReal (ht (g k) (hgc k)
      ((Metric.isBounded_Icc (0 : ℝ) 1).subset (by
        rintro _ ⟨x, rfl⟩; exact ⟨hg0 k x, hg1 k x⟩)))
    rw [ofReal_integral_eq_lintegral_ofReal (hgi k ν) (ae_of_all _ (hg0 k))] at h1
    refine h1.congr fun n => ?_
    have := hμ n
    exact ofReal_integral_eq_lintegral_ofReal (hgi k _) (ae_of_all _ (hg0 k))
  rw [← hk.liminf_eq]
  exact liminf_le_liminf (.of_forall fun n => hle k _)

/-- Converse half: open sets and the total mass give weak convergence. -/
theorem finiteWeakly_of_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ℕ → Measure X} {ν : Measure X}
    (hμ : ∀ n, IsFiniteMeasure (μ n)) (hν : IsFiniteMeasure ν)
    (hmass : Tendsto (fun n => (μ n).real univ) atTop (𝓝 (ν.real univ)))
    (ho : ∀ G, IsOpen G → ν G ≤ liminf (fun n => μ n G) atTop) : FiniteWeakly μ ν := by
  refine ⟨hμ, hν, fun f hf hb => ?_⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  have hM' : ∀ x, |f x| ≤ M := fun x => hM _ (mem_range_self x)
  have hfi : ∀ (m : Measure X) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM')
  -- lower semicontinuity for nonnegative bounded tests
  have low : ∀ g : X → ℝ, Continuous g → (∀ x, 0 ≤ g x) →
      (∀ (m : Measure X) [IsFiniteMeasure m], Integrable g m) →
      ∀ c < ∫ x, g x ∂ν, ∀ᶠ n in atTop, c < ∫ x, g x ∂μ n := by
    intro g hg hg0 hgi c hc
    by_cases hc0 : c < 0
    · exact .of_forall fun n => hc0.trans_le (integral_nonneg hg0)
    push Not at hc0
    have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      hg hg0 ho
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi ν) (ae_of_all _ hg0)] at h1
    have h2 : ENNReal.ofReal c < liminf (fun n => ∫⁻ x, ENNReal.ofReal (g x) ∂μ n) atTop :=
      ((ENNReal.ofReal_lt_ofReal_iff (hc0.trans_lt hc)).2 hc).trans_le h1
    filter_upwards [eventually_lt_of_lt_liminf h2] with n hn
    have := hμ n
    rw [← ofReal_integral_eq_lintegral_ofReal (hgi (μ n)) (ae_of_all _ hg0)] at hn
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hc0).1 hn
  have hplus : ∀ (m : Measure X) [IsFiniteMeasure m],
      ∫ x, (f x + M) ∂m = ∫ x, f x ∂m + M * m.real univ := fun m _ => by
    rw [integral_add (hfi m) (integrable_const M), integral_const, smul_eq_mul, mul_comm]
  have hminus : ∀ (m : Measure X) [IsFiniteMeasure m],
      ∫ x, (M - f x) ∂m = M * m.real univ - ∫ x, f x ∂m := fun m _ => by
    rw [integral_sub (integrable_const M) (hfi m), integral_const, smul_eq_mul, mul_comm]
  have hMm := hmass.const_mul M
  rw [Metric.tendsto_atTop'] at hMm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have a1 := low (fun x => f x + M) (by fun_prop)
    (fun x => by linarith [(abs_le.1 (hM' x)).1])
    (fun m _ => (hfi m).add (integrable_const M)) (∫ x, (f x + M) ∂ν - ε / 2) (by linarith)
  have a2 := low (fun x => M - f x) (by fun_prop)
    (fun x => by linarith [(abs_le.1 (hM' x)).2])
    (fun m _ => (integrable_const M).sub (hfi m)) (∫ x, (M - f x) ∂ν - ε / 2) (by linarith)
  obtain ⟨n₀, a3⟩ := hMm (ε / 2) (by linarith)
  filter_upwards [a1, a2, eventually_gt_atTop n₀] with n h1 h2 h3
  have := hμ n
  have h4 := a3 n h3
  rw [Real.dist_eq, abs_lt] at h4 ⊢
  rw [hplus, hplus] at h1
  rw [hminus, hminus] at h2
  constructor <;> linarith [h4.1, h4.2]

/-- Restriction to the first `d` coordinates. -/
def initial {E : ℕ → Type*} (d : ℕ) (x : ∀ i, E i) : ∀ i : Fin d, E i.val := fun i => x i.val

/-- Largest open cylinder over the first `d` coordinates inside `G`. -/
def cylBase {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)] (G : Set (∀ i, E i)) (d : ℕ) :
    Set (∀ i : Fin d, E i.val) := ⋃₀ {W | IsOpen W ∧ initial d ⁻¹' W ⊆ G}

theorem isOpen_cylBase {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)]
    (G : Set (∀ i, E i)) (d : ℕ) : IsOpen (cylBase G d) := isOpen_sUnion fun _ h => h.1

theorem cyl_subset {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)]
    (G : Set (∀ i, E i)) (d : ℕ) : initial d ⁻¹' cylBase G d ⊆ G := by
  rintro x ⟨W, hW, hx⟩
  exact hW.2 hx

theorem cyl_mono {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)] (G : Set (∀ i, E i)) :
    Monotone (fun d => initial d ⁻¹' cylBase G d) := by
  rintro d e hde x ⟨W, hW, hx⟩
  let r : (∀ i : Fin e, E i.val) → ∀ i : Fin d, E i.val := fun y i => y (Fin.castLE hde i)
  have hr : Continuous r := continuous_pi fun i => continuous_apply (Fin.castLE hde i)
  exact ⟨r ⁻¹' W, ⟨hW.1.preimage hr, fun y hy => hW.2 hy⟩, hx⟩

theorem cyl_iUnion {E : ℕ → Type*} [∀ i, TopologicalSpace (E i)] {G : Set (∀ i, E i)}
    (hG : IsOpen G) : ⋃ d, initial d ⁻¹' cylBase G d = G := by
  classical
  refine Subset.antisymm (iUnion_subset fun d => cyl_subset G d) fun x hx => ?_
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.1 hG x hx
  refine mem_iUnion.2 ⟨I.sup id + 1,
    Set.pi univ (fun i => if i.val ∈ I then u i.val else univ), ⟨?_, fun y hy => hI ?_⟩, ?_⟩
  · refine isOpen_set_pi finite_univ fun i _ => ?_
    split_ifs with h
    · exact (hu _ h).1
    · exact isOpen_univ
  · intro i hi
    have hi' : i ∈ I := hi
    have h := hy ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) hi')⟩ trivial
    simpa [initial, hi'] using h
  · intro i _
    by_cases h : i.val ∈ I
    · simpa [initial, h] using (hu _ h).2
    · simp [h]

theorem CountableObservationTransfer_of : CriticalFK.S09.CountableObservationTransfer := by
  intro E _ _ _ _ μ ν hμ hν h
  have hπ : ∀ d, Measurable (initial (E := E) d) := fun d => by
    unfold initial
    fun_prop
  refine finiteWeakly_of_open hμ hν ?_ fun G hG => ?_
  · have h0 := (h 0).2.2 (fun _ => 1) continuous_const
      ((Bornology.isBounded_singleton (x := (1 : ℝ))).subset (by rintro _ ⟨_, rfl⟩; rfl))
    simp only [integral_const, smul_eq_mul, mul_one] at h0
    have e : ∀ m : Measure (∀ i, E i),
        (m.map (fun x => fun i : Fin 0 => x i.val)).real univ = m.real univ := fun m => by
      exact (map_measureReal_apply (hπ 0) .univ).trans (by rw [preimage_univ])
    simpa only [e] using h0
  · have hlim := tendsto_measure_iUnion_atTop (μ := ν) (cyl_mono G)
    rw [cyl_iUnion hG] at hlim
    refine le_of_tendsto' hlim fun d => ?_
    have h1 := open_le_liminf (h d) (isOpen_cylBase G d)
    have e : ∀ m : Measure (∀ i, E i), m.map (fun x => fun i : Fin d => x i.val)
        (cylBase G d) = m (initial d ⁻¹' cylBase G d) := fun m =>
      Measure.map_apply (hπ d) (isOpen_cylBase G d).measurableSet
    simp only [e] at h1
    exact h1.trans (liminf_le_liminf (.of_forall fun n => measure_mono (cyl_subset G d)))

end CriticalFK.P190
