import CriticalFK.S03DefsUnits
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Extended continuous mapping in probability, without tightness. The readings q j are only
compared with a continuous function r along sequences of supported sample points whose
parameters converge; no compactness of the parameter space is used. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1298

/-- Sequential asymptotic continuity gives a uniform comparison near every point. -/
theorem local_uniform {T X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (A : ℕ → Set T) (D : ℕ → T → ℝ) (Y : ℕ → T → X) (q : ℕ → T → ℝ) (r : X → ℝ)
    (hr : Continuous r)
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → T) (x : X), Tendsto φ atTop atTop →
      (∀ k, t k ∈ A (φ k)) → Tendsto (fun k => D (φ k) (t k)) atTop (𝓝 0) →
      Tendsto (fun k => Y (φ k) (t k)) atTop (𝓝 x) →
      Tendsto (fun k => q (φ k) (t k)) atTop (𝓝 (r x)))
    (hD : ∀ j t, 0 ≤ D j t) (ε : ℝ) (hε : 0 < ε) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ j, N ≤ j → ∀ t ∈ A j, D j t < δ → Y j t ∈ U → |q j t - r (Y j t)| < ε := by
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  by_contra hn
  push Not at hn
  have hk : ∀ k : ℕ, ∃ j, k ≤ j ∧ ∃ t ∈ A j, D j t < 1 / ((k : ℝ) + 1) ∧ Y j t ∈ V k ∧
      ε ≤ |q j t - r (Y j t)| := by
    intro k
    obtain ⟨j, hj, t, ht, hd, hy, hq⟩ := hn (interior (V k)) isOpen_interior
      (mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem trivial)) k (1 / ((k : ℝ) + 1))
      (by positivity)
    exact ⟨j, hj, t, ht, hd, interior_subset hy, hq⟩
  choose φ hφ t ht hd hy hq using hk
  have hY : Tendsto (fun k => Y (φ k) (t k)) atTop (𝓝 x) := hV.tendsto hy
  have h1 := h φ t x (tendsto_atTop_mono hφ tendsto_id) ht
    (squeeze_zero (fun k => hD _ _) (fun k => (hd k).le) tendsto_one_div_add_atTop_nhds_zero_nat) hY
  have h2 := (h1.sub ((hr.tendsto x).comp hY)).abs
  rw [sub_self, abs_zero] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (gt_mem_nhds hε)).exists
  exact absurd (hq k) (not_le.2 hk)

/-- A probability law in Mathlib's bundled form. -/
def bundled {X : Type*} [MeasurableSpace X] (ν : Measure X) (h : IsProbabilityMeasure ν) :
    ProbabilityMeasure X := ⟨ν, h⟩

/-- Weak limits of probability laws, in Mathlib's form. -/
theorem weak_tendsto {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (hν : IsProbabilityMeasure ν) (h : S03.WeakLimit μ ν) :
    Tendsto (fun j => bundled (μ j) (hμ j)) atTop
      (𝓝 (bundled ν hν)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 h.2.2

/-- Closed sets: upper bounds pass to the finite laws. -/
theorem closed_eventually {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]
    (μ : ℕ → Measure X) (ν : Measure X) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (hν : IsProbabilityMeasure ν) (h : S03.WeakLimit μ ν) (F : Set X) (hF : IsClosed F)
    (a : ℝ≥0∞) (ha : ν F < a) : ∀ᶠ j in atTop, μ j F < a := by
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (weak_tendsto μ ν hμ hν h) hF
  exact eventually_lt_of_limsup_lt (h1.trans_lt ha)

/-- Open sets: upper bounds of the finite laws pass to the limit. -/
theorem open_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X]
    (μ : ℕ → Measure X) (ν : Measure X) (hμ : ∀ j, IsProbabilityMeasure (μ j))
    (hν : IsProbabilityMeasure ν) (h : S03.WeakLimit μ ν) (G : Set X) (hG : IsOpen G)
    (a : ℝ≥0∞) (ha : ∀ᶠ j in atTop, μ j G ≤ a) : ν G ≤ a := by
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (weak_tendsto μ ν hμ hν h) hG
  refine h1.trans ((liminf_le_limsup).trans (limsup_le_of_le ?_ ha))
  exact isCobounded_le_of_bot

/-- **Extended mapping.** The exceptional sets are measured by the outer measure, so no
measurability of q, D or A is needed. -/
theorem mapping_in_probability {T X : Type*} [MeasurableSpace T] [TopologicalSpace X]
    [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → Measure T) [hμ : ∀ j, IsProbabilityMeasure (μ j)] (ν : Measure X)
    [hν : IsProbabilityMeasure ν]
    (A : ℕ → Set T) (D : ℕ → T → ℝ) (Y : ℕ → T → X) (hY : ∀ j, Measurable (Y j))
    (q : ℕ → T → ℝ) (r : X → ℝ) (hr : Continuous r)
    (h : ∀ (φ : ℕ → ℕ) (t : ℕ → T) (x : X), Tendsto φ atTop atTop →
      (∀ k, t k ∈ A (φ k)) → Tendsto (fun k => D (φ k) (t k)) atTop (𝓝 0) →
      Tendsto (fun k => Y (φ k) (t k)) atTop (𝓝 x) →
      Tendsto (fun k => q (φ k) (t k)) atTop (𝓝 (r x)))
    (hD : ∀ j t, 0 ≤ D j t) (hA : ∀ᶠ j in atTop, μ j (A j)ᶜ = 0)
    (hD0 : ∀ δ : ℝ, 0 < δ → Tendsto (fun j => μ j {t | δ ≤ D j t}) atTop (𝓝 0))
    (hw : S03.WeakLimit (fun j => (μ j).map (Y j)) ν) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => μ j {t | ε ≤ |q j t - r (Y j t)|}) atTop (𝓝 0) := by
  choose U hUo hxU N δ hδ hU using local_uniform A D Y q r hr h hD ε hε
  obtain ⟨S, hSc, hS⟩ := isOpen_iUnion_countable U hUo
  have hSu : (⋃ i ∈ S, U i) = univ := by
    rw [hS]; exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hxU x⟩
  have hprob : ∀ j, IsProbabilityMeasure ((μ j).map (Y j)) := fun j =>
    (Measure.isProbabilityMeasure_map_iff (hY j).aemeasurable).2 inferInstance
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη3 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  -- finitely many good sets carry almost all of the limit
  obtain ⟨F, hFS, hF⟩ : ∃ F : Finset X, (F : Set X) ⊆ S ∧ ν (⋃ i ∈ F, U i)ᶜ < η / 2 := by
    by_cases hne : S.Nonempty
    · obtain ⟨s, hs⟩ := hSc.exists_eq_range hne
      have ht : Tendsto (fun n => ν (⋃ k ≤ n, U (s k))ᶜ) atTop (𝓝 (ν (⋂ n, (⋃ k ≤ n, U (s k))ᶜ))) :=
        tendsto_measure_iInter_atTop
          (fun n => (isOpen_iUnion fun k => isOpen_iUnion fun _ => hUo _).measurableSet.compl.nullMeasurableSet)
          (fun a b hab => compl_subset_compl.2
            (iUnion_mono fun k => iUnion_mono' fun hk => ⟨hk.trans hab, subset_rfl⟩))
          ⟨0, measure_ne_top _ _⟩
      have hz : (⋂ n, (⋃ k ≤ n, U (s k))ᶜ) = ∅ := by
        rw [← compl_iUnion, compl_empty_iff]
        refine eq_univ_of_forall fun x => ?_
        have hx : x ∈ ⋃ i ∈ S, U i := hSu ▸ mem_univ x
        simp only [mem_iUnion] at hx ⊢
        obtain ⟨i, hi, hx⟩ := hx
        rw [hs] at hi
        obtain ⟨k, rfl⟩ := hi
        exact ⟨k, k, le_rfl, hx⟩
      rw [hz, measure_empty] at ht
      obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη3)).exists
      classical
      refine ⟨(Finset.range (n+1)).image s, ?_, ?_⟩
      · intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        rw [hs]; exact mem_range_self k
      · convert hn using 3
        ext x
        simp
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨∅, by simp, ?_⟩
      have : (univ : Set X) = ∅ := by rw [← hSu, hne]; simp
      simp [this, hη3]
  let G : Set X := ⋃ i ∈ F, U i
  have hGo : IsOpen G := isOpen_biUnion fun i _ => hUo i
  have hclosed := closed_eventually _ ν hprob hν hw Gᶜ hGo.isClosed_compl (η/2) hF
  obtain ⟨d, hd, hdF⟩ : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ F, d ≤ δ i := by
    by_cases hne : F.Nonempty
    · obtain ⟨i, hi, hm⟩ := F.exists_min_image δ hne
      exact ⟨δ i, hδ i, hm⟩
    · exact ⟨1, one_pos, fun i hi => (hne ⟨i, hi⟩).elim⟩
  have hDd := (ENNReal.tendsto_nhds_zero.1 (hD0 d hd)) (η/2) hη3
  filter_upwards [hclosed, hDd, hA, eventually_ge_atTop (F.sup N)] with j h1 h2 h3 h4
  have hsub : {t | ε ≤ |q j t - r (Y j t)|} ⊆
      (A j)ᶜ ∪ (Y j ⁻¹' Gᶜ ∪ {t | d ≤ D j t}) := by
    intro t ht
    by_contra hc
    simp only [mem_union, not_or, mem_compl_iff, not_not, mem_preimage, mem_ofPred_eq, not_le] at hc
    obtain ⟨ha, hg, hdt⟩ := hc
    simp only [G, mem_iUnion] at hg
    obtain ⟨i, hi, hg⟩ := hg
    exact absurd ht (not_le.2 (hU i j ((Finset.le_sup hi).trans h4) t ha
      (hdt.trans_le (hdF i hi)) hg))
  rw [Measure.map_apply (hY j) hGo.measurableSet.compl] at h1
  calc _ ≤ _ := measure_mono hsub
    _ ≤ μ j (A j)ᶜ + (μ j (Y j ⁻¹' Gᶜ) + μ j {t | d ≤ D j t}) :=
      (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ ≤ 0 + (η/2 + η/2) := add_le_add h3.le (add_le_add h1.le h2)
    _ = η := by rw [zero_add, ENNReal.add_halves]

/-- Bounded sequences which vanish in probability vanish in the mean. -/
theorem integral_small {T : Type*} [MeasurableSpace T]
    (μ : ℕ → Measure T) [∀ j, IsProbabilityMeasure (μ j)] (g : ℕ → T → ℝ)
    (hg : ∀ j, Measurable (g j)) (C : ℝ) (hC : ∀ j t, |g j t| ≤ C)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => μ j {t | ε ≤ |g j t|}) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t, |g j t| ∂μ j) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := by
    obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure (μ 0)
    exact (abs_nonneg _).trans (hC 0 t)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 := (ENNReal.tendsto_toReal (by simp)).comp (h (ε/2) (half_pos hε))
  rw [ENNReal.toReal_zero] at h1
  have h2 : ∀ᶠ j in atTop, C * (μ j {t | ε/2 ≤ |g j t|}).toReal < ε/2 := by
    have h3 := h1.const_mul C
    rw [mul_zero] at h3
    exact h3.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨n, hn⟩ := eventually_atTop.1 h2
  refine ⟨n, fun j hj => ?_⟩
  have hS : MeasurableSet {t | ε/2 ≤ |g j t|} := measurableSet_le measurable_const (hg j).norm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun t => abs_nonneg _)]
  have hi : Integrable (fun t => |g j t|) (μ j) :=
    Integrable.of_bound (hg j).norm.aestronglyMeasurable C (ae_of_all _ fun t => by simpa using hC j t)
  calc ∫ t, |g j t| ∂μ j ≤ ∫ t, (ε/2 + {t | ε/2 ≤ |g j t|}.indicator (fun _ => C) t) ∂μ j := by
        refine integral_mono hi ((integrable_const _).add ((integrable_const C).indicator hS)) ?_
        intro t
        by_cases ht : t ∈ {t | ε/2 ≤ |g j t|}
        · simp only [indicator_of_mem ht]; linarith [hC j t]
        · simp only [indicator_of_notMem ht]
          have : |g j t| < ε/2 := not_le.1 ht
          simpa using this.le
    _ = ε/2 + C * (μ j {t | ε/2 ≤ |g j t|}).toReal := by
        rw [integral_add (integrable_const _) ((integrable_const C).indicator hS),
          integral_indicator_const _ hS]
        simp [Measure.real, mul_comm]
    _ < ε := by linarith [hn j hj]

end CriticalFK.P1298
