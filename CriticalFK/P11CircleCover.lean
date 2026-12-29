import CriticalFK.P11CircleMeasure
import MoT.S03A4

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P11

theorem continuousOn_finset_union {f : ℂ → ℝ} {L : ℕ → Set ℂ} (t : Finset ℕ)
    (hL : ∀ i ∈ t, IsClosed (L i)) (hf : ∀ i ∈ t, ContinuousOn f (L i)) :
    ContinuousOn f (⋃ i ∈ t, L i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (continuousOn_empty : ContinuousOn f ∅)
  | @insert i t hi ih =>
    simp only [Finset.set_biUnion_insert]
    apply (continuousOn_union_iff_of_isClosed (hL i (Finset.mem_insert_self _ _))
      (isClosed_biUnion_finset (fun j hj => hL j (Finset.mem_insert_of_mem hj)))).2
    exact ⟨hf i (Finset.mem_insert_self _ _),
      ih (fun j hj => hL j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj))⟩

theorem circle_continuity_cover {γ : ℝ} {U : Window} {g : PlaneField} {W : ℕ → Window}
    (hcov : points U ⊆ ⋃ i, points (W i))
    (hlocal : ∀ i, CircleWindow γ (W i) g) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ points U) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (LQGMetric.circleAvg g ε) K := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => points (W i))
    (fun i => (W i).isOpen) (hKU.trans hcov)
  obtain ⟨L, hL, hLW, hLe⟩ := hK.finite_compact_cover t (fun i => points (W i))
    (fun i _ => (W i).isOpen) ht
  filter_upwards [t.eventually_all.2 (fun i _ => (hlocal i).1 (L i) (hL i) (hLW i))] with ε hε
  rw [hLe]
  exact continuousOn_finset_union t (fun i _ => (hL i).isClosed) hε

theorem circleMeasure_compact_finite {γ ε : ℝ} {g : PlaneField} {K : Set ℂ}
    (hK : IsCompact K) (hc : ContinuousOn (LQGMetric.circleAvg g ε) K) :
    circleMeasure γ g ε K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_const.mul (hc.const_mul γ).rexp :
      ContinuousOn (fun z => ε ^ (γ ^ 2 / 2) * Real.exp (γ * LQGMetric.circleAvg g ε z)) K)
  rw [circleMeasure, withDensity_apply _ hK.measurableSet]
  calc
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal C :=
      setLIntegral_mono measurable_const fun z hz =>
        ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC z hz))
    _ = ENNReal.ofReal C * volume K := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- Gluing full-radius vague convergence when the local limits are the
restrictions of a known locally finite measure. -/
theorem vagueLocal_cover {U : Window} {W : ℕ → Window} {m : ℝ → Measure ℂ} {μ : Measure ℂ}
    (hW : ∀ i, W i ≤ U) (hcov : points U ⊆ ⋃ i, points (W i))
    (hμ0 : μ (points U)ᶜ = 0) (hμfin : ∀ K, IsCompact K → K ⊆ points U → μ K < ⊤)
    (hmfin : ∀ K, IsCompact K → K ⊆ points U → ∀ᶠ ε in 𝓝[>] (0 : ℝ), m ε K < ⊤)
    (hl : ∀ i, vagueLocal (points (W i)) m (μ.restrict (points (W i)))) :
    vagueLocal (points U) m μ := by
  refine ⟨hμ0, fun K hKU hK => hμfin K hK hKU, fun f hf hfc hfU => ?_⟩
  obtain ⟨t, ht⟩ := hfc.isCompact.elim_finite_subcover (fun i => points (W i))
    (fun i => (W i).isOpen) (hfU.trans hcov)
  obtain ⟨n, hn⟩ := t.exists_nat_subset_range
  have ht' : tsupport f ⊆ ⋃ i : Fin n, points (W i) := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, Finset.mem_range.1 (hn hi)⟩, hxi⟩
  obtain ⟨χ, hχs, hχ1, -, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
    (fun i : Fin n => (W i).isOpen) hfc.isCompact ht'
  have hs : ∀ i, tsupport (fun x => χ i x * f x) ⊆ points (W i) :=
    fun i => tsupport_mul_subset_left.trans (hχs i)
  have hs' : ∀ i, tsupport (fun x => χ i x * f x) ⊆ tsupport f := fun _ => tsupport_mul_subset_right
  have hc : ∀ i, Continuous fun x => χ i x * f x := fun i => (χ i).continuous.mul hf
  have hcc : ∀ i, HasCompactSupport fun x => χ i x * f x := fun _ => hfc.mul_left
  have hsum : ∀ x, f x = ∑ i, χ i x * f x := by
    intro x
    by_cases hx : x ∈ tsupport f
    · have h := hχ1 hx
      simp only [Finset.sum_apply, Pi.one_apply] at h
      rw [← Finset.sum_mul, h, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hint (ρ : Measure ℂ) (hρ : ρ (tsupport f) < ⊤) :
      ∫ x, f x ∂ρ = ∑ i, ∫ x, χ i x * f x ∂ρ := by
    rw [← integral_finsetSum _ fun i _ => S03A2.integrable_cc (hc i) (hcc i) (hs' i) hρ]
    exact integral_congr_ae (ae_of_all _ hsum)
  rw [hint μ (hμfin _ hfc.isCompact hfU)]
  have htend : Tendsto (fun ε => ∑ i : Fin n, ∫ x, χ i x * f x ∂m ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ i : Fin n, ∫ x, χ i x * f x ∂μ)) := by
    apply tendsto_finsetSum
    intro i _
    rw [← S03A2.integral_restrict_tsupport (hs i) μ]
    exact (hl i).2.2 _ (hc i) (hcc i) (hs i)
  apply htend.congr'
  filter_upwards [hmfin _ hfc.isCompact hfU] with ε hε using (hint _ hε).symm

theorem circleWindow_cover {γ : ℝ} {U : Window} {g : PlaneField} {W : ℕ → Window}
    (hW : ∀ i, W i ≤ U) (hcov : points U ⊆ ⋃ i, points (W i))
    (hA : IsVagueLimitOn (points U) (areaSeq γ (restrictField U g))
      (qArea γ (restrictField U g))) (hl : ∀ i, CircleWindow γ (W i) g) :
    CircleWindow γ U g := by
  have hc := fun K hK hKU => circle_continuity_cover hcov hl (K := K) hK hKU
  refine ⟨hc, vagueLocal_cover hW hcov hA.1 hA.2.1 ?_ ?_⟩
  · intro K hK hKU
    filter_upwards [hc K hK hKU] with ε hε using circleMeasure_compact_finite hK hε
  · intro i
    have he := (S03A4.area_restrict (hW i) hA).2
    rw [S03S2.rest_rest (hW i) le_top] at he
    rw [← he]
    exact (hl i).2

end CriticalFK.P11
