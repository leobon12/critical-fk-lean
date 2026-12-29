import CriticalFK.P52Densities

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.S03A2

def LocalCircleContinuous {U : Window} (h : Fld U) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points U →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (fun z => quantumCircle h z ε) K

theorem continuousOn_finset_union {ι : Type} (t : Finset ι) {K : ι → Set ℂ}
    {f : ℂ → ℝ} (hK : ∀ i, IsClosed (K i))
    (hf : ∀ i ∈ t, ContinuousOn f (K i)) : ContinuousOn f (⋃ i ∈ t, K i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.set_biUnion_insert]
    exact (continuousOn_union_iff_of_isClosed (hK i)
      (isClosed_biUnion_finset fun j _ => hK j)).2
      ⟨hf i (Finset.mem_insert_self _ _), ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))⟩

theorem localCircleContinuous_glue {U : Window} {V : ℕ → Window}
    (hVU : ∀ i, V i ≤ U) (hcover : points U ⊆ ⋃ i, points (V i))
    {h : Fld U} (H : ∀ i, LocalCircleContinuous (restrictField (V i) h)) :
    LocalCircleContinuous h := by
  intro K hK hKU
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => points (V i))
    (fun i => (V i).isOpen) (hKU.trans hcover)
  obtain ⟨L, hL, hLV, hLe⟩ := hK.finite_compact_cover t (fun i => points (V i))
    (fun i _ => (V i).isOpen) ht
  have he (i : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn (fun z => quantumCircle h z ε) (L i) := by
    filter_upwards [H i (L i) (hL i) (hLV i), P42.eventually_fit (hL i) (hLV i),
      self_mem_nhdsWithin] with ε hc hfit hp
    exact hc.congr (fun z hz => (qc_window (hVU i) h hp (hfit z hz)).symm)
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => he i)] with ε he
  rw [hLe]
  exact continuousOn_finset_union t (fun i => (hL i).isClosed) he

theorem circleCeiling_glue {U : Window} {V : ℕ → Window}
    (hVU : ∀ i, V i ≤ U) (hcover : points U ⊆ ⋃ i, points (V i))
    {h : Fld U} (H : ∀ i, CircleCeiling (restrictField (V i) h)) : CircleCeiling h := by
  intro K hK hKU
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i => points (V i))
    (fun i => (V i).isOpen) (hKU.trans hcover)
  obtain ⟨L, hL, hLV, hLe⟩ := hK.finite_compact_cover t (fun i => points (V i))
    (fun i _ => (V i).isOpen) ht
  choose C hC using fun i => H i (L i) (hL i) (hLV i)
  refine ⟨∑ i ∈ t, |C i|, ?_⟩
  have he (i : ℕ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ L i,
      quantumCircle h z ε - 2 * Real.log (1 / ε) ≤ C i := by
    filter_upwards [hC i, P42.eventually_fit (hL i) (hLV i), self_mem_nhdsWithin]
      with ε hc hfit hp z hz
    rw [← qc_window (hVU i) h hp (hfit z hz)]
    exact hc z hz
  filter_upwards [(eventually_all_finset t).mpr (fun i _ => he i)] with ε he z hz
  rw [hLe] at hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
  exact (he i hi z hzi).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) hi))

theorem localCircle_pair_integrable {U : Window} {h : Fld U}
    (H : LocalCircleContinuous h) (φ : C(ℂ, ℝ)) (hφ : TestIn U φ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Integrable (fun z => φ z * ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) ∧
      Integrable (fun z => φ z * (2 * Real.log (1 / ε) - quantumCircle h z ε) *
        ε ^ 2 * Real.exp (2 * quantumCircle h z ε)) := by
  filter_upwards [H _ hφ.1 hφ.2] with ε hc
  constructor
  · apply P42.integrable_supported hφ.1
      ((φ.continuous.continuousOn.mul_const _).mul (hc.const_mul 2).rexp)
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · apply P42.integrable_supported hφ.1
      (((φ.continuous.continuousOn.mul (continuousOn_const.sub hc)).mul_const _).mul
        (hc.const_mul 2).rexp)
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]

theorem localCircle_density_locFin {U : Window} {h : Fld U}
    (H : LocalCircleContinuous h) {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0))
    (k : ℕ → ℝ) :
    LocFin (points U) (fun n => densityMeasure U (fun z => k n * additiveDensity h (a n) z)) ∧
    LocFin (points U) (fun n => densityMeasure U (positiveDensity h (a n) (k n))) := by
  constructor <;> intro K hK hKU <;>
    filter_upwards [ha.eventually (H K hK hKU)] with n hn
  · exact densityMeasure_finite hK hKU
      (continuousOn_const.mul (continuousOn_const.mul (hn.const_mul 2).rexp))
  · apply densityMeasure_finite hK hKU
    have hp : ContinuousOn (fun z => max 0 (k n + 2 * Real.log (1 / a n) -
        quantumCircle h z (a n))) K :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk (continuousOn_const.sub hn))
    exact hp.mul (continuousOn_const.mul (hn.const_mul 2).rexp)

#print axioms circleCeiling_glue
end CriticalFK.P52
