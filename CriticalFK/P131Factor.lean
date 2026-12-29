import Mathlib.Probability.Kernel.CondDistrib

/-! P131: essential infimum over a kernel. A bound which holds for almost all auxiliary samples
gives a bound which does not read the auxiliary sample. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace CriticalFK.P131

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Essential infimum of `K x` for the measure `κ x`, through rational levels. -/
def low (κ : Kernel X Y) (K : X → Y → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  ⨅ q : ℚ, if κ x {y | K x y < (Real.toNNReal q : ℝ≥0∞)} = 0 then ⊤ else (Real.toNNReal q : ℝ≥0∞)

theorem measurable_low (κ : Kernel X Y) [IsSFiniteKernel κ] {K : X → Y → ℝ≥0∞} (hK : Measurable fun p : X × Y => K p.1 p.2) :
    Measurable (low κ K) := by
  refine Measurable.iInf fun q => Measurable.ite ?_ measurable_const measurable_const
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ) (measurableSet_lt hK measurable_const)) (measurableSet_singleton 0)

theorem low_le (κ : Kernel X Y) (K : X → Y → ℝ≥0∞) (x : X) : ∀ᵐ y ∂κ x, low κ K x ≤ K x y := by
  have h : ∀ᵐ y ∂κ x, ∀ q : ℚ, κ x {y | K x y < (Real.toNNReal q : ℝ≥0∞)} = 0 → ¬ K x y < (Real.toNNReal q : ℝ≥0∞) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases h : κ x {y | K x y < (Real.toNNReal q : ℝ≥0∞)} = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h' => absurd h' h
  filter_upwards [h] with y hy
  by_contra hlt
  obtain ⟨q, -, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hlt)
  by_cases h0 : κ x {y | K x y < (Real.toNNReal q : ℝ≥0∞)} = 0
  · exact hy q h0 h1
  · refine absurd h2 (not_lt.2 ((iInf_le _ q).trans ?_))
    rw [ite_eq_right h0]

theorem low_lt {κ : Kernel X Y} {K : X → Y → ℝ≥0∞} {x : X} {c : ℝ≥0∞} (h : low κ K x < c) :
    κ x {y | K x y < c} ≠ 0 := by
  obtain ⟨q, hq⟩ := iInf_lt_iff.1 h
  split_ifs at hq with h0
  · exact absurd hq not_top_lt
  · exact fun h1 => h0 (measure_mono_null (fun y (hy : K x y < _) => hy.trans hq) h1)

/-- A property which holds for the bounds `K x y` holds for the lower bound. -/
theorem low_spec {κ : Kernel X Y} {K : X → Y → ℝ≥0∞} {x : X} {Q : ℝ≥0∞ → Prop}
    (hQ : ∀ᵐ y ∂κ x, Q (K x y)) (mono : ∀ T T', T ≤ T' → Q T → Q T')
    (closed : ∀ T, (∀ T' > T, Q T') → Q T) : Q (low κ K x) := by
  refine closed _ fun T' hT' => ?_
  by_contra h
  refine low_lt hT' (measure_mono_null (fun y (hy : K x y < T') => ?_) hQ)
  exact fun h' => h (mono _ _ hy.le h')

/-- If the kernel charges the bad samples at most one half, the tail at most doubles. -/
theorem low_tail (κ : Kernel X Y) [IsSFiniteKernel κ] {μ : Measure X} [SFinite μ] {K K₀ : X → Y → ℝ≥0∞}
    (hK₀ : Measurable fun p : X × Y => K₀ p.1 p.2) {B : Set (X × Y)} (hK : ∀ x y, (x, y) ∉ B → K x y ≤ K₀ x y)
    (hone : ∀ᵐ x ∂μ, κ x univ = 1) (hB : ∀ᵐ x ∂μ, κ x (Prod.mk x ⁻¹' B) ≤ 2⁻¹) (t : ℝ≥0∞) :
    μ {x | t < low κ K x} ≤ 2 * (μ ⊗ₘ κ) {p | t < K₀ p.1 p.2} := by
  have hm : MeasurableSet {p : X × Y | t < K₀ p.1 p.2} := measurableSet_lt measurable_const hK₀
  have mf : Measurable fun x => κ x (Prod.mk x ⁻¹' {p : X × Y | t < K₀ p.1 p.2}) :=
    Kernel.measurable_kernel_prodMk_left hm
  rw [Measure.compProd_apply hm]
  have h1 : μ {x | t < low κ K x} ≤ μ {x | 2⁻¹ ≤ κ x (Prod.mk x ⁻¹' {p : X × Y | t < K₀ p.1 p.2})} := by
    refine measure_mono_ae ?_
    filter_upwards [hB, hone] with x hx h1x (hxt : t < low κ K x)
    show 2⁻¹ ≤ κ x (Prod.mk x ⁻¹' {p : X × Y | t < K₀ p.1 p.2})
    have h2 : (1 : ℝ≥0∞) ≤ κ x (Prod.mk x ⁻¹' B) + κ x (Prod.mk x ⁻¹' {p : X × Y | t < K₀ p.1 p.2}) := by
      rw [← h1x]
      refine le_trans (measure_mono_ae ?_) (measure_union_le _ _)
      filter_upwards [low_le κ K x] with y hy _
      by_cases h : (x, y) ∈ B
      · exact Or.inl h
      · exact Or.inr ((hxt.trans_le hy).trans_le (hK x y h))
    by_contra h3
    refine absurd h2 (not_le.2 ((ENNReal.add_lt_add_of_le_of_lt (hx.trans_lt (by simp)).ne hx (not_le.1 h3)).trans_eq ?_))
    exact ENNReal.inv_two_add_inv_two
  refine h1.trans ?_
  have h4 := mul_meas_ge_le_lintegral (μ := μ) mf 2⁻¹
  calc _ = 2 * (2⁻¹ * μ {x | 2⁻¹ ≤ κ x (Prod.mk x ⁻¹' {p : X × Y | t < K₀ p.1 p.2})}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right h4 _

/-- **Factor through an observation.** The bound is chosen before the property. -/
theorem factor {Ω F : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace F]
    [StandardBorelSpace F] (P : Measure Ω) [IsProbabilityMeasure P] {D : Ω → F} (hD : Measurable D)
    {K : Ω → ℝ≥0∞} (hK : Measurable K) :
    ∃ H : F → ℝ≥0∞, Measurable H ∧ (∀ᵐ ω ∂P, H (D ω) ≤ K ω) ∧
      ∀ Q : F → ℝ≥0∞ → Prop, (∀ᵐ ω ∂P, Q (D ω) (K ω)) → (∀ x T T', T ≤ T' → Q x T → Q x T') →
        (∀ x T, (∀ T' > T, Q x T') → Q x T) → ∀ᵐ x ∂P.map D, Q x (H x) := by
  let κ : Kernel F Ω := condDistrib id D P
  have hc : (P.map D) ⊗ₘ κ = P.map fun ω => (D ω, ω) :=
    compProd_map_condDistrib (X := D) (Y := id) (μ := P) hD.aemeasurable measurable_id.aemeasurable
  have mp : Measurable fun ω => (D ω, ω) := hD.prodMk measurable_id
  have mK : Measurable fun p : F × Ω => (fun _ : F => K) p.1 p.2 := hK.comp measurable_snd
  have mL : Measurable (low κ fun _ => K) := measurable_low κ mK
  refine ⟨low κ fun _ => K, mL, ?_, fun Q hQ mono closed => ?_⟩
  · have h2 : ∀ᵐ p ∂(P.map D) ⊗ₘ κ, low κ (fun _ => K) p.1 ≤ K p.2 := by
      refine (Measure.ae_compProd_iff (p := fun p : F × Ω => low κ (fun _ => K) p.1 ≤ K p.2)
        (measurableSet_le (mL.comp measurable_fst) mK)).2 ?_
      exact Eventually.of_forall fun x => low_le κ _ x
    rw [hc] at h2
    exact ae_of_ae_map mp.aemeasurable h2
  · obtain ⟨G, hG, mG, hG1⟩ : ∃ G ⊆ {ω | Q (D ω) (K ω)}, MeasurableSet G ∧ P Gᶜ = 0 := by
      obtain ⟨t, h1, h2, h3⟩ := exists_measurable_superset_of_null hQ
      exact ⟨tᶜ, fun ω hω => by_contra fun h => hω (h1 h), h2.compl, by rwa [compl_compl]⟩
    have mS : MeasurableSet {p : F × Ω | D p.2 = p.1 ∧ p.2 ∈ G} :=
      (measurableSet_eq_fun (hD.comp measurable_snd) measurable_fst).inter (measurable_snd mG)
    have h1 : ∀ᵐ x ∂P.map D, ∀ᵐ ω ∂κ x, D ω = x ∧ ω ∈ G := by
      refine Measure.ae_ae_of_ae_compProd (p := fun p : F × Ω => D p.2 = p.1 ∧ p.2 ∈ G) ?_
      rw [hc, ae_map_iff mp.aemeasurable mS]
      exact (measure_eq_zero_iff_ae_notMem.1 hG1).mono fun ω hω => ⟨rfl, not_notMem.1 hω⟩
    filter_upwards [h1] with x hx
    refine low_spec (Q := Q x) (hx.mono fun ω hω => ?_) (mono x) (closed x)
    have := hG hω.2
    rwa [mem_ofPred_eq, hω.1] at this

end CriticalFK.P131
