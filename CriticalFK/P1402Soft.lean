import CriticalFK.P1299Limit
import CriticalFK.P1299Cap
import CriticalFK.P1300Main

/-! P1402, model-independent part. The masses of single keys, compared with ONE weight locally uniformly
near almost every macroscopic point, give closeness of the clipped quotient in L¹ of the reference on
tubes. The key space is countable; no positivity or size of the weights is needed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace CriticalFK.P1402
open P1299

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The easy half of the portmanteau theorem, for real masses. -/
theorem open_mass [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X}
    (h : S03.WeakLimit μ ν) {O : Set X} (hO : IsOpen O) {r : ℝ} (hr : r < ν.real O) :
    ∀ᶠ j in atTop, r < (μ j).real O := by
  have := h.1
  have := h.2.1
  obtain ⟨χ, hb, h0, hl⟩ := P1300.exists_cutoffs hO
  have h1 := P1300.tendsto_cut hO hb hl ν (BoundedContinuousFunction.const X 1)
  simp only [BoundedContinuousFunction.const_apply, one_mul, integral_const, smul_eq_mul,
    mul_one, measureReal_restrict_apply_univ] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds hr)).exists
  filter_upwards [(h.2.2 (χ n)).eventually (lt_mem_nhds hn)] with j hj
  refine hj.trans_le ?_
  rw [← integral_indicator_one hO.measurableSet]
  refine integral_mono ((χ n).integrable _) ((integrable_const (1 : ℝ)).indicator hO.measurableSet)
    fun s => ?_
  by_cases hs : s ∈ O
  · rw [indicator_of_mem hs]; exact (le_abs_self _).trans (hb n s)
  · rw [indicator_of_notMem hs, h0 n s hs]

omit [BorelSpace X] in
/-- Of a cover of an open set, finitely many members keep almost all of the mass. -/
theorem finite_cover [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasure ν] {O : Set X}
    {V : X → Set X} (hV : ∀ s ∈ O, IsOpen (V s) ∧ s ∈ V s) {r : ℝ} (hr : r < ν.real O) :
    ∃ T : Finset O, r < ν.real (⋃ s ∈ T, V (s : X)) := by
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable (fun s : O => V s)
    fun s => (hV s s.2).1
  have hsub : O ⊆ ⋃ s ∈ T, V (s : X) := by
    rw [hT]; exact fun s hs => mem_iUnion.2 ⟨⟨s, hs⟩, (hV s hs).2⟩
  have := hTc.to_subtype
  have h1 : Tendsto (fun F : Finset T => ν (⋃ s ∈ F, V ((s : O) : X))) atTop
      (𝓝 (ν (⋃ s : T, V ((s : O) : X)))) := by
    rw [iUnion_eq_iUnion_finset]
    refine tendsto_measure_iUnion_atTop fun A B hAB => ?_
    exact biUnion_subset_biUnion_left fun s hs => hAB hs
  have h2 := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp h1
  have h3 : r < (ν (⋃ s : T, V ((s : O) : X))).toReal := by
    refine hr.trans_le (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
    rw [iUnion_subtype]; exact hsub
  obtain ⟨F, hF⟩ := (h2.eventually (lt_mem_nhds h3)).exists
  classical
  refine ⟨F.image Subtype.val, hF.trans_le (ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono fun x hx => ?_))⟩
  simp only [mem_iUnion, Finset.mem_image] at hx ⊢
  obtain ⟨s, hs, hx⟩ := hx
  exact ⟨s.1, ⟨s, hs, rfl⟩, hx⟩

section Gauss
variable {ι : Type} [Fintype ι]

/-- On a tube the Gaussian quotient lies between two positive constants. -/
theorem gauss_bounds {K : ℝ} (hK : 0 < K) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s z : ι → ℝ,
    (∀ i, K⁻¹ ≤ s i ∧ s i ≤ K ∧ |z i| ≤ K) → c ≤ gaussRatio s z ∧ gaussRatio s z ≤ C := by
  let c₁ := Real.exp (-(K ^ 3 / 4)) / Real.sqrt (2 * K)
  let C₁ := Real.exp (K ^ 2 / 2) / Real.sqrt (2 * K⁻¹)
  have hc₁ : 0 < c₁ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨∏ _i : ι, c₁, ∏ _i : ι, C₁, Finset.prod_pos fun _ _ => hc₁,
    Finset.prod_pos fun _ _ => hC₁, fun s z h => ?_⟩
  have hKi : 0 < K⁻¹ := inv_pos.2 hK
  have key : ∀ i, c₁ ≤ Real.exp (z i ^ 2 / 2 - z i ^ 2 / (4 * s i)) / Real.sqrt (2 * s i) ∧
      Real.exp (z i ^ 2 / 2 - z i ^ 2 / (4 * s i)) / Real.sqrt (2 * s i) ≤ C₁ := by
    intro i
    obtain ⟨h1, h2, h3⟩ := h i
    have hs : 0 < s i := hKi.trans_le h1
    have hz : z i ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hq0 : 0 ≤ z i ^ 2 / (4 * s i) := by positivity
    have hq : z i ^ 2 / (4 * s i) ≤ K ^ 3 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ K * s i := by
        calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ hK.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 hK.le
      nlinarith [sq_nonneg K]
    constructor
    · refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (by positivity)
        (Real.sqrt_le_sqrt (by linarith))
      nlinarith [sq_nonneg (z i)]
    · refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) (by positivity)
        (Real.sqrt_le_sqrt (by linarith))
  unfold gaussRatio
  exact ⟨Finset.prod_le_prod₀ (fun _ _ => hc₁.le) fun i _ => (key i).1,
    Finset.prod_le_prod₀ (fun i _ => hc₁.le.trans (key i).1) fun i _ => (key i).2⟩

end Gauss

omit [BorelSpace X] in
/-- A continuous function on an open set, cut at L, agrees up to δ with a bounded continuous one,
outside of small mass. -/
theorem cut_extension [NormalSpace X] (ν : Measure X) [IsFiniteMeasure ν] [ν.WeaklyRegular]
    {U : Set X} (hU : IsOpen U) {h : X → ℝ} (hc : ContinuousOn h U) (h0 : ∀ s ∈ U, 0 ≤ h s)
    {L : ℝ} (hL : 0 ≤ L) {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < ν.real U) :
    ∃ (G : X →ᵇ ℝ) (O : Set X), (∀ s, 0 ≤ G s) ∧ IsOpen O ∧ O ⊆ U ∧ r < ν.real O ∧
      ∀ s ∈ O, |min (h s) L - G s| < δ := by
  obtain ⟨F, hFU, hF, hFr⟩ := hU.exists_lt_isClosed (μ := ν) (r := ENNReal.ofReal r)
    ((ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).2 hr)
  have hm : ContinuousOn (fun s => min (h s) L) U := hc.inf continuousOn_const
  let f : F →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun s : F => min (h s) L)
    ((hm.mono hFU).domRestrict) L fun s => by
      rw [Real.norm_of_nonneg (le_min (h0 _ (hFU s.2)) hL)]; exact min_le_right _ _
  obtain ⟨G, hG, hGf⟩ := BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding
    f (a := 0) (b := L) (fun s => ⟨le_min (h0 _ (hFU s.2)) hL, min_le_right _ _⟩) hL
    hF.isClosedEmbedding_subtypeVal
  have hco : ContinuousOn (fun s => |min (h s) L - G s|) U := (hm.sub G.continuous.continuousOn).abs
  refine ⟨G, U ∩ (fun s => |min (h s) L - G s|) ⁻¹' Iio δ, fun s => (hG s).1,
    hco.isOpen_inter_preimage hU isOpen_Iio, inter_subset_left, ?_, fun s hs => hs.2⟩
  have hsub : F ⊆ U ∩ (fun s => |min (h s) L - G s|) ⁻¹' Iio δ := fun s hs => by
    refine ⟨hFU hs, ?_⟩
    have e : G s = min (h s) L := congrFun hGf ⟨s, hs⟩
    simp only [mem_preimage, e, sub_self, abs_zero, mem_Iio]
    exact hδ
  exact ((ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).1 hFr).trans_le
    (measureReal_mono hsub)

/-- Clipping at M does not see a factor above M / c. -/
theorem clip_cut {h g c M : ℝ} (hc : 0 < c) (hg : c ≤ g) (hM : 0 ≤ M) :
    min (h * g) M = min (min h (M / c) * g) M := by
  have hg0 : 0 < g := hc.trans_le hg
  rcases le_total h (M / c) with h1 | h1
  · rw [min_eq_left h1]
  · have h2 : M ≤ M / c * g := by
      calc M = M / c * c := (div_mul_cancel₀ _ hc.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
    rw [min_eq_right h1, min_eq_right h2, min_eq_right (h2.trans (mul_le_mul_of_nonneg_right h1 hg0.le))]

end CriticalFK.P1402
