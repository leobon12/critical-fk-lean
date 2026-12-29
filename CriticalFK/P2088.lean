import CriticalFK.P2088Free
import CriticalFK.P1756
import CriticalFK.P1987Plan

/-! P2088: `P1987.Gap1`, the quiet keys. All discrepancies are at most P^(5/8) (Chebyshev for the retained slices, tubes for the free ones),
and they satisfy no fixed linear relation: `chunk_relation` if a free slice occurs in it, `blocks_relation` if not. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2088
open I01 P1431 P1406 P1298 P1955 P1402

theorem usual_iff {c : FiniteChartCode} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, completedReferenceLaw c (P j) {k | ¬ ok j k} ≤ ENNReal.ofReal ε) : Usual c P ok := by
  have hp := fun j => P1402.reference_probability c (P j)
  refine Metric.tendsto_nhds.2 fun ε hε => (h (ε / 2) (half_pos hε)).mono fun j hj => ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hj).trans_lt (half_lt_self hε)

/-- **A relation with a free slice** (the argument of `P1955.reference_small`). -/
theorem free_relation (c : FiniteChartCode) (hc : c.Separable) (v : Fin c.key.schema.chunks → ℤ) (j₀ : Fin c.key.schema.chunks)
    (hv : v j₀ ≠ 0) (hj : ¬ c.chunkRetained j₀) {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ q : ℤ,
      completedReferenceLaw c P {k | ∑ j, v j * keyDiscrepancy c k j = q} ≤ ENNReal.ofReal ε := by
  have hη : 0 < ε / 4 := by positivity
  set η := ε / 4
  obtain ⟨R, P₁, hrows⟩ := rows_tight c hc η hη
  obtain ⟨κ, P₂, hκ, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of
    P1428.Gap3_of c hc) R
  have hN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let δ := η / (sweepTotal c * (2 * Real.exp 1) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨C, P₃, hd⟩ := P1430.Gap5_of P1427.Gap2_of c hc δ hδ
  have hM : 0 ≤ sizeConst c |C| := by simp only [sizeConst]; positivity
  let θ := κ * η / (sizeConst c |C| + 1)
  have hθ : 0 < θ := by positivity
  obtain ⟨P₄, hdisc⟩ := eventually_atTop.1 ((tendsto_order.1 (discrepancy_vanishes c κ hκ)).2 _
    (ENNReal.ofReal_pos.2 hη))
  obtain ⟨P₅, hB⟩ := chunk_relation c v j₀ hv hj hθ
  refine ⟨max P₅ (max (max P₁ P₂) (max P₃ P₄)), fun p hp' hp1 q => ?_⟩
  have hp := (le_max_right _ _).trans hp'
  have g1 : P₁ ≤ p := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
  have g2 : P₂ ≤ p := ((le_max_right _ _).trans (le_max_left _ _)).trans hp
  have g3 : P₃ ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
  have g4 : P₄ ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
  have hp0 : 0 < p := by linarith
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  have hm : MeasurableSet {k : RawChartKey c | ∑ j, v j * keyDiscrepancy c k j = q} := (Set.to_countable _).measurableSet
  rw [completedReferenceLaw, Measure.compProd_apply hm]
  set μ := Measure.pi fun b => referenceBlockLaw c b p
  let G₁ : Set (BlockAtoms c) := {a | ∃ b i, R < |rowsOf c p a b i|}
  let G₂ : Set (BlockAtoms c) := {a | κ ≤ discrepancySize c p a}
  let U : Set (BlockAtoms c) := (longBlocks c δ p)ᶜ ∪ (G₁ ∪ (G₂ ∪ (supported c)ᶜ))
  have hmeas : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  have hU : μ U ≤ ENNReal.ofReal (3 * η) := by
    have u1 : μ (longBlocks c δ p)ᶜ ≤ ENNReal.ofReal η := by
      refine (short_blocks c p hp1 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
      have e : sweepTotal c * (2 * Real.exp 1 * δ) = sweepTotal c * (2 * Real.exp 1) /
          (sweepTotal c * (2 * Real.exp 1) + 1) * η := by simp only [δ]; field_simp
      rw [e]
      exact mul_le_of_le_one_left hη.le ((div_le_one (by positivity)).2 (by linarith))
    have u2 : μ G₁ ≤ ENNReal.ofReal η := hrows p g1 hp1
    have u3 : μ (supported c)ᶜ = 0 := blocks_supported c hc p hp1
    refine (measure_union_le _ _).trans ((add_le_add u1 ((measure_union_le _ _).trans
      (add_le_add u2 ((measure_union_le _ _).trans (add_le_add (hdisc p g4).le u3.le))))).trans
        (le_of_eq ?_))
    rw [add_zero, ← ENNReal.ofReal_add hη.le hη.le, ← ENNReal.ofReal_add hη.le (by positivity)]
    congr 1; ring
  have hpt : ∀ a, S13.kernelOrZero (nuisanceLaw c p) a (Prod.mk a ⁻¹' {k | ∑ j, v j * keyDiscrepancy c k j = q}) ≤
      (longBlocks c δ p).indicator (fun a => ENNReal.ofReal κ⁻¹ * total c (onPlane c v q a) p a) a +
        U.indicator (fun _ => 1) a := by
    intro a
    rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
    by_cases ha : a ∈ U
    · rw [indicator_of_mem ha]
      have := P562.nuisanceLaw_probability c p a
      exact prob_le_one.trans le_add_self
    · simp only [U, mem_union, mem_compl_iff, not_or, not_not] at ha
      obtain ⟨g0, g1, g2', g3⟩ := ha
      rw [indicator_of_mem g0]
      refine le_trans (law_le c (onPlane c v q a) p κ hp1 hκ a (hlow p g2 hp1 a g3 (fun b i => ?_)
        (not_le.1 g2').le)) le_self_add
      by_contra hn
      exact g1 ⟨b, i, not_le.1 hn⟩
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator (hmeas _),
    lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
  have hmean := plane_mean c hc v q δ |C| p (ENNReal.ofReal θ) (abs_nonneg C) hp1 (hB p ((le_max_left _ _).trans hp') hp1) fun b o n d =>
    (hd p g3 hp1 b o n d).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)
  have hfin : ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal θ * ENNReal.ofReal (sizeConst c |C|)) ≤
      ENNReal.ofReal η := by
    rw [← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (inv_pos.2 hκ).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : κ⁻¹ * (θ * sizeConst c |C|) = η * (sizeConst c |C| / (sizeConst c |C| + 1)) := by
      simp only [θ]; field_simp
    rw [e]
    exact mul_le_of_le_one_right hη.le ((div_le_one (by positivity)).2 (by linarith))
  refine (add_le_add ((mul_le_mul_right hmean _).trans hfin) hU).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add hη.le (by positivity)]
  congr 1; simp only [η]; ring

/-- **A relation without free slices.** -/
theorem kept_relation (c : FiniteChartCode) (v : Fin c.key.schema.chunks → ℤ) (hv : v ≠ 0) (h : ∀ j, v j ≠ 0 → c.chunkRetained j)
    {ε : ℝ} (hε : 0 < ε) : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ q : ℤ,
      completedReferenceLaw c P {k | ∑ j, v j * keyDiscrepancy c k j = q} ≤ ENNReal.ofReal ε := by
  obtain ⟨j₀, h0⟩ := Function.ne_iff.1 hv
  obtain ⟨P₀, hb⟩ := blocks_relation c v j₀ h0 (h j₀ h0) hε
  refine ⟨P₀, fun P hP hP1 q => ?_⟩
  have := fun b => P1402.block_probability c b P
  have := P1402.nuisance_markov c P
  let S : Set (BlockAtoms c) := {a | ∑ j, v j * blockDisc c a j = q}
  have hsub : {k : RawChartKey c | ∑ j, v j * keyDiscrepancy c k j = q} ⊆ {k | ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0} ∪ Prod.fst ⁻¹' S := by
    intro k hk
    by_cases hz : ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0
    · exact .inl hz
    · refine .inr (Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hk)
      by_cases hj : v j = 0
      · rw [hj, zero_mul, zero_mul]
      · have : k.2.1 j = 0 := by_contra fun h' => hz ⟨j, h j hj, h'⟩
        change _ = v j * (k.2.1 j + blockDisc c k.1 j)
        rw [this, zero_add]
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [P1756.key_retained_zero, zero_add, ← Measure.fst_apply (Set.to_countable S).measurableSet, completedReferenceLaw, Measure.fst_compProd]
  exact hb P hP hP1 q

theorem relation_usual (c : FiniteChartCode) (hc : c.Separable) (P : ℕ → ℝ) (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop)
    (v : Fin c.key.schema.chunks → ℤ) (hv : v ≠ 0) (q : ℤ) : Usual c P fun _ k => ∑ i, v i * keyDiscrepancy c k i ≠ q := by
  refine usual_iff fun ε hε => ?_
  obtain ⟨P₀, h⟩ : ∃ P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ q : ℤ,
      completedReferenceLaw c P {k | ∑ j, v j * keyDiscrepancy c k j = q} ≤ ENNReal.ofReal ε := by
    by_cases h : ∃ j, v j ≠ 0 ∧ ¬ c.chunkRetained j
    · obtain ⟨j, h1, h2⟩ := h
      exact free_relation c hc v j h1 h2 hε
    · exact kept_relation c v hv (fun j hj => by_contra fun h' => h ⟨j, hj, h'⟩) hε
  filter_upwards [hlim.eventually_ge_atTop P₀] with j hj
  simpa only [ne_eq, not_not] using h (P j) hj (hP j) q

/-- Retained slices at the exponent 5/8. -/
theorem chunks_small (c : FiniteChartCode) : Tendsto (fun P => ∑ b, ∑ i, completedReferenceLaw c P
    {k | (k.1 b).1.1 ∈ {a | P ^ (5 / 8 : ℝ) / (2 * (P1756.number c + 1)) ≤ |(rawDiscrepancy a i : ℝ)|}}) atTop (𝓝 0) := by
  have hN : 0 ≤ P1756.number c := Finset.sum_nonneg fun _ _ => by positivity
  rw [show (0 : ℝ≥0∞) = ∑ b : Fin c.blocks, ∑ _i : Fin (compiledLayout c b).chunks.length, 0 by simp]
  refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun i _ => ?_
  set A : ℝ := 2 * (P1756.number c + 1)
  have hA : 0 < A := by positivity
  have hlim : Tendsto (fun P : ℝ => 192 * Real.exp 5 * A ^ 2 * P ^ (-(1 / 4) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul (192 * Real.exp 5 * A ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (P1756.ofReal_lim hlim) (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 1] with P hP
  have hP0 : 0 < P := by linarith
  refine (P1756.key_block c P b {a | P ^ (5 / 8 : ℝ) / A ≤ |(rawDiscrepancy a i : ℝ)|}).le.trans ?_
  have hη : 0 < P ^ (-(3 / 8) : ℝ) / A := by positivity
  have e1 : P ^ (-(3 / 8) : ℝ) * P = P ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_add_one hP0.ne']; norm_num
  refine (measure_mono fun a ha => ?_).trans ((P1298.first_chebyshev c b P hP i _ hη).trans
    (ENNReal.ofReal_le_ofReal (le_of_eq ?_)))
  · change P ^ (-(3 / 8) : ℝ) / A ≤ |(rawDiscrepancy a i : ℝ)| / |P|
    rw [abs_of_pos hP0, le_div_iff₀ hP0, div_mul_eq_mul_div, e1]
    exact ha
  · have e2 : (P ^ (-(3 / 8) : ℝ)) ^ 2 * P = P ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hP0.le, ← Real.rpow_add_one hP0.ne']; norm_num
    rw [div_pow, div_mul_eq_mul_div, e2, Real.rpow_neg hP0.le]
    field_simp

/-- The three bad events cover the keys with a large discrepancy (`P1756.cover`). -/
theorem cover (c : FiniteChartCode) {P K δ : ℝ} (hP : 0 < P) (hK : K * √P ≤ P ^ (5 / 8 : ℝ) / 2)
    (hδ : P1756.number c * δ ≤ P ^ (5 / 8 : ℝ) / 2) :
    {k | ¬ ∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P ^ (5 / 8 : ℝ)} ⊆ {k | ∃ j, c.chunkRetained j ∧ k.2.1 j ≠ 0} ∪
      ({k | ∃ i, K < |(P1299.keyPair c P k).2 i|} ∪
        (⋃ b, ⋃ i, {k | (k.1 b).1.1 ∈ {a | δ ≤ |(rawDiscrepancy a i : ℝ)|}})) := by
  intro k hk
  by_contra hn
  simp only [mem_union, not_or, mem_iUnion, not_exists, mem_ofPred_eq, not_and, not_not, not_lt, not_le] at hn
  obtain ⟨h1, h2, h3⟩ := hn
  refine hk fun j => ?_
  have e1 : |(k.2.1 j : ℝ)| ≤ P ^ (5 / 8 : ℝ) / 2 := by
    by_cases hj : c.chunkRetained j
    · rw [h1 j hj, Int.cast_zero, abs_zero]; positivity
    · have h := h2 ⟨j, hj⟩
      have e : (P1299.keyPair c P k).2 ⟨j, hj⟩ = (k.2.1 j : ℝ) / √P := by
        simp only [P1299.keyPair, keyNuisance, j.2, ↓reduceDIte]
      rw [e, abs_div, abs_of_pos (Real.sqrt_pos.2 hP), div_le_iff₀ (Real.sqrt_pos.2 hP)] at h
      exact h.trans hK
  have e2 : |((∑ b, localDiscrepancy (compiledLayout c b) (k.1 b).1.1 j : ℤ) : ℝ)| ≤ P ^ (5 / 8 : ℝ) / 2 := by
    refine le_trans ?_ hδ
    rw [Int.cast_sum, P1756.number, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => (P1756.disc_le c k.1 b j).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ δ fun i _ => (h3 b i).le).trans ?_
    simp
  unfold keyDiscrepancy
  rw [Int.cast_add]
  exact (abs_add_le _ _).trans (by linarith)

theorem small_usual (c : FiniteChartCode) (hc : c.Separable) (P : ℕ → ℝ) (hP : ∀ j, 1 < P j) (hlim : Tendsto P atTop atTop) :
    Usual c P fun j k => ∀ i, |(keyDiscrepancy c k i : ℝ)| ≤ P j ^ (5 / 8 : ℝ) := by
  refine usual_iff fun ε hε => ?_
  have hP0 : ∀ j, 0 < P j := fun j => by linarith [hP j]
  have hN : 0 ≤ P1756.number c := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨K, hK, h1⟩ := P1756.nuisance_small c hc P hP0 hlim (half_pos hε)
  filter_upwards [h1, hlim.eventually ((tendsto_order.1 (chunks_small c)).2 _ (ENNReal.ofReal_pos.2 (half_pos hε))),
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)).comp hlim).eventually_ge_atTop (2 * K)] with j g1 g2 g4
  have hK' : K * √(P j) ≤ P j ^ (5 / 8 : ℝ) / 2 := by
    have e : P j ^ (5 / 8 : ℝ) = P j ^ (1 / 8 : ℝ) * √(P j) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (hP0 j)]; norm_num
    have g5 : 2 * K ≤ P j ^ (1 / 8 : ℝ) := g4
    rw [e]
    nlinarith [Real.sqrt_nonneg (P j)]
  have hδ2 : P1756.number c * (P j ^ (5 / 8 : ℝ) / (2 * (P1756.number c + 1))) ≤ P j ^ (5 / 8 : ℝ) / 2 := by
    have := Real.rpow_nonneg (hP0 j).le (5 / 8)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  refine (measure_mono (cover c (hP0 j) hK' hδ2)).trans ((measure_union_le _ _).trans ?_)
  rw [P1756.key_retained_zero, zero_add]
  refine ((measure_union_le _ _).trans (add_le_add g1
    (((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun b _ => measure_iUnion_fintype_le _ _)).trans g2.le))).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- **The quiet keys.** -/
theorem Gap1_of : CriticalFK.P1987.Gap1 := fun c hc _ P hP hlim =>
  ⟨small_usual c hc P hP hlim, fun v hv q => relation_usual c hc P hP hlim v hv q⟩

#print axioms Gap1_of

end CriticalFK.P2088
