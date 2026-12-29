import CriticalFK.P1956Mean
import CriticalFK.P1956Null

/-! P1956: the mass of the keys with a hit is small. Blocks with short retained words, large rows or large discrepancies and stages with short
free words are left out; on the others the normalizer is bounded below. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1956
open I01 P1298 P1431

/-- Conditional probability of a set of stages, where the normalizer is bounded below. -/
theorem law_set (c : FiniteChartCode) (P κ : ℝ) (hP : 1 < P) (hκ : 0 < κ) (a : BlockAtoms c) (S : Set (NuisanceStage c))
    (h : ENNReal.ofReal κ ≤ completionScale c P * ∑' n, nuisanceMass c P a n) :
    nuisanceLaw c P a S ≤ ENNReal.ofReal κ⁻¹ * (completionScale c P * ∑' n, if n ∈ S then nuisanceMass c P a n else 0) := by
  set M := S13.atomicLaw (nuisanceMass c P a)
  have htop : M univ ≠ ∞ := (P562.nuisanceMass_total_lt_top raw_law c P hP a).ne
  rw [← P309.atomicLaw_univ] at h
  have h0 : M univ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm h zero_le)) (not_le.2 hκ)
  have hS : M S = ∑' n, if n ∈ S then nuisanceMass c P a n else 0 := P1402.atomic_apply _ _
  have h1 : 1 ≤ ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right h _)
    rw [← ENNReal.ofReal_mul (inv_pos.2 hκ).le, inv_mul_cancel₀ hκ.ne', ENNReal.ofReal_one]
  change S13.normalizeOr _ M _ ≤ _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, htop⟩), Measure.smul_apply, smul_eq_mul, ← hS]
  calc (M univ)⁻¹ * M S = (M univ)⁻¹ * 1 * M S := by rw [mul_one]
    _ ≤ (M univ)⁻¹ * (ENNReal.ofReal κ⁻¹ * (completionScale c P * M univ)) * M S := by gcongr
    _ = ENNReal.ofReal κ⁻¹ * (completionScale c P * M S) * ((M univ)⁻¹ * M univ) := by ring
    _ = _ := by rw [ENNReal.inv_mul_cancel h0 htop, mul_one]

/-- The first marginal of the completed reference. -/
theorem block_marginal (c : FiniteChartCode) (P : ℝ) (S : Set (BlockAtoms c)) :
    completedReferenceLaw c P {k | k.1 ∈ S} = (Measure.pi fun b => referenceBlockLaw c b P) S := by
  have := fun b => blockLaw_probability c b P
  have := P562.nuisanceKernel_markov c P
  have h : (completedReferenceLaw c P).fst = Measure.pi fun b => referenceBlockLaw c b P := by
    rw [completedReferenceLaw, Measure.fst_compProd]
  rw [← h, Measure.fst_apply (Set.to_countable _).measurableSet]; rfl

/-- A hit is a hit of long words, or some word is short. -/
theorem hit_subset (c : FiniteChartCode) (hc : c.Separable) (w : Fin c.firsts → ℝ) (i₀ : ℕ) (κ lam ε δ P : ℝ) :
    {k : RawChartKey c | lam < P1923.lin c w (keyScales c P k) ∧ Hit P ε (κ * P1923.lin c w (keyScales c P k)) (keyWord c k i₀)} ⊆
      hitKeys c w i₀ κ lam ε δ P ∪ ({k | k.1 ∈ (longBlocks c δ P)ᶜ} ∪
        ⋃ i : FreeSweep c, {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime P}) := by
  intro k hk
  rw [mem_ofPred_eq, form_eq] at hk
  by_cases h1 : k.1 ∈ longBlocks c δ P
  swap; · exact Or.inr (Or.inl h1)
  by_cases h2 : ∃ i : FreeSweep c, ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime P
  · obtain ⟨i, hi⟩ := h2
    exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  push Not at h2
  refine Or.inl ⟨fun i => ⟨h2 i, fun he => ⟨hk.1, ?_⟩⟩, fun b j => ⟨h1 b j, fun he => ⟨hk.1, ?_⟩⟩⟩
  · have h3 := keyWord_free c k i.1.val i.2
    rw [dite_eq_left i.1.isLt] at h3
    have h4 : keyWord c k i₀ = k.2.2.2 i.1 := (congrArg (keyWord c k) he).symm.trans h3
    rw [← h4]; exact hk.2
  · have h3 := keyWord_retained c hc k b j.val j.isLt
    have h4 : (compiledLayout c b).sweeps[j.val] = i₀ := he
    rw [h4] at h3
    have h5 : keyWord c k i₀ = rawWord (k.1 b).1.1 j := h3
    rw [← h5]; exact hk.2

theorem small : Small := by
  intro c hc w i₀ hi₀ κ lam τ hκ hlam hτ
  let N : ℝ := Fintype.card (FreeSweep c)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  let θ := τ / (8 * (N + 1))
  have hθ : 0 < θ := by positivity
  have hdens := fun c hc => P1430.Gap5_of P1427.Gap2_of c hc
  obtain ⟨B, P₁, hrows⟩ := P1406.rows_tight c hc θ hθ
  obtain ⟨κ₀, P₂, hκ₀, hlow⟩ := lower_mass c (P1429.Gap4_of P1426.Gap1_of P1427.Gap2_of P1428.Gap3_of c hc) B
  let θ' := min θ (θ * κ₀)
  have hθ' : 0 < θ' := lt_min hθ (by positivity)
  choose δf Pf hδf hshort using fun i : FreeSweep c => P1431.Gap6_of hdens c hc i.1 i.2 θ' hθ'
  have hsN : 0 ≤ sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ⟩ : ∃ δ : ℝ, (δ ≤ θ / (sweepTotal c * (2 * Real.exp 1) + 1) ∧ ∀ i, δ ≤ δf i) ∧ 0 < δ := by
    have a1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ θ / (sweepTotal c * (2 * Real.exp 1) + 1) := by
      filter_upwards [Ioo_mem_nhdsGT (show 0 < θ / (sweepTotal c * (2 * Real.exp 1) + 1) by positivity)] with x hx using hx.2.le
    have a2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, δ ≤ δf i :=
      eventually_all.2 fun i => by filter_upwards [Ioo_mem_nhdsGT (hδf i)] with x hx using hx.2.le
    exact ((a1.and a2).and self_mem_nhdsWithin).exists
  obtain ⟨C, hC, hmean⟩ := hit_mean c hc w hi₀ hκ hlam hδ
  let ε := min (min (κ * lam / 2) 1) (θ * κ₀ / C)
  have hε : 0 < ε := by positivity
  have e1 : ε ≤ κ * lam / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ θ * κ₀ / C := min_le_right _ _
  obtain ⟨P₃, hmean⟩ := hmean ε hε e1 e2
  refine ⟨ε, hε, e1.trans (half_le_self (by positivity)), fun P hP1 hP => ?_⟩
  have hdisc := hP.eventually ((tendsto_order.1 (discrepancy_vanishes c κ₀ hκ₀)).2 _ (ENNReal.ofReal_pos.2 hθ))
  filter_upwards [hdisc, hP.eventually_ge_atTop (max (max P₁ P₂) P₃), eventually_all.2 fun i => hP.eventually_ge_atTop (Pf i)] with j hj1 hj2 hj3
  have hj4 := hP1 j
  set p := P j
  have := fun b => blockLaw_probability c b p
  have := P562.nuisanceKernel_markov c p
  set μ := Measure.pi fun b => referenceBlockLaw c b p
  have hmeas : ∀ S : Set (BlockAtoms c), MeasurableSet S := fun S => (Set.to_countable _).measurableSet
  let G₁ : Set (BlockAtoms c) := {a | ∃ b i, B < |rowsOf c p a b i|}
  let G₂ : Set (BlockAtoms c) := {a | κ₀ ≤ discrepancySize c p a}
  have hG : μ (G₁ ∪ G₂) ≤ ENNReal.ofReal (2 * θ) := by
    refine (measure_union_le _ _).trans ((add_le_add (hrows p ((le_max_left _ _).trans ((le_max_left _ _).trans hj2)) hj4) hj1.le).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_add hθ.le hθ.le, two_mul]
  have hlow' : ∀ a ∈ supported c, a ∉ G₁ ∪ G₂ → ENNReal.ofReal κ₀ ≤ completionScale c p * ∑' n, nuisanceMass c p a n := by
    intro a ha hn
    rw [mem_union, not_or] at hn
    refine hlow p ((le_max_right _ _).trans ((le_max_left _ _).trans hj2)) hj4 a ha (fun b i => ?_) (not_le.1 hn.2).le
    by_contra h
    exact hn.1 ⟨b, i, not_le.1 h⟩
  have b1 : completedReferenceLaw c p {k | k.1 ∈ (longBlocks c δ p)ᶜ} ≤ ENNReal.ofReal θ := by
    rw [block_marginal]
    refine (short_blocks c p hj4 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by positivity)] at hδ1
    nlinarith [Real.exp_pos 1]
  have b2 : ∀ i : FreeSweep c, completedReferenceLaw c p {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p} ≤ ENNReal.ofReal (4 * θ) := by
    intro i
    have hT := peelingTime_pos hj4
    refine (measure_mono fun k hk => ?_).trans ((short_reference c hc p hj4 i.1 (δf i) κ₀ θ hκ₀ hθ (G₁ ∪ G₂) hlow').trans ?_)
    · exact lt_of_lt_of_le hk (mul_le_mul_of_nonneg_right (hδ2 i) hT.le)
    · have h1 : μ {a | ENNReal.ofReal (θ * κ₀) ≤ shortTotal c p a i.1 (δf i)} ≤ ENNReal.ofReal θ :=
        (measure_mono fun a ha => (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans ha).trans
          ((hshort i p (hj3 i) hj4).trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
      refine (add_le_add (add_le_add hG h1) le_rfl).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_add (by positivity) hθ.le, ← ENNReal.ofReal_add (by positivity) hθ.le]
      congr 1; ring
  have b3 : completedReferenceLaw c p (hitKeys c w i₀ κ lam ε δ p) ≤ ENNReal.ofReal (3 * θ) := by
    let U : Set (BlockAtoms c) := (G₁ ∪ G₂) ∪ (supported c)ᶜ
    have hU : μ U ≤ ENNReal.ofReal (2 * θ) := by
      refine (measure_union_le _ _).trans ((add_le_add hG (blocks_supported c hc p hj4).le).trans (le_of_eq (add_zero _)))
    rw [completedReferenceLaw, Measure.compProd_apply (Set.to_countable _).measurableSet]
    have hpt : ∀ a, S13.kernelOrZero (nuisanceLaw c p) a (Prod.mk a ⁻¹' hitKeys c w i₀ κ lam ε δ p) ≤
        ENNReal.ofReal κ₀⁻¹ * hitTotal c w i₀ κ lam ε δ p a + U.indicator (fun _ => 1) a := by
      intro a
      rw [S13.kernelOrZero_apply _ (measurable_of_countable _)]
      by_cases ha : a ∈ U
      · rw [indicator_of_mem ha]
        have := P562.nuisanceLaw_probability c p a
        exact prob_le_one.trans le_add_self
      · have ha' := ha
        simp only [U, mem_union, mem_compl_iff, not_or, not_not] at ha'
        exact le_trans (law_set c p κ₀ hj4 hκ₀ a _ (hlow' a ha'.2 (by rw [mem_union, not_or]; exact ha'.1))) le_self_add
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_right _ (measurable_of_countable _), lintegral_indicator_const (hmeas _), one_mul, lintegral_const_mul _ (measurable_of_countable _)]
    have h1 : ENNReal.ofReal κ₀⁻¹ * ENNReal.ofReal (C * ε) ≤ ENNReal.ofReal θ := by
      rw [← ENNReal.ofReal_mul (inv_pos.2 hκ₀).le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ hC] at e3
      rw [inv_mul_le_iff₀ hκ₀]; linarith
    refine (add_le_add ((mul_le_mul_right (hmean p ((le_max_right _ _).trans hj2) hj4) _).trans h1) hU).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_add hθ.le (by positivity)]; congr 1; ring
  have b4 : completedReferenceLaw c p (⋃ i : FreeSweep c, {k | ((k.2.2.2 i.1).length : ℝ) < δ * F05.peelingTime p}) ≤ ENNReal.ofReal (N * (4 * θ)) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ => b2 i).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN0]
  refine (measure_mono (hit_subset c hc w i₀ κ lam ε δ p)).trans ((measure_union_le _ _).trans ((add_le_add b3 ((measure_union_le _ _).trans (add_le_add b1 b4))).trans ?_))
  rw [← ENNReal.ofReal_add hθ.le (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : θ * (8 * (N + 1)) = τ := div_mul_cancel₀ _ (by positivity)
  nlinarith

end CriticalFK.P1956
