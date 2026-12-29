import CriticalFK.S15StatementsLocal
import CriticalFK.P53Shift
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! P343: U8.2-conversion, U8.2-candidates and its density part (pp. 139–140), without hypotheses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P343
open S15

/-! ### Conversion -/

/-- A constant change of the line element leaves the extremal length unchanged. -/
theorem weightedEL_const {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (Γ : Set (Curve X)) {c : ℝ≥0∞} (hc : 0 < c) (hc' : c < ∞) :
    weightedEL A (fun _ => c) Γ = extremalLength A Γ := by
  have h0 : c ≠ 0 := hc.ne'
  have ht : c ≠ ∞ := hc'.ne
  have h20 : c ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have h2t : c ^ 2 ≠ ∞ := ENNReal.pow_ne_top ht
  have hE : ∀ ρ : X → ℝ≥0∞, S15.energy (A.withDensity (fun _ => c ^ 2)) ρ = c ^ 2 * S15.energy A ρ := by
    intro ρ
    rw [withDensity_const, S15.energy, S15.energy, lintegral_smul_measure, smul_eq_mul]
  have hL : ∀ ρ : X → ℝ≥0∞, (⨅ γ ∈ Γ, lineIntegral (fun x => ρ x * c) γ) =
      c * ⨅ γ ∈ Γ, lineIntegral ρ γ := by
    intro ρ
    have : ∀ γ : Curve X, lineIntegral (fun x => ρ x * c) γ = c * lineIntegral ρ γ := by
      intro γ
      rw [lineIntegral, lintegral_mul_const' _ _ ht, mul_comm, lineIntegral]
    simp only [this, ENNReal.mul_iInf_of_ne h0 ht]
  have hA : ∀ ρ : X → ℝ≥0∞, AdmissibleDensity (A.withDensity (fun _ => c ^ 2)) ρ ↔
      AdmissibleDensity A ρ := by
    intro ρ
    simp only [AdmissibleDensity, hE]
    refine and_congr_right fun _ => and_congr ?_ ?_
    · rw [ENNReal.mul_pos_iff]
      exact ⟨fun h => h.2, fun h => ⟨pos_iff_ne_zero.2 h20, h⟩⟩
    · constructor
      · intro h
        by_contra hn
        rw [not_lt, top_le_iff] at hn
        rw [hn, ENNReal.mul_top h20] at h
        exact lt_irrefl _ h
      · exact fun h => ENNReal.mul_lt_top (lt_top_iff_ne_top.2 h2t) h
  unfold weightedEL extremalLength
  refine iSup_congr fun ρ => iSup_congr_Prop (hA ρ) fun _ => ?_
  rw [hL, hE, mul_pow, ENNReal.mul_div_mul_left _ _ h20 h2t]

theorem U8_2_conversion_of : CriticalFK.S15.U8_2_conversion := by
  refine ⟨?_, fun U h τ => P53.criticalChaos_shift h τ, ?_, ?_⟩
  · intro U z r d i h J
    simp only [zoomPair, labelHeight, add_assoc]
  · intro d i
    have h2 : Real.exp ((i : ℝ) * Real.log 2) = (2 : ℝ) ^ i := by
      rw [mul_comm, Real.exp_mul, Real.exp_log two_pos, Real.rpow_intCast]
    refine ⟨?_, ?_, ?_⟩
    · rw [S14.boundaryFactor, labelHeight, Real.exp_add, h2]
    · have : 2 * labelHeight d i = (i : ℝ) * Real.log 2 + (i : ℝ) * Real.log 2 + 2 * d := by
        rw [labelHeight]; ring
      rw [S14.areaFactor, this, Real.exp_add, Real.exp_add, h2, two_mul i, zpow_add₀ (two_ne_zero' ℝ)]
    · rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  · exact fun A Γ c hc hc' => weightedEL_const A Γ hc hc'

/-! ### Candidates -/

section
variable {L Y : Type*} [MeasurableSpace L] [MeasurableSpace Y]

omit [MeasurableSpace L] [MeasurableSpace Y] in
theorem truncationBad_eq (c : S14.AtomCatalogue L Y) (n : ℕ) {δ : ℝ≥0∞} (hδ : δ ≤ 1) :
    c.truncationBad n δ = {l | n < c.count l} ∪ ⋃ j, ({l | j < c.count l} ∩ {l | c.weight l j < δ}) := by
  ext l
  simp only [S14.AtomCatalogue.truncationBad, S14.AtomCatalogue.minWeight, mem_ofPred_eq, mem_union,
    mem_iUnion, mem_inter_iff]
  refine or_congr_right ?_
  split_ifs with h
  · simp [h, hδ]
  · simp [Finset.inf_lt_iff]

theorem measurableSet_truncationBad {c : S14.AtomCatalogue L Y} (hc : c.IsMeasurable) (n : ℕ)
    {δ : ℝ≥0∞} (hδ : δ ≤ 1) : MeasurableSet (c.truncationBad n δ) := by
  rw [truncationBad_eq c n hδ]
  exact (measurableSet_lt measurable_const hc.1).union
    (MeasurableSet.iUnion fun j => (measurableSet_lt measurable_const hc.1).inter
      (measurableSet_lt (hc.2.2 j) measurable_const))

/-- One truncation of the whole catalogue (C7.25a). -/
theorem exists_truncation (μ : Measure L) [IsProbabilityMeasure μ] {c : S14.AtomCatalogue L Y}
    (hc : c.IsMeasurable) (hv : ∀ᵐ l ∂μ, c.ValidAt l) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ M : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ δ ≤ 1 ∧ μ (c.truncationBad M δ) < η := by
  let δ : ℕ → ℝ≥0∞ := fun n => ((n : ℝ≥0∞) + 1)⁻¹
  have hδ1 : ∀ n, δ n ≤ 1 := fun n => ENNReal.inv_le_one.2 le_add_self
  have hanti : Antitone fun n => c.truncationBad n (δ n) := by
    intro m n hmn l hl
    rcases hl with hl | hl
    · exact Or.inl (lt_of_le_of_lt hmn hl)
    · refine Or.inr (hl.trans_le (ENNReal.inv_le_inv.2 ?_))
      gcongr
  have hnull : μ (⋂ n, c.truncationBad n (δ n)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hv)
    intro l hl hval
    have hpos : 0 < c.minWeight l := by
      rw [S14.AtomCatalogue.minWeight, ite_eq_right hval.1.ne', Finset.lt_inf_iff ENNReal.zero_lt_top]
      exact fun j hj => hval.2.1 j (Finset.mem_range.1 hj)
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    have hn := mem_iInter.1 hl (max k (c.count l))
    rcases hn with hn | hn
    · exact absurd hn (not_lt.2 (le_max_right _ _))
    · refine absurd (hn.trans_le ?_) (not_lt.2 hk.le)
      refine ENNReal.inv_le_inv.2 (le_trans ?_ le_self_add)
      exact_mod_cast le_max_left _ _
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_truncationBad hc n (hδ1 n)).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hnull] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨n, δ n, ENNReal.inv_pos.2 (by finiteness), hδ1 n, hn⟩

/-- Weighted union bound for any coupling of the candidate draws (C7.25b). -/
theorem union_bound {V : Type*} [MeasurableSpace V] (μ : Measure L) [IsProbabilityMeasure μ]
    {c : S14.AtomCatalogue L Y} (hc : c.IsMeasurable) (n : ℕ) {δ : ℝ≥0∞} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (Q : Kernel L (ℕ → V)) [IsMarkovKernel Q] (bad : L → ℕ → Set V)
    (hb : ∀ j, MeasurableSet {p : L × V | p.2 ∈ bad p.1 j}) :
    (μ ⊗ₘ Q) {p | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j} ≤
      μ (c.truncationBad n δ) + δ⁻¹ * ∫⁻ l, ∑ j ∈ Finset.range (c.count l),
        c.weight l j * Q l {v | v j ∈ bad l j} ∂μ := by
  have hS : MeasurableSet {p : L × (ℕ → V) | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j} := by
    have : {p : L × (ℕ → V) | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j} =
        ⋃ j, ({p | j < c.count p.1} ∩
          (fun p : L × (ℕ → V) => (p.1, p.2 j)) ⁻¹' {p : L × V | p.2 ∈ bad p.1 j}) := by
      ext p; simp
    rw [this]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_lt measurable_const (hc.1.comp measurable_fst)).inter
        ((measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (hb j))
  have hB := measurableSet_truncationBad hc n hδ1
  have hδt : δ ≠ ∞ := (hδ1.trans_lt ENNReal.one_lt_top).ne
  rw [Measure.compProd_apply hS]
  calc ∫⁻ l, Q l (Prod.mk l ⁻¹' {p | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j}) ∂μ
      ≤ ∫⁻ l, ((c.truncationBad n δ).indicator 1 l + δ⁻¹ * ∑ j ∈ Finset.range (c.count l),
          c.weight l j * Q l {v | v j ∈ bad l j}) ∂μ := by
        refine lintegral_mono fun l => ?_
        by_cases hl : l ∈ c.truncationBad n δ
        · rw [indicator_of_mem hl]
          exact le_add_right prob_le_one
        · rw [indicator_of_notMem hl, zero_add, Finset.mul_sum]
          have hw : ∀ j < c.count l, δ ≤ c.weight l j := by
            intro j hj
            by_contra h
            refine hl ?_
            rw [truncationBad_eq c n hδ1]
            exact Or.inr (mem_iUnion.2 ⟨j, hj, not_le.1 h⟩)
          have hsub : Prod.mk l ⁻¹' {p : L × (ℕ → V) | ∃ j < c.count p.1, p.2 j ∈ bad p.1 j} ⊆
              ⋃ j ∈ Finset.range (c.count l), {v | v j ∈ bad l j} := by
            rintro v ⟨j, hj, hv⟩
            exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hv⟩
          refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
          refine Finset.sum_le_sum fun j hj => ?_
          rw [← mul_assoc]
          refine le_mul_of_one_le_left zero_le ?_
          rw [← ENNReal.inv_mul_cancel hδ.ne' hδt]
          gcongr
          exact hw j (Finset.mem_range.1 hj)
    _ = _ := by
        rw [lintegral_add_left (measurable_one.indicator hB), lintegral_indicator_one hB,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hδ.ne')]

end

theorem U8_2_candidates_of : CriticalFK.S15.U8_2_candidates := by
  intro L Y V _ _ _ μ _ c hc hv η hη
  obtain ⟨M, δ, h0, h1, hb⟩ := exists_truncation μ hc hv hη
  refine ⟨M, δ, h0, h1.trans_lt ENNReal.one_lt_top, hb, ?_⟩
  intro Q _ bad hbad i
  exact (union_bound μ hc M h0 h1 (Q i) (bad i) (hbad i)).trans (by gcongr)

/-! ### Density transport -/

theorem U8_2_candidates_transport_of : CriticalFK.S15.U8_2_candidates_transport := by
  intro Ω _ P _ D L hD hL A H C hA
  constructor
  · have hS : MeasurableSet {ω | H < D ω} := measurableSet_lt measurable_const hD
    have h1 : (P.withDensity D) (A \ {ω | H < D ω}) ≤ H * P A := by
      rw [withDensity_apply _ (hA.diff hS)]
      calc ∫⁻ ω in A \ {ω | H < D ω}, D ω ∂P ≤ ∫⁻ _ in A \ {ω | H < D ω}, H ∂P :=
            setLIntegral_mono' (hA.diff hS) fun ω hω => not_lt.1 hω.2
        _ = H * P (A \ {ω | H < D ω}) := setLIntegral_const _ _
        _ ≤ H * P A := by gcongr; exact sdiff_subset
    calc (P.withDensity D) A
        ≤ (P.withDensity D) ({ω | H < D ω} ∪ A \ {ω | H < D ω}) :=
          measure_mono fun ω hω => by
            by_cases h : ω ∈ {ω | H < D ω}
            · exact Or.inl h
            · exact Or.inr ⟨hω, h⟩
      _ ≤ _ := (measure_union_le _ _).trans (by gcongr)
  · intro h
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two hL.aemeasurable
      ((measurable_one (α := ℝ≥0∞) (β := Ω)).indicator hA).aemeasurable
    have e1 : ∫⁻ ω, (L * A.indicator (1 : Ω → ℝ≥0∞)) ω ∂P = (P.withDensity L) A := by
      rw [withDensity_apply _ hA, ← lintegral_indicator hA]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ A <;> simp [hω]
    have e2 : ∫⁻ ω, (A.indicator (1 : Ω → ℝ≥0∞) ω) ^ (2 : ℝ) ∂P = P A := by
      rw [← lintegral_indicator_one hA]
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ A <;> simp [hω]
    rw [e1, e2] at hcs
    refine hcs.trans ?_
    gcongr
    calc (∫⁻ ω, L ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (Real.exp C)) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          simpa only [ENNReal.rpow_two] using h
      _ = ENNReal.ofReal (Real.exp (C / 2)) := by
          rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos C), ← Real.exp_mul]
          congr 2
          ring

end CriticalFK.P343
