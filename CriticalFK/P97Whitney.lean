import CriticalFK.P97Slab
import CriticalFK.P94Moments
import CriticalFK.P96Final

/-!
# P97: U4.2-whitney

`U4_2_whitney_from` uses the subcritical packet of Lemma 4.2 and the barrier packet of Lemma 4.3 as
named hypotheses, and the ballot packet as the theorem of P95.  The two packets are theorems of P94
and P96, so `U4_2_whitney_of` has no hypothesis.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open S04
open P95 (fold)

/-- Clause 3: a small moment of the closed slab. -/
theorem slab_moment (hL : L4_3_barrier) {p γ₀ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hγ₀ : 0 < γ₀)
    (H : LayerBound p γ₀) {D : ℝ≥0∞} (hD : D < ⊤)
    (hball : ∀ γ ∈ Ioo γ₀ 2, ∫⁻ h, S01.normalizedChaos γ (restrictField hWin (fold h))
      (Metric.closedBall ⟨0, 2⟩ (39 / 20)) ^ (p / 4) ∂S01.wholePlaneLaw ≤ D) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ h, halfAreaBelow γ h (slab (-1 / 2) (1 / 2)) ^ q ∂pinnedLaw ≤ C := by
  obtain ⟨C, hC, h⟩ := low_moment hL hp hγ₀ H
  have hq : 0 < p / 4 := by have := hp.1; positivity
  refine ⟨p / 4, hq, C + D, ENNReal.add_lt_top.2 ⟨hC, hD⟩, fun γ hγ => ?_⟩
  have m1 : Measurable fun h => halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) :=
    ((Measure.measurable_coe (measurableSet_layer 3)).comp (measurable_half γ)).pow_const _
  have m2 : Measurable fun h => halfAreaBelow γ h (Metric.closedBall ⟨0, 2⟩ (39 / 20)) ^ (p / 4) :=
    ((Measure.measurable_coe measurableSet_closedBall).comp (measurable_half γ)).pow_const _
  calc ∫⁻ h, halfAreaBelow γ h (slab (-1 / 2) (1 / 2)) ^ (p / 4) ∂pinnedLaw
      ≤ ∫⁻ h, (halfAreaBelow γ h (boundaryLayer 3) ^ (p / 4) +
          halfAreaBelow γ h (Metric.closedBall ⟨0, 2⟩ (39 / 20)) ^ (p / 4)) ∂pinnedLaw := by
        refine lintegral_mono fun h => ?_
        refine (ENNReal.rpow_le_rpow ?_ hq.le).trans
          (ENNReal.rpow_add_le_add_rpow _ _ hq.le (by linarith [hp.2]))
        have e1 : halfAreaBelow γ h ({z | z.im = 0} ∪ boundaryLayer 3) ≤
            halfAreaBelow γ h (boundaryLayer 3) :=
          (measure_union_le _ _).trans (by rw [edge_null, zero_add])
        exact (measure_mono slab_subset).trans
          ((measure_union_le _ _).trans (add_le_add e1 le_rfl))
    _ = _ := lintegral_add_left m1 _
    _ ≤ C + D := by
        refine add_le_add (h γ hγ) ?_
        rw [P95.pinnedLaw_eq, lintegral_map m2 P95.measurable_fold]
        exact hball γ hγ

/-- Tent functions of the height. -/
def tent (N : ℕ) : BoundedContinuousFunction ℂ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max 0 (1 - 2 ^ N * |z.im|))
    (by fun_prop) 1 fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by have : 0 ≤ 2 ^ N * |z.im| := by positivity
                                   linarith)

theorem tent_apply (N : ℕ) (z : ℂ) : tent N z = max 0 (1 - 2 ^ N * |z.im|) := rfl

theorem tent_nonneg (N : ℕ) (z : ℂ) : 0 ≤ tent N z := le_max_left _ _

theorem tent_le (N : ℕ) (z : ℂ) : tent N z ≤ 1 :=
  max_le zero_le_one (by have : 0 ≤ 2 ^ N * |z.im| := by positivity
                         linarith)

theorem tent_edge (N : ℕ) {z : ℂ} (hz : z.im = 0) : tent N z = 1 := by
  rw [tent_apply, hz]; simp

/-- The integral of a tent against the slab area is at most the mass of the low layers. -/
theorem tent_integral_le (γ : ℝ) (h : PlaneField) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (H : halfAreaBelow γ h (boundaryLayer N) ≤ ENNReal.ofReal ε) :
    ∫ z, tent N z ∂(halfAreaBelow γ h).restrict (slab (-1 / 2) (1 / 2)) ≤ ε := by
  have hsl : MeasurableSet (slab (-1 / 2) (1 / 2)) :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      ((measurableSet_le Complex.measurable_re measurable_const).inter
        ((measurableSet_le measurable_const Complex.measurable_im).inter
          (measurableSet_le Complex.measurable_im measurable_const)))
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (tent_nonneg N))
    (tent N).continuous.aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  have hE : MeasurableSet ({z : ℂ | z.im = 0} ∪ boundaryLayer N) :=
    (measurableSet_eq_fun Complex.measurable_im measurable_const).union (measurableSet_layer N)
  calc ∫⁻ z in slab (-1 / 2) (1 / 2), ENNReal.ofReal (tent N z) ∂halfAreaBelow γ h
      ≤ ∫⁻ z in slab (-1 / 2) (1 / 2),
          ({z : ℂ | z.im = 0} ∪ boundaryLayer N).indicator (fun _ => 1) z ∂halfAreaBelow γ h := by
        refine setLIntegral_mono' hsl fun z hz => ?_
        by_cases hm : z ∈ {z : ℂ | z.im = 0} ∪ boundaryLayer N
        · rw [indicator_of_mem hm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (tent_le N z)
        · rw [indicator_of_notMem hm]
          rw [mem_union, not_or] at hm
          have h0 : 0 < z.im := lt_of_le_of_ne hz.2.2.1 fun h => hm.1 h.symm
          have h1 : (1 / 2 : ℝ) ^ N < z.im := by
            by_contra hc
            exact hm.2 (low_subset N hz.1 hz.2.1 h0 (not_lt.1 hc))
          have h2 : (1 : ℝ) ≤ 2 ^ N * z.im := by
            have h3 : (2 : ℝ) ^ N * (1 / 2) ^ N = 1 := by rw [← mul_pow]; norm_num
            rw [← h3]
            exact mul_le_mul_of_nonneg_left h1.le (by positivity)
          rw [tent_apply, abs_of_pos h0, max_eq_left (by linarith), ENNReal.ofReal_zero]
    _ ≤ halfAreaBelow γ h ({z : ℂ | z.im = 0} ∪ boundaryLayer N) := by
        rw [lintegral_indicator_const hE, one_mul]
        exact Measure.restrict_apply_le _ _
    _ ≤ ENNReal.ofReal ε := by
        refine (measure_union_le _ _).trans ?_
        rw [edge_null, zero_add]; exact H

/-- Clause 4: every limit in probability gives no mass to the free edge. -/
theorem clause_four {γ₀ : ℝ} (hγ₀ : γ₀ < 2)
    (h2 : ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ γ ∈ Ioo γ₀ 2,
      pinnedLaw {h | ENNReal.ofReal ε < halfAreaBelow γ h (boundaryLayer n)} ≤ ENNReal.ofReal δ)
    (A : PlaneField → Measure ℂ)
    (hf : ∀ᵐ h ∂pinnedLaw, IsFiniteMeasure (A h) ∧ A h (slab (-1 / 2) (1 / 2))ᶜ = 0)
    (hA : MeasureProbability pinnedLaw (𝓝[<] (2 : ℝ))
      (fun γ h => (halfAreaBelow γ h).restrict (slab (-1 / 2) (1 / 2))) A) :
    ∀ᵐ h ∂pinnedLaw, A h {z | z.im = 0} = 0 := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᵐ h ∂pinnedLaw, (A h {z | z.im = 0}).toReal ≤ 2 * ε := by
    intro ε hε
    rw [ae_iff]
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ => ?_) zero_le
    rw [zero_add]
    rcases eq_or_ne δ ⊤ with rfl | hδt
    · exact le_top
    obtain ⟨N, hN⟩ := h2 ε δ.toReal hε (ENNReal.toReal_pos hδ.ne' hδt)
    have h3 := (hA (tent N) ε hε).add_const δ
    rw [zero_add] at h3
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioo_mem_nhdsLT hγ₀] with γ hγ
    have h4 := hN N le_rfl γ hγ
    rw [ENNReal.ofReal_toReal hδt] at h4
    refine le_trans (measure_mono_ae ?_) ((measure_union_le _ _).trans (add_le_add le_rfl h4))
    filter_upwards [hf] with h hfin hbad
    have := hfin.1
    by_contra hn
    have hn' : ¬(h ∈ {ω | ε < |∫ x, tent N x ∂(halfAreaBelow γ ω).restrict (slab (-1 / 2) (1 / 2)) -
        ∫ x, tent N x ∂A ω|} ∨
        h ∈ {h | ENNReal.ofReal ε < halfAreaBelow γ h (boundaryLayer N)}) := hn
    rw [not_or] at hn'
    have i1 := tent_integral_le γ h N hε.le (not_lt.1 hn'.2)
    have i2 : |∫ x, tent N x ∂(halfAreaBelow γ h).restrict (slab (-1 / 2) (1 / 2)) -
        ∫ x, tent N x ∂A h| ≤ ε := not_lt.1 hn'.1
    have hE : MeasurableSet {z : ℂ | z.im = 0} :=
      measurableSet_eq_fun Complex.measurable_im measurable_const
    have i3 : (A h {z | z.im = 0}).toReal ≤ ∫ x, tent N x ∂A h := by
      have e : (A h {z | z.im = 0}).toReal =
          ∫ x, {z : ℂ | z.im = 0}.indicator (fun _ => (1 : ℝ)) x ∂A h := by
        rw [integral_indicator_const _ hE]; simp [Measure.real]
      rw [e]
      refine integral_mono ((integrable_const 1).indicator hE) ((tent N).integrable _) fun z => ?_
      by_cases hz : z ∈ {z : ℂ | z.im = 0}
      · rw [indicator_of_mem hz, tent_edge N hz]
      · rw [indicator_of_notMem hz]; exact tent_nonneg N z
    have i4 := (abs_le.1 i2).1
    exact hbad (by linarith)
  have hall : ∀ᵐ h ∂pinnedLaw, ∀ k : ℕ,
      (A h {z | z.im = 0}).toReal ≤ 2 * (1 / ((k : ℝ) + 1)) :=
    ae_all_iff.2 fun k => key _ (by positivity)
  filter_upwards [hall, hf] with h h1 h3
  have := h3.1
  have h5 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  have h6 := le_antisymm (ge_of_tendsto' h5 h1) ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 h6).resolve_right (measure_ne_top _ _)

/-- U4.2-whitney from the two named packets. -/
theorem U4_2_whitney_from (h1 : CriticalFK.S04.L4_2_subcritical) (h2 : CriticalFK.S04.L4_3_barrier) :
    CriticalFK.S04.U4_2_whitney := by
  obtain ⟨p₀, γ₁, hp₀, hγ₁, Hloc⟩ := loc_moment h1
  obtain ⟨p₁, γ₂, hp₁, hγ₂, Hball⟩ := ball_moment h1 (z := ⟨0, 2⟩) (r := 39 / 20) (R := 2)
    (by norm_num) (by norm_num) highDisk_le
  set p := (1 / 2 + p₀) / 2 with hpd
  have hp12 : 1 / 2 < p := by rw [hpd]; linarith [hp₀.1]
  have hpp : p < p₀ := by rw [hpd]; linarith [hp₀.1]
  have hp1 : p < 1 := hpp.trans hp₀.2
  have hp0 : 0 < p := by linarith
  set γ₀ := max (max γ₁ γ₂) ((1 / p + 2) / 2) with hγd
  have hinv : 1 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
  have g1 : γ₁ ≤ γ₀ := (le_max_left _ _).trans (le_max_left _ _)
  have g2 : γ₂ ≤ γ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have g3 : (1 / p + 2) / 2 ≤ γ₀ := le_max_right _ _
  have hlt : γ₀ < 2 := max_lt (max_lt hγ₁.2 hγ₂.2) (by linarith)
  have hγ0 : 0 < γ₀ := ((Real.sqrt_nonneg _).trans_lt hγ₁.1).trans_le g1
  have hgp : 1 < γ₀ * p := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right g3 hp0.le)
    have : (1 / p + 2) / 2 * p = (1 + 2 * p) / 2 := by field_simp
    rw [this]; linarith
  obtain ⟨D, hD, hloc⟩ := Hloc p ⟨hp0, hpp⟩
  obtain ⟨D', hD', hball⟩ := Hball ker_pinned measurable_rfold gauss_fold free_fold (p / 4)
    ⟨by positivity, by linarith [hp₁.1]⟩
  have HL := layer_bound P95.U4_2_ballot_of hp0 hγ0 hgp hD
    fun γ hγ => hloc γ ⟨g1.trans_lt hγ.1, hγ.2⟩
  have c2 := clause_two h2 ⟨hp0, hp1⟩ hγ0 HL
  exact ⟨p, γ₀, ⟨hp12, hp1⟩, ⟨hγ₁.1.trans_le g1, hlt⟩, hgp, clause_one HL, c2,
    slab_moment h2 ⟨hp0, hp1⟩ hγ0 HL hD' fun γ hγ => hball γ ⟨g2.trans_lt hγ.1, hγ.2⟩,
    fun A _ hf hA => clause_four hlt c2 A hf hA⟩

/-- **U4.2-whitney**, without any hypothesis. -/
theorem U4_2_whitney_of : CriticalFK.S04.U4_2_whitney :=
  U4_2_whitney_from P94.L4_2_subcritical_of P96.L4_3_barrier_of

end CriticalFK.P97
