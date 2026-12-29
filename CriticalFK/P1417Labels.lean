import CriticalFK.P1423Upper
import CriticalFK.P1425
import CriticalFK.P546Mesh

/-! P1417. One normalized ordinary extraction. If the traversal test passes at every fixed
backward offset, then the upper comparison factor is finite: the lower factor cannot be infinite
at a normalized extraction, so for one K fewer than a tenth of the labels have large traversal
costs; at the other labels the test bounds the winding quantile, and the upper covers apply. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1417
open S17

/-- The shell covers of `I01.OrdinaryShortcutInput` for the event that cheap circuits occur at
infinitely many scales (liminf in place of limsup) -/
def LiminfCovers (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (q a b : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω),
    ∃ g', WiderBand I01.shellGeometry g' ∧
      ShellTransfer x.val.law (x.val.passage ξ.val 0) (x.val.metric ξ D) g'
        (fun K i => {ω | liminf (fun j => normalizedWinding (x.val.passage ξ.val i)
          I01.shellGeometry I01.prototypeShell j ω) atTop ≤ ENNReal.ofReal K})
        (LowerPrototype (x.val.passage ξ.val) I01.shellGeometry I01.prototypeShell)
        ξ.val (1 / 10) q a b

/-- The traversal test at one scale, in units of the winding quantile. -/
def Good (e : I01.QuantileLevels) (d : ℝ) (n : ℕ) : Prop :=
  ENNReal.ofReal (1 - e.lower) ≤
    I01.traversalLaw n (Ici (ENNReal.ofReal (d * I01.quantileSequence e n)))

theorem traversalLaw_probability (n : ℕ) : IsProbabilityMeasure (I01.traversalLaw n) := by
  have := (P514.OrdinaryProbability_of ((2 : ℝ) ^ n) (by positivity)).2.2.2
  exact (Measure.isProbabilityMeasure_map_iff (P372.measurable_traversalCost
    P514.palmPassage_reader 0 _ _).aemeasurable).2 this

theorem Good.tail {e : I01.QuantileLevels} (he : e.Positive) {d : ℝ} {n : ℕ} (h : Good e d n) :
    I01.traversalLaw n (Iio (ENNReal.ofReal (d * I01.quantileSequence e n))) ≤
      ENNReal.ofReal e.lower := by
  have := traversalLaw_probability n
  rw [← compl_Ici, prob_compl_eq_one_sub measurableSet_Ici, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (e.lower + (1 - e.lower)) := by simp
    _ = ENNReal.ofReal e.lower + ENNReal.ofReal (1 - e.lower) :=
      ENNReal.ofReal_add he.2.2.1.le (by linarith [he.2.2.2])
    _ ≤ _ := add_le_add le_rfl h

theorem traversal_marginal {Ω : Type} [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω)
    (ξ : ℝ) (i : ℤ) (k : ℕ) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    z.val.law {ω | traversalCost (z.val.passage ξ i) ω k I01.shellGeometry
      I01.prototypeShell ∈ B} = I01.traversalLaw (((z.val.index k : ℤ) - i).toNat) B := by
  obtain ⟨hm, hl⟩ := z.property.1.2.2.2.2.2.2.2.1 i k
  have hw := P372.measurable_traversalCost P514.palmPassage_reader 0 I01.shellGeometry
    I01.prototypeShell
  have hp : z.val.perimeter i k = (2 : ℝ) ^ (((z.val.index k : ℤ) - i).toNat) := rfl
  rw [I01.traversalLaw, Measure.map_apply hw hB, ← hp, ← hl, Measure.map_apply hm (hw hB)]
  rfl

section One
variable {Ω : Type} [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω)
  {e : I01.QuantileLevels} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {q a b : ℝ}

/-- The units are the winding quantiles of the level `e`. -/
def Normalized (e : I01.QuantileLevels) (ξ : ℝ) : Prop :=
  (z.val.passage ξ 0).denominator = fun k => I01.quantileSequence e (z.val.index k)

variable {z}

theorem Normalized.unit {ξ : ℝ} (h : Normalized z e ξ) (i : ℤ) (k : ℕ) :
    (z.val.passage ξ i).denominator k =
      I01.quantileSequence e (z.val.index k) * S18.weight ξ i := by
  have h0 : z.val.unit k = I01.quantileSequence e (z.val.index k) := by
    have := congrFun h k
    simpa [I01.OrdinaryData.passage, S18.weight_zero] using this
  rw [← h0]; rfl

theorem index_tendsto (z : I01.OrdinaryExtractions Ω) (i : ℤ) :
    Tendsto (fun k => ((z.val.index k : ℤ) - i).toNat) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [z.property.1.1.tendsto_atTop.eventually_ge_atTop (B + i.toNat)] with k hk
  omega

/-- A bound of the quantile at the offset i bounds the normalized winding cost there. -/
theorem winding_failure (hv : I01.WindingQuantiles) (he : e.Positive) (hz : Normalized z e ξ.val)
    {K : ℝ} (hK : 0 < K) {i : ℤ}
    (h : ∀ᶠ k in atTop, I01.quantileSequence e (((z.val.index k : ℤ) - i).toNat) ≤
      K * (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val i)) :
    ∀ᶠ k in atTop, z.val.law {ω | normalizedWinding (z.val.passage ξ.val i) I01.shellGeometry
      I01.prototypeShell k ω ≤ ENNReal.ofReal (2 * K)}ᶜ ≤ ENNReal.ofReal e.upper := by
  filter_upwards [(index_tendsto z i).eventually (P1423.winding_tail hv e he), h] with k htail hk
  refine le_trans ?_ htail
  rw [← P1423.winding_marginal z ξ.val i k measurableSet_Iic.compl]
  have hd : 0 < (z.val.passage ξ.val i).denominator k := by
    rw [hz.unit]; exact mul_pos (S18.A_pos ..) (P381.weight_pos _ _)
  refine measure_mono fun ω hω hcost => hω ?_
  change windingCost _ ω k _ _ / ENNReal.ofReal _ ≤ _
  rw [P370.normalized_le hd (by positivity)]
  refine (mem_Iic.1 hcost).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hz.unit]
  linarith

/-- Finite upper factor from quantile bounds at many labels, for infinitely many N. -/
theorem finite_of_labels (hv : I01.WindingQuantiles) (he : e.Positive) (heq : e.upper ≤ q)
    (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hX : ExtractionInput z.val.law (z.val.passage ξ.val) (z.val.metric ξ D)
      I01.shellGeometry I01.prototypeShell ξ.val (1 / 10) q a b)
    (hL : LiminfCovers ξ D q a b) (hz : Normalized z e ξ.val)
    {I : Set ℕ} {G : ℕ → Finset ℤ} {K : ℝ} (hI : ∀ J, ∃ N ∈ I, J ≤ N) (hK : 0 < K)
    (hG : ∀ N ∈ I, S15.GoodLabels (1 / 10) N (G N) ∧ ∀ i ∈ G N, ∀ᶠ k in atTop,
      I01.quantileSequence e (((z.val.index k : ℤ) - i).toNat) ≤
        K * (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val i)) :
    (z.val.comparison ξ D).C 0 < ∞ := by
  obtain ⟨hμ, hDm, -, hE, hreg, -, -⟩ := hX
  obtain ⟨g', hg', hcov⟩ := hL Ω z
  have hC := (P546.upper_local (P366.L9_2_upper_of P365.U9_upper_chain_of)
    hμ hDm (hE 0).2.2 (hE 0).1 hg'.1 ξ.property (by norm_num) (by norm_num) hq hq1 ha hb
    (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) hcov I G (2 * K) hI (by positivity)
    fun N hN => ⟨(hG N hN).1, fun i hi => P1423.liminf_event
      ((winding_failure hv he hz hK ((hG N hN).2 i hi)).mono fun k hk =>
        hk.trans (ENNReal.ofReal_le_ofReal heq))⟩).1
  rw [I01.ordinary_upperOptimum]
  have hle : S18.upperOptimum (finiteUpper z.val.law (z.val.passage ξ.val 0)
      (z.val.metric ξ D)) ≤ ((Real.toNNReal (2 * K / a) : ℝ≥0) : ℝ≥0∞) :=
    sInf_le ⟨_, rfl, hC⟩
  exact hle.trans_lt ENNReal.coe_lt_top

/-- At a normalized extraction the lower factor is not infinite. -/
theorem not_all_lower (hv : I01.WindingQuantiles) (he : e.Positive)
    (hX : ExtractionInput z.val.law (z.val.passage ξ.val) (z.val.metric ξ D)
      I01.shellGeometry I01.prototypeShell ξ.val (1 / 10) q a b)
    (hz : Normalized z e ξ.val) :
    ¬ ∀ c : ℝ≥0, Lower z.val.law (z.val.passage ξ.val 0) (z.val.metric ξ D) c := by
  intro hall
  obtain ⟨hμ, -, hband, hE, hreg, -, -⟩ := hX
  have h0 := (P1425.infinite_retest (hE 0).1 (hE 0).2.1 (hE 0).2.2 hband
    (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) hall (2 * 1)).2
  have hev := winding_failure (ξ := ξ) (z := z) hv he hz one_pos (i := 0)
    (Eventually.of_forall fun k => by simp [S18.weight_zero])
  have hp : ENNReal.ofReal (1 - e.upper) ≤ limsup (fun k => z.val.law
      {ω | normalizedWinding (z.val.passage ξ.val 0) I01.shellGeometry I01.prototypeShell k ω ≤
        ENNReal.ofReal (2 * 1)}) atTop := by
    refine le_limsup_of_frequently_le (hev.mono fun k hk => ?_).frequently
    rw [prob_compl_eq_one_sub (measurableSet_le (P372.measurable_normalizedWinding (hE 0).2.1 _ _ k)
      measurable_const)] at hk
    rw [ENNReal.ofReal_sub _ he.1.le, ENNReal.ofReal_one]
    exact tsub_le_iff_tsub_le.1 hk
  rw [h0] at hp
  exact absurd hp (not_le.2 (ENNReal.ofReal_pos.2 (by linarith [he.2.1])))

/-- The labels in [N, 2N] with large traversal costs at the threshold K. -/
def heavy (z : I01.OrdinaryExtractions Ω) (ξ q K : ℝ) (N : ℕ) : Finset ℤ :=
  (Finset.Icc (N : ℤ) (2 * N)).filter fun i => z.val.law
    (LowerPrototype (z.val.passage ξ) I01.shellGeometry I01.prototypeShell K i)ᶜ ≤
      ENNReal.ofReal q

/-- For one K, fewer than a tenth of the labels are heavy, for all large N. -/
theorem few_heavy (hv : I01.WindingQuantiles) (he : e.Positive)
    (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hX : ExtractionInput z.val.law (z.val.passage ξ.val) (z.val.metric ξ D)
      I01.shellGeometry I01.prototypeShell ξ.val (1 / 10) q a b)
    (hz : Normalized z e ξ.val) :
    ∃ K : ℝ, 0 < K ∧ ∃ J, ∀ N ≥ J, ((heavy z ξ.val q K N).card : ℝ) < 1 / 10 * N := by
  by_contra hcon
  push Not at hcon
  refine not_all_lower hv he hX hz fun c => ?_
  obtain ⟨hμ, hDm, -, hE, hreg, -, g', hg', hT⟩ := hX
  rcases eq_or_ne c 0 with rfl | hc
  · exact Eventually.of_forall fun ω => lowerAt_zero _ _ _
  have hc' : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.eq h.symm))
  have hL := P546.lower_local P366.L9_2_lower_of hμ hDm (hE 0).2.2 (hE 0).1 hg'.1 hg'.2.1 ξ.property (by norm_num)
    (by norm_num) hq hq1 ha hb (hreg.mono fun ω hω => ⟨hω.1, (hω.2 0).1⟩) hT
    {N | 1 / 10 * (N : ℝ) ≤ (heavy z ξ.val q (c * b) N).card} (heavy z ξ.val q (c * b)) (c * b)
    (fun J => by
      obtain ⟨N, hN, h⟩ := hcon (c * b) (mul_pos hc' hb) J
      exact ⟨N, h, hN⟩) (mul_pos hc' hb)
    (fun N hN => ⟨⟨fun i hi => Finset.mem_Icc.1 (Finset.mem_filter.1 hi).1, hN⟩,
      fun i hi => (Finset.mem_filter.1 hi).2⟩)
  have h3 : Real.toNNReal ((c : ℝ) * b / b) = c := by
    rw [mul_div_cancel_right₀ _ hb.ne', Real.toNNReal_coe]
  rwa [h3] at hL

/-- At a label which is not heavy the traversal test bounds the winding quantile. -/
theorem quantile_of_light (he : e.Positive) (heq : e.lower ≤ q) (hz : Normalized z e ξ.val)
    {K d : ℝ} (hK : 0 < K) (hd : 0 < d) {i : ℤ}
    (hgood : ∀ᶠ k in atTop, Good e d (((z.val.index k : ℤ) - i).toNat))
    (hi : ¬ z.val.law (LowerPrototype (z.val.passage ξ.val) I01.shellGeometry
      I01.prototypeShell K i)ᶜ ≤ ENNReal.ofReal q) :
    ∀ᶠ k in atTop, I01.quantileSequence e (((z.val.index k : ℤ) - i).toNat) ≤
      K / d * (I01.quantileSequence e (z.val.index k) * S18.weight ξ.val i) := by
  have hl := (not_le.1 hi).trans_le (P372.measure_le_liminf z.val.law _
    (fun k => {ω | normalizedTraversal (z.val.passage ξ.val i) I01.shellGeometry
      I01.prototypeShell k ω < ENNReal.ofReal K})
    (Eventually.of_forall fun ω hω => by
      have h : limsup (fun k => normalizedTraversal (z.val.passage ξ.val i) I01.shellGeometry
        I01.prototypeShell k ω) atTop < ENNReal.ofReal K := not_le.1 hω
      exact eventually_lt_of_limsup_lt h))
  filter_upwards [eventually_lt_of_lt_liminf hl, hgood] with k hk hg
  by_contra hcon
  refine absurd ((Good.tail he hg).trans (ENNReal.ofReal_le_ofReal heq)) (not_le.2 (hk.trans_le ?_))
  rw [← traversal_marginal z ξ.val i k measurableSet_Iio]
  have hden : 0 < (z.val.passage ξ.val i).denominator k := by
    rw [hz.unit]; exact mul_pos (S18.A_pos ..) (P381.weight_pos _ _)
  refine measure_mono fun ω hω => ?_
  have hω' : traversalCost (z.val.passage ξ.val i) ω k I01.shellGeometry I01.prototypeShell /
      ENNReal.ofReal ((z.val.passage ξ.val i).denominator k) < ENNReal.ofReal K := hω
  rw [P370.normalized_lt hden hK.le, hz.unit] at hω'
  refine lt_of_lt_of_le hω' (ENNReal.ofReal_le_ofReal ?_)
  have h1 := (not_le.1 hcon).le
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at h1
  linarith

/-- Passed traversal tests at all fixed backward offsets give a finite upper factor. -/
theorem finite_of_good (hv : I01.WindingQuantiles) (he : e.Positive) (heu : e.upper ≤ q)
    (hel : e.lower ≤ q) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hX : ExtractionInput z.val.law (z.val.passage ξ.val) (z.val.metric ξ D)
      I01.shellGeometry I01.prototypeShell ξ.val (1 / 10) q a b)
    (hL : LiminfCovers ξ D q a b) (hz : Normalized z e ξ.val) {d : ℝ} (hd : 0 < d)
    (hgood : ∀ l : ℕ, ∀ᶠ k in atTop, Good e d (z.val.index k - l)) :
    (z.val.comparison ξ D).C 0 < ∞ := by
  obtain ⟨K, hK, J, hJ⟩ := few_heavy hv he hq hq1 ha hb hX hz
  refine finite_of_labels hv he heu hq hq1 ha hb hX hL hz (I := Ici J)
    (G := fun N => Finset.Icc (N : ℤ) (2 * N) \ heavy z ξ.val q K N) (K := K / d)
    (fun M => ⟨max J M, le_max_left J M, le_max_right J M⟩) (div_pos hK hd) fun N hN => ⟨⟨?_, ?_⟩, ?_⟩
  · exact fun i hi => Finset.mem_Icc.1 (Finset.mem_sdiff.1 hi).1
  · have hcard : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
    have h1 := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset _ _ : heavy z ξ.val q K N ⊆ Finset.Icc (N : ℤ) (2 * N))
    rw [hcard] at h1
    have h2 : ((Finset.Icc (N : ℤ) (2 * N) \ heavy z ξ.val q K N).card : ℝ) +
        (heavy z ξ.val q K N).card = N + 1 := by exact_mod_cast h1
    have h3 := hJ N hN
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le
      ((Int.natCast_nonneg N).trans (Finset.mem_Icc.1 hi1).1)
    refine quantile_of_light he hel hz hK hd ((hgood l).mono fun k hk => ?_)
      fun h => hi2 (Finset.mem_filter.2 ⟨hi1, h⟩)
    have : ((z.val.index k : ℤ) - (l : ℤ)).toNat = z.val.index k - l := by omega
    rwa [this]

end One
end CriticalFK.P1417
