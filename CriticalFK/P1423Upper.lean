import CriticalFK.P524Plan
import CriticalFK.P365
import CriticalFK.P366Covers
import CriticalFK.P377Quantiles
import CriticalFK.P514Marginals
import CriticalFK.I01StatementsFinite
import CriticalFK.I01StatementsOrdinaryShortcuts
import CriticalFK.P546Mesh

/-! P1423. Bounded backward quantile ratios bound every prototype winding cost at every
label i ≥ 0 in probability, at each late scale. By Fatou the LIMINF of the costs is bounded with
the same probability; the shell covers then give a finite upper comparison factor. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1423
open S17

/-- Fatou for one-sided bounds: no convergence, no measurability. -/
theorem liminf_event {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}
    {c q : ℝ≥0∞} (h : ∀ᶠ k in atTop, μ {ω | X k ω ≤ c}ᶜ ≤ q) :
    μ {ω | liminf (fun k => X k ω) atTop ≤ c}ᶜ ≤ q := by
  have hsub : {ω | liminf (fun k => X k ω) atTop ≤ c}ᶜ ⊆
      ⋃ n : ℕ, ⋂ k ∈ Ici n, {ω | X k ω ≤ c}ᶜ := by
    intro ω hω
    obtain ⟨n, hn⟩ := eventually_atTop.1
      (eventually_lt_of_lt_liminf (not_le.1 (show ¬ liminf (fun k => X k ω) atTop ≤ c from hω)))
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 fun k hk => not_le.2 (hn k hk)⟩
  have hmono : Monotone fun n : ℕ => ⋂ k ∈ Ici n, {ω | X k ω ≤ c}ᶜ := by
    intro m n hmn
    exact biInter_subset_biInter_left (Ici_subset_Ici.2 hmn)
  refine (measure_mono hsub).trans ?_
  rw [hmono.measure_iUnion]
  refine iSup_le fun n => ?_
  obtain ⟨k, hk, hkn⟩ := (h.and (eventually_ge_atTop n)).exists
  exact (measure_mono (biInter_subset_of_mem (mem_Ici.2 hkn))).trans hk

/-- The winding law at a late index has little mass above twice its genuine quantile. -/
theorem winding_tail (hv : I01.WindingQuantiles) (e : I01.QuantileLevels) (he : e.Positive) :
    ∀ᶠ n in atTop, I01.windingLaw n
      (Iic (ENNReal.ofReal (2 * I01.quantileSequence e n)))ᶜ ≤ ENNReal.ofReal e.upper := by
  filter_upwards [hv e.upper he.1 he.2.1] with n hn
  obtain ⟨hp, -, hfin, hA, -⟩ := hn
  have hpos : 0 < I01.quantileSequence e n := S18.A_pos ..
  have hq : S18.windingQuantile (I01.windingLaw n) e.upper =
      ENNReal.ofReal (I01.quantileSequence e n) := by
    rw [I01.quantileSequence, hA, ENNReal.ofReal_toReal hfin.ne]
  have h := P377.le_of_quantile_lt (ν := I01.windingLaw n) (ε := e.upper)
    (t := ENNReal.ofReal (2 * I01.quantileSequence e n)) (by
      rw [hq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
  rw [prob_compl_eq_one_sub measurableSet_Iic, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (e.upper + (1 - e.upper)) := by simp
    _ = ENNReal.ofReal e.upper + ENNReal.ofReal (1 - e.upper) :=
      ENNReal.ofReal_add he.1.le (by linarith [he.2.1])
    _ ≤ _ := add_le_add le_rfl h

/-- The raw winding cost of an extraction has the prototype winding law. -/
theorem winding_marginal {Ω : Type} [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω)
    (ξ : ℝ) (i : ℤ) (k : ℕ) {B : Set ℝ≥0∞} (hB : MeasurableSet B) :
    z.val.law {ω | windingCost (z.val.passage ξ i) ω k I01.shellGeometry I01.prototypeShell ∈ B} =
      I01.windingLaw (((z.val.index k : ℤ) - i).toNat) B := by
  obtain ⟨hm, hl⟩ := z.property.1.2.2.2.2.2.2.2.1 i k
  have hw := P372.measurable_windingCost P514.palmPassage_reader 0 I01.shellGeometry
    I01.prototypeShell
  have hp : z.val.perimeter i k = (2 : ℝ) ^ (((z.val.index k : ℤ) - i).toNat) := rfl
  rw [I01.windingLaw, Measure.map_apply hw hB, ← hp, ← hl, Measure.map_apply hm (hw hB)]
  rfl

/-- One constant bounds the normalized winding cost with probability 1 - q at every label i ≥ 0
and every late scale. The level is changed from `e.upper` to `q`. -/
theorem label_tail (hv : I01.WindingQuantiles) (hl : I01.QuantileLevelChange)
    {e : I01.QuantileLevels} (he : e.Positive) {ξ q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    {Ω : Type} [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω)
    (hden : (z.val.passage ξ 0).denominator = fun k => I01.quantileSequence e (z.val.index k))
    (hb : P524.BoundedBackward (I01.quantileSequence e) ξ z.val.index) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ i : ℕ, ∀ᶠ k in atTop, z.val.law
      {ω | normalizedWinding (z.val.passage ξ i) I01.shellGeometry I01.prototypeShell k ω ≤
        ENNReal.ofReal K₀}ᶜ ≤ ENNReal.ofReal q := by
  let e' : I01.QuantileLevels := ⟨q, 1 / 2⟩
  have he' : e'.Positive := ⟨hq, hq1, by norm_num, by norm_num⟩
  obtain ⟨L, hL, hchange⟩ := hl e' e he' he
  obtain ⟨K, hK, hback⟩ := hb
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨2 * L * K, by positivity, fun i => ?_⟩
  have hidx : Tendsto (fun k => z.val.index k - i) atTop atTop :=
    (tendsto_sub_atTop_nat i).comp z.property.1.1.tendsto_atTop
  filter_upwards [hidx.eventually (winding_tail hv e' he'), hidx.eventually hchange, hback i]
    with k htail hch hbk
  have hT : 0 < I01.quantileSequence e (z.val.index k) := S18.A_pos ..
  have hw : 0 < S18.weight ξ i := P366.weight_pos ξ i
  have hunit : z.val.unit k = I01.quantileSequence e (z.val.index k) := by
    have := congrFun hden k
    simpa [I01.OrdinaryData.passage, S18.weight_zero] using this
  have hd : (z.val.passage ξ i).denominator k =
      I01.quantileSequence e (z.val.index k) * S18.weight ξ i := by
    rw [← hunit]; rfl
  have hbound : 2 * I01.quantileSequence e' (z.val.index k - i) ≤
      2 * L * K * (I01.quantileSequence e (z.val.index k) * S18.weight ξ i) := by
    have h1 := (div_le_iff₀ hT).1 hbk
    have h2 := mul_le_mul_of_nonneg_left h1 hL0.le
    linarith [hch.2]
  have hnat : ((z.val.index k : ℤ) - (i : ℤ)).toNat = z.val.index k - i := by omega
  refine le_trans ?_ htail
  rw [← hnat, ← winding_marginal z ξ i k measurableSet_Iic.compl]
  refine measure_mono fun ω hω hcost => hω ?_
  change windingCost _ ω k _ _ / ENNReal.ofReal _ ≤ _
  rw [hd]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  rw [hnat] at hcost
  exact (mem_Iic.1 hcost).trans (ENNReal.ofReal_le_ofReal hbound)

/-- Finite upper factor from covers for ANY upper event which contains the liminf event. -/
theorem finite_of_cover (hv : I01.WindingQuantiles) (hl : I01.QuantileLevelChange)
    {e : I01.QuantileLevels} (he : e.Positive) {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {q a b : ℝ} (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb0 : 0 < b)
    {Ω : Type} [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω)
    (hden : (z.val.passage ξ.val 0).denominator =
      fun k => I01.quantileSequence e (z.val.index k))
    (hb : P524.BoundedBackward (I01.quantileSequence e) ξ.val z.val.index)
    {up low : ℝ → ℤ → Set Ω} {g' : S15.ShellGeometry}
    (hup : ∀ K i, {ω | liminf (fun j => normalizedWinding (z.val.passage ξ.val i)
      I01.shellGeometry I01.prototypeShell j ω) atTop ≤ ENNReal.ofReal K} ⊆ up K i)
    (hD : Measurable (z.val.metric ξ D)) (hsp : Splicing (z.val.passage ξ.val 0))
    (hpu : (z.val.passage ξ.val 0).PositiveUnits) (hg : g'.Valid)
    (hreg : ∀ᵐ ω ∂z.val.law, P02.IsLocalLengthMetric (z.val.metric ξ D ω) ∧
      LocalEdgeMesh (z.val.passage ξ.val 0) ω)
    (hcov : ShellTransfer z.val.law (z.val.passage ξ.val 0) (z.val.metric ξ D) g'
      up low ξ.val (1 / 10) q a b) :
    (z.val.comparison ξ D).C 0 < ∞ := by
  obtain ⟨K₀, hK₀, htail⟩ := label_tail hv hl he hq hq1 z hden hb
  have hC := (P546.upper_local (P366.L9_2_upper_of P365.U9_upper_chain_of)
    z.property.1.2.1 hD hsp hpu hg ξ.property (by norm_num) (by norm_num) hq hq1 ha hb0
    hreg hcov univ (fun N => Finset.Icc (N : ℤ) (2 * N)) K₀
    (fun J => ⟨J, mem_univ _, le_rfl⟩) hK₀ ?_).1
  · rw [I01.ordinary_upperOptimum]
    have hle : S18.upperOptimum (finiteUpper z.val.law (z.val.passage ξ.val 0)
        (z.val.metric ξ D)) ≤ ((Real.toNNReal (K₀ / a) : ℝ≥0) : ℝ≥0∞) :=
      sInf_le ⟨_, rfl, hC⟩
    exact hle.trans_lt ENNReal.coe_lt_top
  · intro N _
    refine ⟨⟨fun i hi => Finset.mem_Icc.1 hi, ?_⟩, fun i hi => ?_⟩
    · have hcard : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
      rw [hcard]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le
        ((Int.natCast_nonneg N).trans (Finset.mem_Icc.1 hi).1)
      exact (measure_mono (compl_subset_compl.2 (hup K₀ n))).trans (liminf_event (htail n))

end CriticalFK.P1423
