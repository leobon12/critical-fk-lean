import CriticalFK.P370
import CriticalFK.P502Final
import CriticalFK.P514Marginals
import CriticalFK.P520
import CriticalFK.I01StatementsOrdinaryShortcuts
import CriticalFK.P524Plan
import CriticalFK.P546Band

/-! P1425. Lower growth of the winding quantiles of the ordinary experiment (`P524.Gap5`).
The proof of `P370.L9_3_growth_repaired_of` is repeated with a sample space which is chosen
after the subsequence. The quantile level is arbitrary in (0,1): no change of level. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1425
open S17 P370

/-- `S17.ScaleCompactness` with a carrier which depends on the sequence. -/
def Compactness (O : Window) (W : ℕ → Type) (ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞))
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ q a b : ℝ) : Prop :=
  ∀ (j : ℕ → ℕ) (T : ℕ → ℝ), StrictMono j → (∀ n, 0 < T n) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (r : ℕ → ℕ) (μ : Measure Ω)
      (E : ℤ → PassageData Ω O W) (D : Ω → P02.Distance O), StrictMono r ∧
      (∀ n, (E 0).denominator n = T (r n)) ∧
      ExtractionInput μ E D g s ξ (1 / 10) q a b ∧
      ∀ (i : ℤ) (n : ℕ),
        μ.map (fun ω => (windingCost (E i) ω n g s, traversalCost (E i) ω n g s)) =
          ν (((j (r n) : ℤ) - i).toNat)

theorem ordinary_compactness (h1 : I01.OrdinaryExtractionExists)
    (h2 : I01.OrdinaryShortcutInput) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) :
    ∃ q a b : ℝ, 0 < q ∧ q < 1 / 8 ∧ 0 < a ∧ 0 < b ∧
      Compactness I01.prototypeChart.1 (fun _ => I01.WalkCode) I01.jointPrototypeLaw
        I01.shellGeometry I01.prototypeShell ξ.val q a b := by
  obtain ⟨q, a, b, hq, hq', ha, hb, h⟩ := h2 ξ D hD
  refine ⟨q, a, b, hq, hq', ha, hb, fun j T hj hT => ?_⟩
  obtain ⟨Ω, ms, x, r, hr, hidx, hunit, hx, hx'⟩ := h1 j T hj hT
  refine ⟨Ω, ms, r, x.law, x.passage ξ.val, x.metric ξ D, hr, fun n => ?_,
    h Ω ⟨x, hx, hx'⟩, fun i n => ?_⟩
  · change x.unit n * S18.weight ξ.val 0 = T (r n)
    rw [hunit, S18.weight_zero, mul_one]
    rfl
  · rw [P514.OrdinaryCostMarginals_of Ω x hx ξ.val i n, hidx]
    rfl

section General
variable {O : Window} {W : ℕ → Type} {ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞)}
  {g : S15.ShellGeometry} {s : S15.Shell} {ξ q a b : ℝ}

/-- The last clause of `S17.U9_retest`, on an arbitrary measurable space. -/
theorem infinite_retest {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : PassageData Ω O W} {D : Ω → P02.Distance O} (hpos : E.PositiveUnits)
    (hread : MeasurableReader E) (hE : Splicing E) (hb : OrdinaryBand O g s)
    (hreg : ∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ LocalEdgeMesh E ω)
    (hL : ∀ c : ℝ≥0, Lower μ E D c) (t : ℝ) :
    limsup (fun j => μ {ω | normalizedTraversal E g s j ω ≤ ENNReal.ofReal t}) atTop = 0 ∧
    limsup (fun j => μ {ω | normalizedWinding E g s j ω ≤ ENNReal.ofReal t}) atTop = 0 := by
  have hr0 := (P372.band_pos hb).1
  have hL' : ∀ᵐ ω ∂μ, ∀ n : ℕ, LowerAt E (D ω) n ω := ae_all_iff.2 fun n => hL n
  have hlt : ENNReal.ofReal t < ((t.toNNReal + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe]; exact lt_add_one _
  have fin : ∀ F : ℕ → Set Ω, (∀ j, MeasurableSet (F j)) →
      (∀ᵐ ω ∂μ, ω ∈ univ → ∀ᶠ j in atTop, ω ∉ F j) →
      limsup (fun j => μ (F j)) atTop = 0 := fun F hF h =>
    le_antisymm ((P372.limsup_measure_le hF h).trans (by simp)) zero_le
  constructor
  · refine fin _ (fun j => measurableSet_le (P372.measurable_normalizedTraversal hread g s j)
      measurable_const) ?_
    filter_upwards [hL', hreg] with ω hω hr _
    filter_upwards [P372.eventually_none hr.1 hω (P372.isCompact_envelope hb)
      (P372.isCompact_crossPairs hb) (P372.crossPairs_ne hb) (t.toNNReal + 1)] with j hj hmem
    exact hj (P372.traversal_witness hpos (lt_of_le_of_lt hmem hlt))
  · refine fin _ (fun j => measurableSet_le (P372.measurable_normalizedWinding hread g s j)
      measurable_const) ?_
    filter_upwards [hL', hreg] with ω hω hr _
    filter_upwards [P372.eventually_none hr.1 hω (P372.isCompact_envelope hb)
      (P372.isCompact_farPairs hb) (P372.farPairs_ne hb) (t.toNNReal + 1),
      P546.winding_witness hpos hE.1 hb hr.2] with j hj hm hmem
    exact hj (hm _ (lt_of_le_of_lt hmem hlt))

/-- Raw traversal costs tend to infinity in probability. -/
theorem raw_escape (hC : Compactness O W ν g s ξ q a b) (B : ℝ) :
    Tendsto (fun j => ν j {z | z.2 ≤ ENNReal.ofReal B}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_contra hcon
  have hfr : ∃ᶠ j in atTop, η < ν j {z | z.2 ≤ ENNReal.ofReal B} := by
    simpa [Filter.Frequently] using hcon
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨Ω, ms, r, μ, E, D, hr, -, hX, hlaw⟩ := hC j (fun _ => 1) hj (fun _ => one_pos)
  obtain ⟨hμ, -, hband, hread, hae, -, -⟩ := hX
  obtain ⟨N, hN⟩ := exists_nat_ge B
  have hmeas := measurable_costs (hread 0).2.1 g s
  have hzero : limsup (fun n => μ {ω | traversalCost (E 0) ω n g s ≤ ENNReal.ofReal B}) atTop
      ≤ 1 - μ univ := by
    refine P372.limsup_measure_le (fun n => measurableSet_le (hmeas n).snd measurable_const) ?_
    filter_upwards [hae] with ω hω _
    filter_upwards [traversalCost_local (hread 0).2.2.1 hband (hω.2 0).1 N] with n hn
    refine not_le.2 (lt_of_le_of_lt ?_ hn)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hN
  rw [measure_univ, tsub_self] at hzero
  have hge : η ≤ limsup (fun n => μ {ω | traversalCost (E 0) ω n g s ≤ ENNReal.ofReal B})
      atTop := by
    refine le_limsup_of_frequently_le (Eventually.frequently (Eventually.of_forall fun n => ?_))
    have h1 := (hbad (r n)).le
    have h2 : ((j (r n) : ℤ) - 0).toNat = j (r n) := by simp
    have hn := hlaw 0 n
    rw [h2] at hn
    rw [← hn, Measure.map_apply (hmeas n) (measurableSet_le measurable_snd measurable_const)] at h1
    exact h1
  exact absurd (hge.trans hzero) (not_le.2 hη)

/-- At the last indices of long successful runs all budgets, in the units of the run, escape. -/
theorem run_escape {σ : ℝ} (hξ : 0 < ξ) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hσξ : σ < ξ) (hC : Compactness O W ν g s ξ q a b)
    (m j : ℕ → ℕ) (hj : StrictMono j) (hlong : Tendsto (fun n => j n - m n) atTop atTop)
    (hrun : ∀ n i, m n ≤ i → i < j n → Pass ν σ q (m n) i) {t : ℝ} (ht : 0 ≤ t) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      Tendsto (fun n => ν (j (r n)) {z | z.2 ≤ ENNReal.ofReal (t * unit σ (m (r n)) (j (r n)))})
        atTop (𝓝 0) ∧
      Tendsto (fun n => ν (j (r n)) {z | z.1 ≤ ENNReal.ofReal (t * unit σ (m (r n)) (j (r n)))})
        atTop (𝓝 0) := by
  obtain ⟨Ω, ms, r, μ, E, D, hr, hden, hX, hlaw⟩ :=
    hC j (fun n => unit σ (m n) (j n)) hj (fun n => unit_pos _ _ _)
  have hX' := hX
  obtain ⟨hμ, -, hband, hread, hae, ⟨-, -, hunits, -⟩, -⟩ := hX'
  have hmeas : ∀ i n, Measurable
      (fun ω => (windingCost (E i) ω n g s, traversalCost (E i) ω n g s)) :=
    fun i n => measurable_costs (hread i).2.1 g s n
  have hall := infinite_lower hξ hq hq1 ha hb (sub_pos.2 hσξ) hX (by
    intro i hi
    filter_upwards [(hlong.comp hr.tendsto_atTop).eventually_ge_atTop i] with n hin
    have hn := hlaw i n
    have hin' : i ≤ j (r n) - m (r n) := hin
    have hidx : ((j (r n) : ℤ) - (i : ℤ)).toNat = j (r n) - i := by omega
    have hp := hrun (r n) (j (r n) - i) (by omega) (by omega)
    rw [P370.Pass, ← hidx, ← hn, Measure.map_apply (hmeas i n)
      (measurableSet_lt measurable_snd measurable_const), hidx] at hp
    refine le_trans (le_of_eq ?_) hp
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, normalizedTraversal]
    rw [normalized_lt ((hread i).1 n) (Real.rpow_nonneg (by norm_num) _), hunits i n, hden n,
      unit_back ξ σ _ (m (r n)) (j (r n)) i (by omega) rfl])
  obtain ⟨h2, h1⟩ := infinite_retest (hread 0).1 (hread 0).2.1 (hread 0).2.2 hband
    (by filter_upwards [hae] with ω hω
        exact ⟨hω.1, (hω.2 0).1⟩) hall t
  have hidx0 : ∀ n, ((j (r n) : ℤ) - 0).toNat = j (r n) := fun n => by simp
  refine ⟨r, hr, ?_, ?_⟩
  · refine Tendsto.congr (fun n => ?_) (tendsto_of_le_liminf_of_limsup_le zero_le h2.le)
    have hn := hlaw 0 n
    rw [hidx0 n] at hn
    rw [← hn, Measure.map_apply (hmeas 0 n) (measurableSet_le measurable_snd measurable_const)]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, normalizedTraversal]
    rw [normalized_le ((hread 0).1 n) ht, hden n]
  · refine Tendsto.congr (fun n => ?_) (tendsto_of_le_liminf_of_limsup_le zero_le h1.le)
    have hn := hlaw 0 n
    rw [hidx0 n] at hn
    rw [← hn, Measure.map_apply (hmeas 0 n) (measurableSet_le measurable_fst measurable_const)]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, normalizedWinding]
    rw [normalized_le ((hread 0).1 n) ht, hden n]

/-- From some start on, every run of lower tests passes for ever. -/
theorem runs_pass {σ : ℝ} (hξ : 0 < ξ) (hq : 0 < q) (hq1 : q < 1) (ha : 0 < a) (hb : 0 < b)
    (hσ : 0 < σ) (hσξ : σ < ξ) (hC : Compactness O W ν g s ξ q a b) :
    ∃ S, ∀ m ≥ S, ∀ j ≥ m, Pass ν σ q m j := by
  refine F11.no_first_failure (P370.Pass ν σ q) ?_ ?_
  · intro L
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1
      (raw_escape hC ((2 : ℝ) ^ (σ * (L : ℝ))))) _ (ENNReal.ofReal_pos.2 hq))
    refine ⟨J, fun m hm l hl => (measure_mono fun z hz => ?_).trans (hJ (m + l) (by omega))⟩
    have hz' : z.2 < ENNReal.ofReal (unit σ m (m + l)) := hz
    refine hz'.le.trans (ENNReal.ofReal_le_ofReal ?_)
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left ?_ hσ.le)
    have : (l : ℝ) ≤ L := by exact_mod_cast hl
    push_cast
    linarith
  · intro m f hm hmf hlong hpre
    by_contra hcon
    push Not at hcon
    have hf : Tendsto f atTop atTop := tendsto_atTop_mono hmf hm.tendsto_atTop
    obtain ⟨φ, hφ, hfφ⟩ := strictMono_subseq_of_tendsto_atTop hf
    obtain ⟨r, hr, h2, -⟩ := run_escape hξ hq hq1 ha hb hσξ hC (m ∘ φ) (f ∘ φ) hfφ
      (hlong.comp hφ.tendsto_atTop) (fun n i h h' => hpre (φ n) i h h') zero_le_one
    obtain ⟨n, hn⟩ := (h2.eventually_lt_const (ENNReal.ofReal_pos.2 hq)).exists
    refine hcon (φ (r n)) (le_trans (measure_mono fun z hz => ?_) hn.le)
    have hz' : z.2 < ENNReal.ofReal (unit σ (m (φ (r n))) (f (φ (r n)))) := hz
    simpa [one_mul] using hz'.le

end General

/-- The winding law is the first marginal of the joint law. -/
theorem jointPrototypeLaw_fst (j : ℕ) (B : ℝ≥0∞) :
    I01.jointPrototypeLaw j {z | z.1 ≤ B} = I01.windingLaw j (Iic B) := by
  rw [I01.jointPrototypeLaw, I01.windingLaw, Measure.map_apply P514.palmCosts_measurable
    (measurableSet_le measurable_fst measurable_const),
    Measure.map_apply P514.palmCosts_measurable.fst measurableSet_Iic]
  rfl

/-- A small genuine quantile gives probability at least `1 - ε` below the same level. -/
theorem mass_of_quantile_lt {μ : Measure ℝ≥0∞} {ε u : ℝ}
    (hfin : S18.windingQuantile μ ε < ∞) (hu : (S18.windingQuantile μ ε).toReal < u) :
    ENNReal.ofReal (1 - ε) ≤ μ (Iic (ENNReal.ofReal u)) := by
  have h : S18.windingQuantile μ ε < ENNReal.ofReal u :=
    (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 hu
  obtain ⟨t, ht, htu⟩ := sInf_lt_iff.1 h
  exact le_trans ht (measure_mono (Iic_subset_Iic.2 htu.le))

/-- Lower growth of the winding quantiles, at every level in (0,1). -/
theorem Gap5_of (h1 : CriticalFK.I01.OrdinaryExtractionExists)
    (h2 : CriticalFK.I01.OrdinaryShortcutInput) : CriticalFK.P524.Gap5 := by
  intro e he ξ D hD σ hσ hσξ
  have hξ : 0 < ξ.val := ξ.property
  obtain ⟨q, a, b, hq, hq8, ha, hb, hC⟩ := ordinary_compactness h1 h2 ξ D hD
  have hq1 : q < 1 := by linarith
  obtain ⟨S, hS⟩ := runs_pass hξ hq hq1 ha hb hσ hσξ hC
  have hquant := P520.WindingQuantiles_of P502.PrimalReaders_of h1 e.upper he.1 he.2.1
  refine ⟨(2 : ℝ) ^ (-(σ * S)), Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  by_contra hcon
  have hfr : ∃ᶠ j in atTop, I01.quantileSequence e j < unit σ S j := by
    rw [frequently_atTop]
    intro J
    push Not at hcon
    obtain ⟨j, hj, hlt⟩ := hcon J
    refine ⟨j, hj, hlt.trans_eq ?_⟩
    rw [P370.unit, ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  obtain ⟨j, hj, hbad⟩ := extraction_of_frequently_atTop (hfr.and_eventually hquant)
  obtain ⟨r, -, -, hw⟩ := run_escape hξ hq hq1 ha hb hσξ hC (fun _ => S) j hj
    ((tendsto_sub_atTop_nat S).comp hj.tendsto_atTop) (fun n i h _ => hS S le_rfl i h)
    zero_le_one
  have hp : 0 < ENNReal.ofReal (1 - e.upper) := ENNReal.ofReal_pos.2 (by linarith [he.2.1])
  obtain ⟨n, hn⟩ := (hw.eventually_lt_const hp).exists
  obtain ⟨hA, -, -, hfin, hAq, -⟩ := hbad (r n)
  rw [I01.quantileSequence, hAq] at hA
  rw [one_mul, jointPrototypeLaw_fst] at hn
  exact absurd (mass_of_quantile_lt hfin hA) (not_le.2 hn)

end CriticalFK.P1425

#print axioms CriticalFK.P1425.runs_pass
#print axioms CriticalFK.P1425.infinite_retest
#print axioms CriticalFK.P1425.Gap5_of
#print axioms CriticalFK.P524.Gap5
