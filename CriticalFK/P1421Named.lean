import CriticalFK.P1421General
import CriticalFK.P1417Bootstrap
import CriticalFK.P1423Repair

/-! P1421. All levels from NAMED statements and the cover input with the repaired upper event. The bootstrap is the one of P1417 (`P1417.selections`); it is repeated
because there the retest comes from the raw estimates of P523, here from the named `I01.L9_8`. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1421
open S17 P1417

/-- A finite upper factor passes the test at every integer offset; d precedes the extraction. -/
theorem good_of_finite (h : I01.L9_8) {e : I01.QuantileLevels} (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    ∃ d : ℝ, 0 < d ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      ((z.val.comparison ξ D).passage 0).DivergingUnits → (z.val.comparison ξ D).C 0 < ∞ →
      Normalized z e ξ.val → ∀ r : ℤ, ∀ᶠ k in atTop,
        Good e d (((z.val.index k : ℤ) - r).toNat) := by
  obtain ⟨_, _, d, -, -, hd, h⟩ := h.2 e he ξ D hD
  refine ⟨d, hd, fun Ω _ z hdiv hfin hz r => ?_⟩
  obtain ⟨-, -, hr⟩ := h Ω z hdiv hfin hz
  obtain ⟨s, hs, -, hev⟩ := hr r
  filter_upwards [hev] with k hk
  have ha : 0 < I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) := S18.A_pos ..
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (hk.trans (measure_mono
    (Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ha.le)))))
  nlinarith [mul_pos hs hd]

/-- `P1417.selections` with the retest of L9.8. -/
theorem selections (h : I01.L9_8) (hex : I01.OrdinaryExtractionExists)
    (hin : I01.OrdinaryShortcutInput)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    {q a b : ℝ} (hq : 0 < q) (hq8 : q < 1 / 8) (ha : 0 < a) (hb : 0 < b)
    (hX : ∀ (Ω : Type) [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω),
      ExtractionInput x.val.law (x.val.passage ξ.val) (x.val.metric ξ D)
        I01.shellGeometry I01.prototypeShell ξ.val (1 / 10) q a b)
    (hL : LiminfCovers ξ D q a b) :
    ∃ e : I01.QuantileLevels, e.Positive ∧ ∀ j : ℕ → ℕ, StrictMono j →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : I01.OrdinaryExtractions Ω) (r : ℕ → ℕ),
        StrictMono r ∧ z.val.index = j ∘ r ∧ (z.val.comparison ξ D).C 0 < ∞ ∧
        Normalized z e ξ.val := by
  have hq1 : q < 1 := by linarith
  let e : I01.QuantileLevels := ⟨q, q⟩
  have he : e.Positive := ⟨hq, hq1, hq, hq1⟩
  have hv : I01.WindingQuantiles := P520.WindingQuantiles_of P502.PrimalReaders_of hex
  have hg : F11.LowerGrowth (I01.quantileSequence e) ξ.val := P1425.Gap5_of hex hin e he ξ D hD
  have hdiv := P524.lowerGrowth_tendsto ξ.property hg
  have hA (n : ℕ) : 0 < I01.quantileSequence e n := S18.A_pos ..
  obtain ⟨d, hd, hgood⟩ := good_of_finite h he ξ D hD
  -- runs of passed tests give a finite upper factor
  let Runs : (ℕ → ℕ) → Prop := fun j => ∀ l : ℕ, ∀ᶠ k in atTop, Good e d (j k - l)
  have hRuns : ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      Normalized z e ξ.val → Runs z.val.index → (z.val.comparison ξ D).C 0 < ∞ :=
    fun Ω _ z hz hr => finite_of_good hv he le_rfl le_rfl hq hq1 ha hb (hX Ω z) hL hz hd hr
  -- so do bounded backward ratios
  have hBack : ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      Normalized z e ξ.val → P524.BoundedBackward (I01.quantileSequence e) ξ.val z.val.index →
      (z.val.comparison ξ D).C 0 < ∞ := by
    rintro Ω _ z hz ⟨K, hK, hback⟩
    refine finite_of_labels hv he le_rfl hq hq1 ha hb (hX Ω z) hL hz (I := univ)
      (G := fun N => Finset.Icc (N : ℤ) (2 * N)) (fun J => ⟨J, mem_univ _, le_rfl⟩) hK
      fun N _ => ⟨⟨fun i hi => Finset.mem_Icc.1 hi, ?_⟩, fun i hi => ?_⟩
    · have hcard : (Finset.Icc (N : ℤ) (2 * N)).card = N + 1 := by rw [Int.card_Icc]; omega
      rw [hcard]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le
        ((Int.natCast_nonneg N).trans (Finset.mem_Icc.1 hi).1)
      filter_upwards [hback l] with k hk
      have h1 : ((z.val.index k : ℤ) - (l : ℤ)).toNat = z.val.index k - l := by omega
      rw [div_le_iff₀ (hA _)] at hk
      change I01.quantileSequence e (((z.val.index k : ℤ) - (l : ℤ)).toNat) ≤ _
      rw [h1]
      calc _ ≤ _ := hk
        _ = _ := by ring
  -- the tests pass at all late scales
  obtain ⟨start, hs, hrec, -⟩ := F11.record_scales _ ξ.property hA hg
  have hbs : P524.BoundedBackward (I01.quantileSequence e) ξ.val start := by
    refine ⟨2, by norm_num, fun i => ?_⟩
    simpa [F11.shellWeight, S18.weight, two_mul] using
      hrec i (S18.weight ξ.val i) (P381.weight_pos _ i)
  have hstart := good_along hex hdiv hgood
    (P := P524.BoundedBackward (I01.quantileSequence e) ξ.val)
    (fun j r hr ⟨K, hK, h⟩ => ⟨K, hK, fun i => hr.tendsto_atTop.eventually (h i)⟩)
    hBack start hs.tendsto_atTop hbs
  have hRunsMono : ∀ (j r : ℕ → ℕ), StrictMono r → Runs j → Runs (j ∘ r) :=
    fun j r hr h l => hr.tendsto_atTop.eventually (h l)
  have hall : ∀ᶠ n in atTop, Good e d n := by
    refine P524.no_first_failure _ start hs.tendsto_atTop ?_ ?_
    · intro L
      have h : ∀ l ∈ Finset.range (L + 1), ∀ᶠ n in atTop, Good e d (start n + l) := by
        intro l _
        filter_upwards [hstart (-(l : ℤ))] with n hn
        have h1 : ((start n : ℤ) - -(l : ℤ)).toNat = start n + l := by omega
        rwa [h1] at hn
      filter_upwards [(Filter.eventually_all_finset _).2 h] with n hn l hl
      exact hn l (Finset.mem_range.2 (by omega))
    · intro j hj hrun
      refine ((good_along hex hdiv hgood hRunsMono hRuns j hj
        (fun l => (hrun l).mono fun _ h => h.2) (-1)).mono fun n hn => ?_).frequently
      have h1 : ((j n : ℤ) - -1).toNat = j n + 1 := by omega
      rwa [h1] at hn
  refine ⟨e, he, fun j hj => ?_⟩
  obtain ⟨Ω, ms, z, r, hr, hindex, hz⟩ := exists_normalized hex e ξ j hj
  refine ⟨Ω, ms, z, r, hr, hindex, hRuns Ω z hz fun l => ?_, hz⟩
  exact ((tendsto_sub_atTop_nat l).comp z.property.1.1.tendsto_atTop).eventually hall

/-- One level with finite normalized extractions bounds the offsets at all levels. -/
theorem allBounded_of (h : I01.L9_8) (hex : I01.OrdinaryExtractionExists)
    (hin : P1423.OrdinaryShortcutInput) : AllBounded := by
  intro e he ξ D hD
  have hold := P1423.shortcutInput_old hin
  obtain ⟨q, a, b, hq, hq8, ha, hb, hX⟩ := hin ξ D hD
  obtain ⟨e₀, he₀, hsel⟩ := selections h hex hold ξ D hD hq hq8 ha hb
    (fun Ω _ x => P1423.extractionInput_old (hX Ω x)) (fun Ω _ x => (hX Ω x).2.2.2.2.2.2)
  have hgrow := P524.lowerGrowth_tendsto ξ.property (P1425.Gap5_of hex hold e₀ he₀ ξ D hD)
  obtain ⟨p, P, hp, hpP, h12⟩ := h.1 e he ξ D hD
  obtain ⟨p₀, P₀, _, hp₀, hpP₀, -, h6⟩ := h.2 e₀ he₀ ξ D hD
  have hK : 1 < (P + p / 2) / (p / 2) := (one_lt_div (half_pos hp)).2 (by linarith)
  refine ⟨(P + p / 2) / (p / 2), hK, fun l => ?_⟩
  by_contra hn
  obtain ⟨j, hj, hfail⟩ := extraction_of_frequently_atTop
    (by simpa only [Filter.Frequently, not_not] using hn :
      ∃ᶠ n in atTop, ¬ (I01.quantileSequence e (n - l) ≤
          (P + p / 2) / (p / 2) * S18.weight ξ.val l * I01.quantileSequence e n ∧
        S18.weight ξ.val l * I01.quantileSequence e n ≤
          (P + p / 2) / (p / 2) * I01.quantileSequence e (n - l)))
  obtain ⟨Ω, ms, z, r, -, hindex, hfin, hz⟩ := hsel j hj
  have hdiv : ((z.val.comparison ξ D).passage 0).DivergingUnits := by
    change Tendsto (z.val.passage ξ.val 0).denominator atTop atTop
    rw [hz]
    exact hgrow.comp z.property.1.1.tendsto_atTop
  have hC : 0 < (z.val.comparison ξ D).C 0 :=
    (ENNReal.ofReal_pos.2 (one_div_pos.2 (hp₀.trans hpP₀))).trans_le (h6 Ω z hdiv hfin hz).1
  have hc : 0 < P523.factor z ξ D := ENNReal.toReal_pos hC.ne' hfin.ne
  have hε : 0 < p / 2 * P523.factor z ξ D := by positivity
  obtain ⟨k, hk, hk'⟩ := (((h12 Ω z hdiv hC hfin 0).2.2.2 _ hε).and
    ((h12 Ω z hdiv hC hfin l).2.2.2 _ hε)).exists
  rw [P523.ratio_eq] at hk hk'
  change p * P523.factor z ξ D - _ ≤ _ ∧ _ ≤ P * P523.factor z ξ D + _ at hk hk'
  have h0 : P523.offsetIndex z 0 k = j (r k) := by simp [P523.offsetIndex, hindex]
  have hl : P523.offsetIndex z l k = j (r k) - l := by
    simp only [P523.offsetIndex, hindex, Function.comp_apply]; omega
  have hT := P523.unit_pos z ξ 0 k
  have hTl := P523.unit_pos z ξ l k
  have hw : 0 < S18.weight ξ.val l := P381.weight_pos _ _
  have hul : P523.unit z ξ l k = P523.unit z ξ 0 k * S18.weight ξ.val l := by
    simp [P523.unit, S18.weight_zero]
  rw [h0, le_div_iff₀ hT, div_le_iff₀ hT] at hk
  rw [hl, le_div_iff₀ hTl, div_le_iff₀ hTl, hul] at hk'
  have hd : 0 < p / 2 := half_pos hp
  have hB : 0 < P + p / 2 := by linarith
  apply hfail (r k)
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hk.1 (mul_pos hB hw).le
    nlinarith [mul_le_mul_of_nonneg_left hk'.2 hd.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    have := mul_le_mul_of_nonneg_left hk.2 (mul_pos hd hw).le
    nlinarith [mul_le_mul_of_nonneg_left hk'.1 hB.le]

/-- The target. After the repair of `S17.UpperPrototype` the last hypothesis is the constant
`I01.OrdinaryShortcutInput`, and all three are named earlier statements. -/
theorem Gap1_named (h : CriticalFK.I01.L9_8) (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hin : CriticalFK.P1423.OrdinaryShortcutInput) : CriticalFK.P524.Gap1 :=
  Gap1_of_bounded (allBounded_of h hex hin)

/-- The piece of P1422, from the same hypotheses. -/
theorem Gap2_named (h : CriticalFK.I01.L9_8) (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hin : CriticalFK.P1423.OrdinaryShortcutInput) : CriticalFK.P524.Gap2 :=
  Gap2_of_bounded (allBounded_of h hex hin)

theorem U9_6b_named (h : CriticalFK.I01.L9_8) (hex : CriticalFK.I01.OrdinaryExtractionExists)
    (hin : CriticalFK.P1423.OrdinaryShortcutInput) : CriticalFK.I01.U9_6b :=
  P524.U9_6b_plan (Gap1_named h hex hin) (Gap2_named h hex hin)

#print axioms Gap1_named
#print axioms U9_6b_named
end CriticalFK.P1421
