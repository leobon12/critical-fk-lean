import CriticalFK.P1417Labels
import CriticalFK.P502Final
import CriticalFK.P520
import CriticalFK.P523Plan

/-! P1417. The bootstrap for one test. A finite upper factor lets the traversal test pass at every
fixed offset, with one constant d; long runs of passed tests give a finite upper factor. The record
scales of the lower growth start the runs, and a first failure is impossible. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1417
open S17

/-- A finite upper factor passes the test at every integer offset; d precedes the extraction. -/
theorem good_of_finite (hU : P523.UpperEstimates) (hL : P523.LowerEstimates)
    {e : I01.QuantileLevels} (he : e.Positive) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) :
    ∃ d : ℝ, 0 < d ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      ((z.val.comparison ξ D).passage 0).DivergingUnits → (z.val.comparison ξ D).C 0 < ∞ →
      Normalized z e ξ.val → ∀ r : ℤ, ∀ᶠ k in atTop,
        Good e d (((z.val.index k : ℤ) - r).toNat) := by
  obtain ⟨_, _, d, -, -, hd, h⟩ := P523.retest_from_estimates hU hL e he ξ D hD
  refine ⟨d, hd, fun Ω _ z hdiv hfin hz r => ?_⟩
  obtain ⟨-, -, hr⟩ := h Ω z hdiv hfin hz
  obtain ⟨s, hs, -, hev⟩ := hr r
  filter_upwards [hev] with k hk
  have ha : 0 < I01.quantileSequence e (((z.val.index k : ℤ) - r).toNat) := S18.A_pos ..
  refine (ENNReal.ofReal_le_ofReal (by linarith)).trans (hk.trans (measure_mono
    (Ici_subset_Ici.2 (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ ha.le)))))
  nlinarith [mul_pos hs hd]

/-- A normalized extraction along any subsequence with diverging quantiles. -/
theorem exists_normalized (hex : I01.OrdinaryExtractionExists) (e : I01.QuantileLevels)
    (ξ : Ioi (0 : ℝ)) (j : ℕ → ℕ) (hj : StrictMono j) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : I01.OrdinaryExtractions Ω) (r : ℕ → ℕ),
      StrictMono r ∧ z.val.index = j ∘ r ∧ Normalized z e ξ.val := by
  obtain ⟨Ω, ms, x, r, hr, hindex, hunit, hx, hx'⟩ :=
    hex j (fun k => I01.quantileSequence e (j k)) hj (fun k => S18.A_pos ..)
  refine ⟨Ω, ms, ⟨x, hx, hx'⟩, r, hr, hindex, ?_⟩
  funext k
  change x.unit k * S18.weight ξ.val 0 = I01.quantileSequence e (x.index k)
  simp only [hunit, hindex, Function.comp_apply, S18.weight_zero, mul_one]

/-- Transfer to the fixed laws: when a property of index sequences, stable under subsequences,
gives a finite upper factor, the test passes at all fixed offsets along such sequences. -/
theorem good_along (hex : I01.OrdinaryExtractionExists) {e : I01.QuantileLevels}
    {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {d : ℝ}
    (hdiv : Tendsto (I01.quantileSequence e) atTop atTop)
    (hgood : ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      ((z.val.comparison ξ D).passage 0).DivergingUnits → (z.val.comparison ξ D).C 0 < ∞ →
      Normalized z e ξ.val → ∀ r : ℤ, ∀ᶠ k in atTop,
        Good e d (((z.val.index k : ℤ) - r).toNat))
    {P : (ℕ → ℕ) → Prop} (hP : ∀ j r, StrictMono r → P j → P (j ∘ r))
    (hfin : ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
      Normalized z e ξ.val → P z.val.index → (z.val.comparison ξ D).C 0 < ∞)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop) (hPj : P j) (r : ℤ) :
    ∀ᶠ k in atTop, Good e d (((j k : ℤ) - r).toNat) := by
  by_contra hn
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop
    (by simpa only [Filter.Frequently, not_not] using hn :
      ∃ᶠ k in atTop, ¬ Good e d (((j k : ℤ) - r).toNat))
  obtain ⟨t, ht, hjt⟩ := strictMono_subseq_of_tendsto_atTop (hj.comp hs.tendsto_atTop)
  obtain ⟨Ω, ms, z, v, hv, hindex, hz⟩ := exists_normalized hex e ξ ((j ∘ s) ∘ t) hjt
  have hPz : P z.val.index := by
    rw [hindex]
    exact hP _ _ hv (hP _ _ ht (hP _ _ hs hPj))
  have hdz : ((z.val.comparison ξ D).passage 0).DivergingUnits := by
    change Tendsto (z.val.passage ξ.val 0).denominator atTop atTop
    rw [hz]
    exact hdiv.comp z.property.1.1.tendsto_atTop
  obtain ⟨k, hk⟩ := (hgood Ω z hdz (hfin Ω z hz hPz) hz r).exists
  rw [hindex] at hk
  exact hbad (t (v k)) hk

/-- Core: `P523.Gap4` at one critical metric, from the liminf covers. -/
theorem selections (hex : I01.OrdinaryExtractionExists) (hin : I01.OrdinaryShortcutInput)
    (hU : P523.UpperEstimates) (hLo : P523.LowerEstimates)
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
  obtain ⟨d, hd, hgood⟩ := good_of_finite hU hLo he ξ D hD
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

end CriticalFK.P1417
