import CriticalFK.P523QuantileTools

/-! Distribution-function estimates imply all-level quantile bounds. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal
namespace CriticalFK.P523
open I01

def offsetIndex {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (r : ℤ) (k : ℕ) : ℕ := ((z.val.index k : ℤ) - r).toNat

def unit {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (ξ : Ioi (0 : ℝ)) (r : ℤ) (k : ℕ) : ℝ :=
  z.val.unit k * S18.weight ξ.val r

def factor {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : ℝ := (z.val.comparison ξ D).C 0 |>.toReal

theorem unit_pos {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (ξ : Ioi (0 : ℝ)) (r : ℤ) (k : ℕ) : 0 < unit z ξ r k :=
  mul_pos (z.property.1.2.2.1 k) (P381.weight_pos _ _)

theorem unit_zero {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    unit z ξ 0 = ((z.val.comparison ξ D).passage 0).denominator := rfl

theorem ratio_eq {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (e : QuantileLevels) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (r : ℤ) (k : ℕ) :
    (ordinaryQuantiles Ω e ξ D).ratio z r k =
      quantileSequence e (offsetIndex z r k) / unit z ξ r k := by
  simp [S18.QuantileInput.ratio, S18.offsetRatio, ordinaryQuantiles,
    OrdinaryData.comparison, S18.comparisonOf, OrdinaryData.passage,
    S18.weight_zero, unit, offsetIndex, S18.QuantileInput.a, quantileSequence]

/-- Upper winding distribution estimate, including zero upper factor. -/
def UpperCDF (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (η M : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
    (z.val.comparison ξ D).passage 0 |>.DivergingUnits →
    (z.val.comparison ξ D).C 0 < ∞ → ∀ r : ℤ, ∀ t : ℝ,
    M * factor z ξ D < t → ∀ᶠ k in atTop,
      ENNReal.ofReal (1 - η) ≤ windingLaw (offsetIndex z r k)
        (Iic (ENNReal.ofReal (t * unit z ξ r k)))

/-- Lower winding and traversal distribution estimates at the rigid factor. -/
def LowerCDF (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (η a : ℝ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
    (z.val.comparison ξ D).passage 0 |>.DivergingUnits →
    0 < (z.val.comparison ξ D).C 0 → (z.val.comparison ξ D).C 0 < ∞ →
    ∀ r : ℤ, ∀ t : ℝ, 0 < t → t < a * factor z ξ D → ∀ᶠ k in atTop,
      windingLaw (offsetIndex z r k) (Iio (ENNReal.ofReal (t * unit z ξ r k))) ≤
        ENNReal.ofReal η ∧
      ENNReal.ofReal (1 - η) ≤ traversalLaw (offsetIndex z r k)
        (Ici (ENNReal.ofReal (t * unit z ξ r k)))

def UpperEstimates : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ M : ℝ, 0 < M ∧ UpperCDF ξ D η M

def LowerEstimates : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ a : ℝ, 0 < a ∧ LowerCDF ξ D η a

/-- The small-level bootstrap only has to produce a finite upper optimum.
Positivity is proved separately from the upper CDF and quantile normalization. -/
def FiniteNormalizations : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ e : QuantileLevels, e.Positive ∧ ∀ j : ℕ → ℕ, StrictMono j →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (z : OrdinaryExtractions Ω) (r : ℕ → ℕ),
        StrictMono r ∧ z.val.index = j ∘ r ∧
        ((z.val.comparison ξ D).passage 0).DivergingUnits ∧
        (z.val.comparison ξ D).C 0 < ∞ ∧
        ((z.val.comparison ξ D).passage 0).denominator =
          fun k => quantileSequence e (z.val.index k)

theorem bounds_from_cdf {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {e : QuantileLevels} (he : e.Positive) {M a : ℝ} (hM : 0 < M) (ha : 0 < a)
    (hU : UpperCDF ξ D (e.upper / 2) M)
    (hL : LowerCDF ξ D ((1 - e.upper) / 2) a)
    {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (hdiv : (z.val.comparison ξ D).passage 0 |>.DivergingUnits)
    (hC : 0 < (z.val.comparison ξ D).C 0) (hfin : (z.val.comparison ξ D).C 0 < ∞)
    (r : ℤ) : ∀ᶠ k in atTop,
      (a / 2) * factor z ξ D ≤ (ordinaryQuantiles Ω e ξ D).ratio z r k ∧
      (ordinaryQuantiles Ω e ξ D).ratio z r k ≤ (2 * M) * factor z ξ D := by
  have hc : 0 < factor z ξ D := ENNReal.toReal_pos hC.ne' hfin.ne
  have hl : 0 < (a / 2) * factor z ξ D := mul_pos (by positivity) hc
  have hu := hU Ω z hdiv hfin r (2 * M * factor z ξ D) (by nlinarith)
  have hd := hL Ω z hdiv hC hfin r (a / 2 * factor z ξ D) hl (by nlinarith)
  filter_upwards [hu, hd] with k hkU hkL
  have hq := quantile_sandwich (ν := windingLaw) (e := e.upper)
    (mul_pos hl (unit_pos z ξ r k)) (by linarith [he.2.1])
    (by linarith [he.2.1]) hkL.1
    ((ENNReal.ofReal_le_ofReal (by linarith [he.1])).trans hkU)
  rw [ratio_eq]
  exact ⟨(le_div_iff₀ (unit_pos z ξ r k)).2 hq.1,
    (div_le_iff₀ (unit_pos z ξ r k)).2 hq.2⟩

theorem positive_of_normalized {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {e : QuantileLevels} (he : e.Positive) {M : ℝ}
    (hU : UpperCDF ξ D (e.upper / 2) M)
    {Ω : Type} [MeasurableSpace Ω] (z : OrdinaryExtractions Ω)
    (hdiv : (z.val.comparison ξ D).passage 0 |>.DivergingUnits)
    (hfin : (z.val.comparison ξ D).C 0 < ∞)
    (hnorm : ((z.val.comparison ξ D).passage 0).denominator =
      fun k => quantileSequence e (z.val.index k)) :
    0 < (z.val.comparison ξ D).C 0 := by
  by_contra hC
  have hz : (z.val.comparison ξ D).C 0 = 0 := le_zero_iff.1 (le_of_not_gt hC)
  have hf : factor z ξ D = 0 := by simp [factor, hz]
  have hu := hU Ω z hdiv hfin 0 (1 / 2) (by rw [hf]; norm_num)
  have ht : ∀ᶠ k in atTop, 1 < quantileSequence e (z.val.index k) := by
    rw [S17.PassageData.DivergingUnits, hnorm] at hdiv
    exact hdiv.eventually (eventually_gt_atTop 1)
  obtain ⟨k, hk, hkU⟩ := (ht.and hu).exists
  have hn : unit z ξ 0 k = quantileSequence e (z.val.index k) :=
    congrFun hnorm k
  simp only [offsetIndex, sub_zero, Int.toNat_natCast, hn] at hkU
  have hq := quantile_upper_of_ne_one (ν := windingLaw) (e := e.upper)
    (j := z.val.index k) (ne_of_gt hk) (by positivity : 0 ≤ (1 / 2) *
      quantileSequence e (z.val.index k))
    ((ENNReal.ofReal_le_ofReal (by linarith [he.1])).trans hkU)
  change quantileSequence e (z.val.index k) ≤ _ at hq
  linarith

theorem uniform_bounds (hU : UpperEstimates) (hL : LowerEstimates)
    (e : QuantileLevels) (he : e.Positive) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D) :
    ∃ d B : ℝ, 0 < d ∧ d < B ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
      ((z.val.comparison ξ D).passage 0).DivergingUnits →
      0 < (z.val.comparison ξ D).C 0 → (z.val.comparison ξ D).C 0 < ∞ →
      ∀ r : ℤ, ∀ᶠ k in atTop,
        d * factor z ξ D ≤ (ordinaryQuantiles Ω e ξ D).ratio z r k ∧
        (ordinaryQuantiles Ω e ξ D).ratio z r k ≤ B * factor z ξ D := by
  obtain ⟨M, hM, hu⟩ := hU ξ D hD (e.upper / 2) (by linarith [he.1])
    (by linarith [he.2.1])
  obtain ⟨a, ha, hl⟩ := hL ξ D hD ((1 - e.upper) / 2) (by linarith [he.2.1])
    (by linarith [he.1])
  refine ⟨a / 2, 2 * M + a / 2 + 1, by positivity, by linarith, ?_⟩
  intro Ω _ z hdiv hC hfin r
  filter_upwards [bounds_from_cdf he hM ha hu hl z hdiv hC hfin r] with k hk
  exact ⟨hk.1, hk.2.trans (mul_le_mul_of_nonneg_right (by linarith)
    ENNReal.toReal_nonneg)⟩

theorem equation_from_estimates (hU : UpperEstimates) (hL : LowerEstimates) :
    I01.E9_12 := by
  intro e he ξ D hD
  obtain ⟨d, B, hd, hdB, hb⟩ := uniform_bounds hU hL e he ξ D hD
  exact ⟨d, B, hd, hdB, fun Ω _ z hdiv hC hfin r =>
    limits_of_eventual_bounds (hb Ω z hdiv hC hfin r)⟩

end CriticalFK.P523
