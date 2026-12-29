import CriticalFK.P524Bootstrap

/-! Transfer a retest on every ordinary extraction back to the fixed numerical
laws. The extraction uses the original quantile units and the same subsequence. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P524

def BoundedBackward (a : ℕ → ℝ) (ξ : ℝ) (j : ℕ → ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ i : ℕ, ∀ᶠ k in atTop,
    a (j k - i) / a (j k) ≤ K * S18.weight ξ i

/-- The upper comparison needed before rigidity can be applied. -/
def FiniteUpper (e : I01.QuantileLevels) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
    (z.val.passage ξ.val 0).DivergingUnits →
    (z.val.passage ξ.val 0).denominator = (fun k => I01.quantileSequence e (z.val.index k)) →
    BoundedBackward (I01.quantileSequence e) ξ.val z.val.index →
    (z.val.comparison ξ D).C 0 < ∞

/-- A retest on a normalized ordinary extraction whose upper factor is finite.
All constants are supplied outside the extraction and its probability space. -/
def FiniteScaleRetests (e : I01.QuantileLevels) (ξ : Ioi (0 : ℝ))
    (D : ST2.DGMetric) (σ M d slack : ℝ) (m : ℕ) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (z : I01.OrdinaryExtractions Ω),
    (z.val.passage ξ.val 0).DivergingUnits →
    (z.val.comparison ξ D).C 0 < ∞ →
    (z.val.passage ξ.val 0).denominator = (fun k => I01.quantileSequence e (z.val.index k)) →
    ∀ r : ℤ, ∀ᶠ k in atTop,
      S18.ScaleTest (I01.quantileSequence e) I01.traversalLaw e.lower σ M d slack m
        (((z.val.index k : ℤ) - r).toNat)

theorem retest_on_bounded (hex : I01.OrdinaryExtractionExists)
    {e : I01.QuantileLevels} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {σ M d slack : ℝ} {m : ℕ}
    (hg : F11.LowerGrowth (I01.quantileSequence e) ξ.val)
    (hfinite : FiniteUpper e ξ D) (htest : FiniteScaleRetests e ξ D σ M d slack m)
    (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (hb : BoundedBackward (I01.quantileSequence e) ξ.val j) :
    ∀ r : ℤ, ∀ᶠ k in atTop,
      S18.ScaleTest (I01.quantileSequence e) I01.traversalLaw e.lower σ M d slack m
        (((j k : ℤ) - r).toNat) := by
  classical
  intro r
  by_contra hn
  have hbad : ∃ᶠ k in atTop, ¬ S18.ScaleTest (I01.quantileSequence e)
      I01.traversalLaw e.lower σ M d slack m (((j k : ℤ) - r).toNat) := by
    simpa only [Filter.Frequently, not_not] using hn
  obtain ⟨s, hs, hbad⟩ := extraction_of_frequently_atTop hbad
  obtain ⟨t, ht, hjt⟩ := strictMono_subseq_of_tendsto_atTop (hj.comp hs.tendsto_atTop)
  let u : ℕ → ℕ := s ∘ t
  have hu : StrictMono u := hs.comp ht
  have hju : StrictMono (j ∘ u) := hjt
  obtain ⟨Ω, inst, x, v, hv, hindex, hunit, hx, htransport⟩ :=
    hex (j ∘ u) (fun k => I01.quantileSequence e (j (u k))) hju (fun k => S18.A_pos ..)
  let : MeasurableSpace Ω := inst
  let z : I01.OrdinaryExtractions Ω := ⟨x, hx, htransport⟩
  have hden : (z.val.passage ξ.val 0).denominator =
      (fun k => I01.quantileSequence e (z.val.index k)) := by
    funext k
    change x.unit k * S18.weight ξ.val 0 = I01.quantileSequence e (x.index k)
    simp only [hunit, hindex, Function.comp_apply, S18.weight_zero, mul_one]
  have hdiv : (z.val.passage ξ.val 0).DivergingUnits := by
    rw [S17.PassageData.DivergingUnits, hden]
    exact (lowerGrowth_tendsto ξ.property hg).comp hx.1.tendsto_atTop
  have hbz : BoundedBackward (I01.quantileSequence e) ξ.val z.val.index := by
    obtain ⟨K, hK, hb⟩ := hb
    refine ⟨K, hK, fun i => ?_⟩
    have hh := (hu.comp hv).tendsto_atTop.eventually (hb i)
    simpa only [z, hindex, Function.comp_apply] using hh
  have hpass := htest Ω z hdiv (hfinite Ω z hdiv hden hbz) hden r
  obtain ⟨k, hk⟩ := hpass.exists
  apply hbad (t (v k))
  simpa only [z, hindex, Function.comp_apply, u] using hk

end CriticalFK.P524
