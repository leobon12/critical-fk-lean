import CriticalFK.I01StatementsOrdinary

/-! Quantile conclusions with numerical laws fixed before every extraction. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Quantile-level change, pp.170--172. from: ordinary small-level bootstrap,
L7_21,P9_7,OrdinaryExtractionInput. This is needed because the final unit uses
the fixed level 1/100 rather than an unspecified sufficiently small number. -/
def QuantileLevelChange : Prop :=
  ∀ e e' : QuantileLevels, e.Positive → e'.Positive →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop,
      K⁻¹ * quantileSequence e' j ≤ quantileSequence e j ∧
      quantileSequence e j ≤ K * quantileSequence e' j

/-- E9.12, p.170. from: P9_7,OrdinaryCostMarginals,L7_21,
QuantileLevelChange. Constants precede the probability space and extraction. -/
def E9_12 : Prop :=
  ∀ (e : QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ d₀ D₀ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
        let q := ordinaryQuantiles Ω e ξ D
        let x := z.val.comparison ξ D
        (x.passage 0).DivergingUnits → 0 < x.C 0 → x.C 0 < ∞ →
        ∀ r : ℤ,
          d₀ * (x.C 0).toReal ≤ liminf (q.ratio z r) atTop ∧
          liminf (q.ratio z r) atTop ≤ limsup (q.ratio z r) atTop ∧
          limsup (q.ratio z r) atTop ≤ D₀ * (x.C 0).toReal ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
            d₀ * (x.C 0).toReal - ε ≤ q.ratio z r k ∧
            q.ratio z r k ≤ D₀ * (x.C 0).toReal + ε

/-- U9.6a, p.170. from: E9_12,OrdinaryCostMarginals,
QuantileLevelChange. One strict traversal retest works for every offset. -/
def U9_6a : Prop :=
  ∀ (e : QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ d₀ D₀ d₁ : ℝ, 0 < d₀ ∧ d₀ < D₀ ∧ 0 < d₁ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
        let q := ordinaryQuantiles Ω e ξ D
        let x := z.val.comparison ξ D
        (x.passage 0).DivergingUnits → x.C 0 < ∞ →
        ((x.passage 0).denominator = fun k => q.a (q.index z k)) →
        ENNReal.ofReal (1 / D₀) ≤ x.C 0 ∧ x.C 0 ≤ ENNReal.ofReal (1 / d₀) ∧
          ∀ r : ℤ, S18.StrictTraversalRetest
            (fun k => traversalLaw (((z.val.index k : ℤ) - r).toNat))
            (fun k => quantileSequence e (((z.val.index k : ℤ) - r).toNat)) e.lower d₁

/-- L9.8, p.170. from: E9_12,U9_6a. -/
def L9_8 : Prop := E9_12 ∧ U9_6a

/-- U9.6b, p.171. from: E9_14,L9_2,OrdinaryCostMarginals.
The pass predicate is the actual three-test bootstrap, not an arbitrary set. -/
def U9_6b : Prop :=
  ∀ (e : QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ σ M d slack : ℝ, 0 < σ → σ < ξ.val → 1 < M → 0 < d →
    0 < slack → slack < e.lower → ∀ m : ℕ, 0 < m →
      S18.U9_6b (quantileSequence e) ξ.val
        (S18.ScaleTest (quantileSequence e) traversalLaw e.lower σ M d slack m)

/-- U9.6c, pp.171--172. from: L9_3_repaired,U9_6b,P9_7,L9_8,
OrdinaryExtractionExists,OrdinaryExtractionInput. -/
def U9_6c : Prop :=
  ∀ (e : QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ M d slack : ℝ, 1 < M ∧ 0 < d ∧ 0 < slack ∧ slack < e.lower ∧
      ∀ σ : ℝ, 0 < σ → σ < ξ.val →
        ∃ m J : ℕ, 0 < m ∧ ∀ j ≥ J,
          S18.ScaleTest (quantileSequence e) traversalLaw e.lower σ M d slack m j

/-- E9.13-model, pp.171--172. from: U9_6c,U9_6d. -/
def E9_13_model : Prop :=
  ∀ (e : QuantileLevels), e.Positive →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    S18.PowerGrowth (quantileSequence e) ξ.val ∧
      Tendsto (S18.scale (quantileSequence e)) atTop atTop

theorem L9_8_of (h₁ : E9_12) (h₂ : U9_6a) : L9_8 := ⟨h₁,h₂⟩

theorem E9_12_specializes (h : E9_12) (e : QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (Ω : Type) [MeasurableSpace Ω] : S18.E9_12 (ordinaryQuantiles Ω e ξ D) := by
  obtain ⟨d, d', hd, hdd', hh⟩ := h e he ξ D hD
  exact ⟨d,d',hd,hdd',hh Ω⟩

theorem U9_6a_specializes (h : U9_6a) (e : QuantileLevels) (he : e.Positive)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (Ω : Type) [MeasurableSpace Ω] : S18.U9_6a (ordinaryQuantiles Ω e ξ D) := by
  obtain ⟨d, d', d₁, hd, hdd', hd₁, hh⟩ := h e he ξ D hD
  exact ⟨d,d',d₁,hd,hdd',hd₁,hh Ω⟩

end CriticalFK.I01
