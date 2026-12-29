import CriticalFK.I01StatementsOrdinaryWitness
import CriticalFK.I01StatementsOrdinary

/-! P522: choice, measure-class and optimality bookkeeping for the fixed witness. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P522

theorem witness_choice_spec {Ω : Type} [MeasurableSpace Ω]
    (x : I01.OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (C η₀ : ℝ)
    (h : ∃ a, I01.OrdinaryWitnessSpec x ξ D C η₀ a) :
    I01.OrdinaryWitnessSpec x ξ D C η₀ (I01.ordinaryWitnessChoice x ξ D C η₀) := by
  simpa only [I01.ordinaryWitnessChoice, dif_pos h] using h.choose_spec

theorem geodesic_choice_spec {Ω : Type} [MeasurableSpace Ω]
    (x : I01.OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (v : S18.Witness I01.prototypeChart.1) (C η : ℝ)
    (h : ∃ γ, I01.OrdinaryGeodesicSpec x ξ D v C η γ) :
    I01.OrdinaryGeodesicSpec x ξ D v C η (I01.ordinaryGeodesic x ξ D v C η) := by
  simpa only [I01.ordinaryGeodesic, dif_pos h] using h.choose_spec

/-- The measurable subset retains exactly the mass of a null-measurable event. -/
theorem measure_core {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {E : Set Ω}
    (h : NullMeasurableSet E μ) : μ (I01.measurableCore μ E) = μ E := by
  apply measure_congr
  simpa only [I01.measurableCore, compl_compl] using h.compl.toMeasurable_ae_eq.compl

/-- Once chosen under the original law, the same path works under every
absolutely continuous law; there is no further choice of a version. -/
theorem geodesic_under_ac {Ω : Type} [MeasurableSpace Ω]
    {x : I01.OrdinaryData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {v : S18.Witness I01.prototypeChart.1} {C η : ℝ} {γ : Ω → C(ℝ,I01.prototypeChart.1)}
    (h : I01.OrdinaryGeodesicSpec x ξ D v C η γ) {ν : Measure Ω}
    (hν : ν ≪ x.law) :
    ∀ᵐ ω ∂ν, ω ∈ v.event (x.passage ξ.val 0) (x.metric ξ D) C η →
      S18.ArcGeodesic (x.metric ξ D ω) v.W v.p₀ v.p₁
        (v.length (x.metric ξ D ω)).toReal (γ ω) ∧ range (γ ω) ⊆ v.K :=
  h.2.filter_mono hν.ae_le

/-- An upper factor strictly below the finite optimum cannot hold almost surely. -/
theorem not_upper_below {Ω : Type} [MeasurableSpace Ω]
    (x : I01.OrdinaryData Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hfin : (x.comparison ξ D).C 0 < ∞) {η : ℝ} (hη : 0 < η)
    (hηC : η < ((x.comparison ξ D).C 0).toReal) :
    ¬ S17.Upper x.law (x.passage ξ.val 0) (x.metric ξ D)
      (Real.toNNReal (((x.comparison ξ D).C 0).toReal - η / 2)) := by
  intro h
  let C := (x.comparison ξ D).C 0
  have hle : C ≤ ENNReal.ofReal (C.toReal - η / 2) := by
    apply sInf_le
    refine ⟨Real.toNNReal (C.toReal - η / 2), rfl, ?_⟩
    intro μ hμ
    obtain rfl : μ = x.law := hμ
    exact h
  have hlt : ENNReal.ofReal (C.toReal - η / 2) < C := by
    conv_rhs => rw [← ENNReal.ofReal_toReal (show C ≠ ∞ from hfin.ne)]
    apply ENNReal.ofReal_lt_ofReal_iff (lt_trans hη hηC) |>.2
    linarith
  exact (not_lt_of_ge hle) hlt

end CriticalFK.P522
