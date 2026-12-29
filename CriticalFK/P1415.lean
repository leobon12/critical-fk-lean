import CriticalFK.P1415Cutoff
import CriticalFK.P372Lower
import CriticalFK.P514Marginals
import CriticalFK.P523Plan
import CriticalFK.P546Band

/-! P1415. Gap2 of the plan of P523: uniform lower winding and traversal probabilities at the rigid factor. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1415
open I01 S17

/-- A normalized budget below t is a raw budget below t times the unit. -/
theorem normalized_lt_iff {c : ℝ≥0∞} {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    c / ENNReal.ofReal u < ENNReal.ofReal t ↔ c < ENNReal.ofReal (t * u) := by
  rw [ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hu).ne') (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.ofReal_mul ht]

/-- Walks with ends in P, a separated compact set, cost at least c times the cutoff in the limit. -/
theorem no_cheap_walk {Ω : Type*} {O : Window} {W : ℕ → Type*} {E : PassageData Ω O W} {ω : Ω} {d : P02.Distance O}
    {c : ℝ≥0} (hL : LowerAt E d c ω) {K : Set O} (hK : IsCompact K) {P : Set (O × O)} (hP : IsCompact P) {a t : ℝ}
    (hA : ∀ p ∈ P, ENNReal.ofReal a ≤ d p) (ht : 0 < t) (hta : t < a * c) :
    ∀ᶠ j in atTop, ¬ ∃ w : W j, E.available ω j w ∧ range (E.draw ω j w) ⊆ K ∧
      (E.draw ω j w 0, E.draw ω j w 1) ∈ P ∧ E.cost ω j w ≤ ENNReal.ofReal t := by
  by_contra hcon
  obtain ⟨p, hp, h⟩ := P372.limit_pair (t := t.toNNReal) hL hK hP
    (by simpa [Filter.Frequently, ENNReal.ofReal] using hcon)
  have h1 : ENNReal.ofReal ((c : ℝ) * a) ≤ ENNReal.ofReal t := by
    rw [ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact (mul_le_mul_right (hA p hp) _).trans h
  rw [ENNReal.ofReal_le_ofReal_iff ht.le] at h1
  linarith

theorem winding_marginal {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ)
    (i : ℤ) (j : ℕ) (hr : MeasurableReader (x.passage ξ i)) {s : Set ℝ≥0∞} (hs : MeasurableSet s) :
    windingLaw (((x.index j : ℤ) - i).toNat) s =
      x.law {ω | windingCost (x.passage ξ i) ω j shellGeometry prototypeShell ∈ s} := by
  have h := congrArg (fun m => m (Prod.fst ⁻¹' s)) (P514.OrdinaryCostMarginals_of Ω x hx ξ i j)
  have h1 := (P372.measurable_windingCost hr j shellGeometry prototypeShell).prodMk
    (P372.measurable_traversalCost hr j shellGeometry prototypeShell)
  rw [Measure.map_apply h1 (measurable_fst hs), jointPrototypeLaw,
    Measure.map_apply P514.palmCosts_measurable (measurable_fst hs)] at h
  rw [windingLaw, Measure.map_apply P514.palmCosts_measurable.fst hs]
  exact h.symm

theorem traversal_marginal {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ)
    (i : ℤ) (j : ℕ) (hr : MeasurableReader (x.passage ξ i)) {s : Set ℝ≥0∞} (hs : MeasurableSet s) :
    traversalLaw (((x.index j : ℤ) - i).toNat) s =
      x.law {ω | traversalCost (x.passage ξ i) ω j shellGeometry prototypeShell ∈ s} := by
  have h := congrArg (fun m => m (Prod.snd ⁻¹' s)) (P514.OrdinaryCostMarginals_of Ω x hx ξ i j)
  have h1 := (P372.measurable_windingCost hr j shellGeometry prototypeShell).prodMk
    (P372.measurable_traversalCost hr j shellGeometry prototypeShell)
  rw [Measure.map_apply h1 (measurable_snd hs), jointPrototypeLaw,
    Measure.map_apply P514.palmCosts_measurable (measurable_snd hs)] at h
  rw [traversalLaw, Measure.map_apply P514.palmCosts_measurable.snd hs]
  exact h.symm

theorem lower_estimates (h7 : I01.P9_7) (hi : I01.OrdinaryExtractionInput) (hc : I01.OrdinarySurfaceCompanion) :
    P523.LowerEstimates := by
  intro ξ D hD η hη hη1
  obtain ⟨α, q, a₀, b₀, -, -, -, -, -, hin⟩ := hi ξ D hD
  by_cases h0 : ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀), Nonempty (OrdinaryExtractions Ω₀)
  swap
  · exact ⟨1, one_pos, fun Ω m z => absurd ⟨Ω, m, ⟨z⟩⟩ h0⟩
  obtain ⟨Ω₀, m₀, ⟨z₀⟩⟩ := h0
  have hb : OrdinaryBand prototypeChart.1 shellGeometry prototypeShell := (hin Ω₀ z₀).2.2.1
  have hη2 : 0 < η / 2 := half_pos hη
  obtain ⟨a₁, ha₁, h₁⟩ := exists_cutoff hc hi hD (P372.isCompact_farPairs hb) (P372.farPairs_ne hb) hη2
  obtain ⟨a₂, ha₂, h₂⟩ := exists_cutoff hc hi hD (P372.isCompact_crossPairs hb) (P372.crossPairs_ne hb) hη2
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, ?_⟩
  intro Ω _ z hdiv hC hfin r t ht hta
  obtain ⟨hprob, -, -, hE, hreg, -⟩ := hin Ω z
  obtain ⟨hpos, hread, hspl⟩ := hE r
  obtain ⟨c, hc0, hrig⟩ := h7 ξ D hD Ω z hdiv hC hfin
  have hfac : P523.factor z ξ D = c := by
    rw [P523.factor, show (z.val.comparison ξ D).C 0 = c from (hrig 0).1, ENNReal.coe_toReal]
  have hL : ∀ᵐ ω ∂z.val.law, LowerAt (z.val.passage ξ.val r) (z.val.metric ξ D ω) c ω := by
    filter_upwards [(hrig r).2.2 z.val.law rfl] with ω hω using hω.2
  rw [hfac] at hta
  have hc0' : (0 : ℝ) < c := hc0
  have ht₁ : t < a₁ * c := hta.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hc0'.le)
  have ht₂ : t < a₂ * c := hta.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hc0'.le)
  have hu := P523.unit_pos z ξ r
  have hρ := (P372.band_pos hb).1
  have hW : limsup (fun j => z.val.law {ω | normalizedWinding (z.val.passage ξ.val r) shellGeometry prototypeShell j ω <
      ENNReal.ofReal t}) atTop ≤ ENNReal.ofReal (η / 2) := by
    refine (P372.limsup_measure_le (fun j => measurableSet_lt
      ((P372.measurable_windingCost hread j _ _).div_const _) measurable_const) ?_).trans (h₁ Ω z)
    filter_upwards [hL, hreg] with ω hω hr hA
    filter_upwards [no_cheap_walk hω (P372.isCompact_envelope hb) (P372.isCompact_farPairs hb) hA ht ht₁,
      P546.winding_witness hpos hspl.1 hb (hr.2 r).1] with j hj hm hmem
    exact hj (hm _ hmem)
  have hT : limsup (fun j => z.val.law {ω | normalizedTraversal (z.val.passage ξ.val r) shellGeometry prototypeShell j ω <
      ENNReal.ofReal t}) atTop ≤ ENNReal.ofReal (η / 2) := by
    refine (P372.limsup_measure_le (fun j => measurableSet_lt
      ((P372.measurable_traversalCost hread j _ _).div_const _) measurable_const) ?_).trans (h₂ Ω z)
    filter_upwards [hL] with ω hω hA
    filter_upwards [no_cheap_walk hω (P372.isCompact_envelope hb) (P372.isCompact_crossPairs hb) hA ht ht₂]
      with j hj hmem
    exact hj (P372.traversal_witness hpos hmem)
  have hlt : ENNReal.ofReal (η / 2) < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)
  filter_upwards [eventually_lt_of_limsup_lt (hW.trans_lt hlt), eventually_lt_of_limsup_lt (hT.trans_lt hlt)]
    with k hk₁ hk₂
  constructor
  · refine le_trans (le_of_eq ?_) hk₁.le
    refine (winding_marginal z.property.1 ξ.val r k hread measurableSet_Iio).trans (congrArg _ ?_)
    ext ω
    exact (normalized_lt_iff ht.le (hu k)).symm
  · have hm : MeasurableSet {ω | normalizedTraversal (z.val.passage ξ.val r) shellGeometry prototypeShell k ω <
        ENNReal.ofReal t} := measurableSet_lt ((P372.measurable_traversalCost hread k _ _).div_const _) measurable_const
    have h3 : traversalLaw (P523.offsetIndex z r k) (Ici (ENNReal.ofReal (t * P523.unit z ξ r k))) =
        z.val.law {ω | normalizedTraversal (z.val.passage ξ.val r) shellGeometry prototypeShell k ω <
          ENNReal.ofReal t}ᶜ := by
      refine (traversal_marginal z.property.1 ξ.val r k hread measurableSet_Ici).trans (congrArg _ ?_)
      ext ω
      exact not_lt.symm.trans (not_congr (normalized_lt_iff ht.le (hu k)).symm)
    rw [h3, prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ hη.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hk₂.le 1

/-- Gap2 of P523. -/
theorem Gap2_of (h7 : CriticalFK.I01.P9_7) (hi : CriticalFK.I01.OrdinaryExtractionInput)
    (hc : CriticalFK.I01.OrdinarySurfaceCompanion) : CriticalFK.P523.Gap2 :=
  lower_estimates h7 hi hc

end CriticalFK.P1415

#print axioms CriticalFK.P1415.Gap2_of
#print axioms CriticalFK.P523.Gap2
