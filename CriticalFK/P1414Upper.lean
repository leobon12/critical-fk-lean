import CriticalFK.P372
import CriticalFK.P368Optima
import CriticalFK.P369Offset
import CriticalFK.P514Marginals
import CriticalFK.P523Plan

/-! Attainment, offset transport, and the CDF consequence of a reference cutoff. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1414
open I01 S17

/-- Projection of the proved joint finite-cost marginal. -/
theorem winding_marginal {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) (ξ : ℝ) (i : ℤ) (j : ℕ)
    (hr : MeasurableReader (x.passage ξ i)) {s : Set ℝ≥0∞} (hs : MeasurableSet s) :
    windingLaw (((x.index j : ℤ) - i).toNat) s =
      x.law {ω | windingCost (x.passage ξ i) ω j shellGeometry prototypeShell ∈ s} := by
  have h := congrArg (fun m => m (Prod.fst ⁻¹' s))
    (P514.OrdinaryCostMarginals_of Ω x hx ξ i j)
  have h1 := (P372.measurable_windingCost hr j shellGeometry prototypeShell).prodMk
    (P372.measurable_traversalCost hr j shellGeometry prototypeShell)
  rw [Measure.map_apply h1 (measurable_fst hs), jointPrototypeLaw,
    Measure.map_apply P514.palmCosts_measurable (measurable_fst hs)] at h
  rw [windingLaw, Measure.map_apply P514.palmCosts_measurable.fst hs]
  exact h.symm

/-- Finite upper optima, including zero, are attained at every integer offset. -/
theorem upper_at_offset {Ω : Type} [MeasurableSpace Ω]
    (z : OrdinaryExtractions Ω) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric)
    (hD : ST2.IsCriticalDG ξ D)
    (hfin : (z.val.comparison ξ D).C 0 < ∞) (r : ℤ) :
    Upper z.val.law (z.val.passage ξ.val r) (z.val.metric ξ D)
      ((z.val.comparison ξ D).C 0).toNNReal := by
  have he : S18.upperOptimum
      (finiteUpper z.val.law (z.val.passage ξ.val 0) (z.val.metric ξ D)) =
        (z.val.comparison ξ D).C 0 := by
    change _ = S18.upperFactor {z.val.law} (z.val.passage ξ.val 0) (z.val.metric ξ D)
    simp only [S18.upperFactor, mem_singleton_iff, forall_eq]
    congr 1
    funext a
    simp only [finiteUpper, eq_comm]
  have hu := (P368.U9_optima_of Ω prototypeChart.1 (fun _ => WalkCode)
    z.val.law (z.val.passage ξ.val 0) (z.val.metric ξ D)).1
    ((z.val.comparison ξ D).C 0).toNNReal
    (he.trans (ENNReal.coe_toNNReal hfin.ne).symm)
  exact ((P369.U9_offset_of Ω prototypeChart.1 (fun _ => WalkCode)
    z.val.law (z.val.passage ξ.val) (z.val.metric ξ D) ξ.val ξ.property
    (P523.unit_pos z ξ 0) (z.property.2 ξ D hD) r).1 _).2 hu

/-- Division by the strictly positive ordinary unit preserves the closed threshold. -/
theorem normalized_le_iff {c : ℝ≥0∞} {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) :
    c / ENNReal.ofReal u ≤ ENNReal.ofReal t ↔ c ≤ ENNReal.ofReal (t * u) := by
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hu).ne' ENNReal.ofReal_ne_top, ENNReal.ofReal_mul ht]

/-- A reference cutoff with η/2 slack yields the eventual raw-cost CDF at η. -/
theorem upperCDF_of_reference (hin : OrdinaryExtractionInput)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D)
    (q : P372.Radii)
    (ha : Real.exp q.a = shellGeometry.inner * prototypeShell.radius)
    (hb : Real.exp q.b = shellGeometry.outer * prototypeShell.radius)
    {η M : ℝ} (hη : 0 < η) (hM : 0 < M)
    (hcut : ∀ (Ω : Type) [MeasurableSpace Ω] (z : OrdinaryExtractions Ω),
      1 - z.val.law {ω | P372.RefBound prototypeShell.center q (z.val.metric ξ D ω) M} ≤
        ENNReal.ofReal (η / 2)) : P523.UpperCDF ξ D η M := by
  intro Ω _ z _ hfin r t ht
  obtain ⟨α, p, a, b, -, -, -, -, -, hi⟩ := hin ξ D hD
  obtain ⟨hprob, -, -, hE, -⟩ := hi Ω z
  letI := hprob
  obtain ⟨hpos, hread, hsplice⟩ := hE r
  have hU := upper_at_offset z ξ D hD hfin r
  have ht0 : 0 < t := (mul_nonneg hM.le ENNReal.toReal_nonneg).trans_lt ht
  have ht' : (((z.val.comparison ξ D).C 0).toNNReal : ℝ) * M < t := by
    simpa only [P523.factor, ENNReal.toReal, mul_comm] using ht
  have hlim : limsup (fun j => z.val.law {ω | ENNReal.ofReal t <
      normalizedWinding (z.val.passage ξ.val r) shellGeometry prototypeShell j ω}) atTop ≤
        ENNReal.ofReal (η / 2) := by
    refine (P372.limsup_measure_le (fun j => measurableSet_lt measurable_const
      (P372.measurable_normalizedWinding hread shellGeometry prototypeShell j)) ?_).trans
        (hcut Ω z)
    filter_upwards [hU] with ω hω hA
    filter_upwards [P372.winding_eventually hpos hsplice ha hb hM.le hA hω ht'] with j hj
    exact not_lt.2 hj
  have hslack : ENNReal.ofReal (η / 2) < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hη).2 (by linarith)
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hslack)] with k hk
  have hm : MeasurableSet {ω | ENNReal.ofReal t <
      normalizedWinding (z.val.passage ξ.val r) shellGeometry prototypeShell k ω} :=
    measurableSet_lt measurable_const
      (P372.measurable_normalizedWinding hread shellGeometry prototypeShell k)
  have he : windingLaw (P523.offsetIndex z r k)
      (Iic (ENNReal.ofReal (t * P523.unit z ξ r k))) =
        z.val.law {ω | ENNReal.ofReal t <
          normalizedWinding (z.val.passage ξ.val r) shellGeometry prototypeShell k ω}ᶜ := by
    refine (winding_marginal z.property.1 ξ.val r k hread measurableSet_Iic).trans
      (congrArg _ ?_)
    ext ω
    exact (normalized_le_iff ht0.le (P523.unit_pos z ξ r k)).symm.trans not_lt.symm
  rw [he, prob_compl_eq_one_sub hm, ENNReal.ofReal_sub _ hη.le, ENNReal.ofReal_one]
  exact tsub_le_tsub_left hk.le 1

end CriticalFK.P1414
