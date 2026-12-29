import CriticalFK.P1912Read
import CriticalFK.P534Plan
import CriticalFK.P1620

/-! P1912: **the central loop is forgotten**, `P534.Gap7`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1912
open I01 P534

/-- A density which is read by R. -/
theorem map_weight {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {μ : Measure Ω} {R : Ω → E} (hR : Measurable R) {h : E → ℝ≥0∞}
    (hh : Measurable h) : (μ.withDensity fun ω => h (R ω)).map R = (μ.map R).withDensity h := by
  ext A hA
  rw [Measure.map_apply hR hA, withDensity_apply _ (hR hA), withDensity_apply _ hA, setLIntegral_map hA hh hR]

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The core** for an extraction whose finite maps without central loop have nearly their own law, with summable errors. -/
theorem core {y : RawSurfaceData Ω} {m : ℕ → ℕ} {T : ℕ → ℝ} {g : S09.SphereMarked → ℝ≥0∞} (hm : StrictMono m) (hy : IsUnitChartExtraction m y)
    (hl : HasSurfaceLimits y (sizeUnits T m)) (hb : ∀ᵐ ω ∂y.primary.law, P1382.Settles fun j => budgetBits T (y.primary.finite j ω))
    (hg : Measurable g) (hc : ∃ (c : S09.SphereMarked → Bool) (w : S09.SphereSample × Bool → ℝ≥0∞), Measurable c ∧ Measurable w ∧ ∀ z, g z = w (z.1, c z))
    (hp : ∀ᵐ z ∂y.primary.law.map y.sphere, g z ≠ 0 ∧ g z ≠ ⊤)
    (hs : ((y.primary.law.map y.sphere).withDensity g).map Prod.fst = S09.sphereSamplingLaw) {ε : ℕ → ℝ≥0∞} (hε : ∑' j, ε j ≠ ⊤)
    (hf : ∀ j A, MeasurableSet A → (y.primary.law.withDensity fun ω => g (y.sphere ω)) ((fun ω => dropFlag (y.primary.finite j ω)) ⁻¹' A) ≤
      sizeLaw (m j) A + ε j) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (x : SpatialData Ω'), x.index = m ∧ IsCoreWith repairedClause x T := by
  obtain ⟨hprim, -, hS, -, -, -, -, hsp, hch, -⟩ := id hy
  have hfin : ∀ j, Measurable (y.primary.finite j) := fun j => (hprim.2.2.1 j).1
  let ν := y.primary.law.withDensity fun ω => g (y.sphere ω)
  have hνS : ν.map y.sphere = (y.primary.law.map y.sphere).withDensity g := map_weight hS hg
  have hνac : ν ≪ y.primary.law := withDensity_absolutelyContinuous _ _
  have hlim : ν.map (fun ω => (y.sphere ω).1) = S09.sphereSamplingLaw := by
    rw [← hs, ← hνS, Measure.map_map measurable_fst hS]; rfl
  have hν : IsProbabilityMeasure ν := by
    have := P193.sphereSamplingLaw_probability
    rw [← hlim] at this
    exact (Measure.isProbabilityMeasure_map_iff hS.fst.aemeasurable).1 this
  obtain ⟨W, _, ρ, K, X, hρ, hK, hX, hXl, hXk, hXe⟩ := redraw_all (μ := ν) (Y := fun j ω => dropFlag (y.primary.finite j ω))
    (fun j => dropFlag_measurable.comp (hfin j)) (fun j => sizeLaw (m j)) (fun j => sizeLaw_prob (m j)) hε hf
  let μ' := ν.prod ρ
  let x := loopless y m μ' K X
  have hfst : μ'.map Prod.fst = ν := by
    change (ν.prod ρ).map Prod.fst = ν
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have up : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂y.primary.law, p ω) → ∀ᵐ t ∂μ', p t.1 := fun h =>
    Measure.quasiMeasurePreserving_fst.ae (hνac.ae_le h)
  have good : ∀ᵐ t ∂μ', GoodAt y m K X t := by
    have h1 : ∀ᵐ t ∂μ', ∀ j, (X j t).1 = m j := ae_all_iff.2 fun j =>
      ae_of_ae_map (hX j).aemeasurable (by rw [hXl j]; exact sizeLaw_size (m j))
    filter_upwards [h1, hXe] with t a b using ⟨a, b⟩
  have hxf : ∀ j, Measurable (x.finite j) := fun j => (toSize_measurable (m j)).comp (hX j)
  have hcharts : BorelCharts x := loopless_charts hK hch
  -- the spatial clauses
  have hspatial : IsSpatialExtraction x := by
    refine ⟨hm, (inferInstance : IsProbabilityMeasure (ν.prod ρ)), fun j => ⟨hxf j, ?_⟩, hS.fst.comp measurable_fst, ?_, ?_⟩
    · change μ'.map (toSize (m j) ∘ X j) = finiteLaw (m j)
      rw [← Measure.map_map (toSize_measurable (m j)) (hX j), hXl j, sizeLaw_toSize]
    · change μ'.map ((fun ω => (y.sphere ω).1) ∘ Prod.fst) = _
      rw [← Measure.map_map hS.fst measurable_fst, hfst, hlim]
    · filter_upwards [good, up hsp] with t h1 h2
      have h3 := h1.compares hXk h2
      exact ⟨h3.positive, h3.mesh, h3.area, h3.loops, h3.marks⟩
  -- the numerical limits
  have hobs : HasObservationLimits x T := by
    refine ⟨P502.ObservationMeasurability_of _ x hxf T, ?_⟩
    filter_upwards [good, up ((hl .finite).2.2.1 (by decide))] with t h1 ⟨v, h2⟩ q k
    refine tends_liminf (v := fun j => obsAt (stagesOf y t.1 j).1 (T (m j)) q k) (c := (v 0 q k).1)
      ((h1.late hXk).mono fun j e => congrArg (fun s : Stg => obsAt s.1 (T (m j)) q k) e) ?_
    have h3 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 0) q) k).fst_nhds
    simpa only [obs_surface] using h3
  have hvar : HasVariationalLimits x T := by
    refine ⟨fun j q r => ?_, fun j q r => ?_, ?_⟩
    · have h1 := (P535.VariationalMeasurability_repaired_of _ x hspatial hcharts j).1
      have h2 := (measurable_pi_apply (Nat.pair q r)).comp h1
      simpa only [Function.comp_def, Nat.unpair_pair] using h2
    · have h1 := (P535.budget_D7_3 x hxf T j fun k T q r => P535.jointBudget_measurableSet k T _ r).1
      have h2 := (measurable_pi_apply (Nat.pair q r)).comp h1
      simpa only [Function.comp_def, Nat.unpair_pair] using h2
    · filter_upwards [good, up ((hl .sphere).2.2.1 (by decide)), up hb] with t h1 ⟨v, h2⟩ h3 q r
      constructor
      · refine tends_liminf (v := fun j => varAt (stagesOf y t.1 j).2 q r) (c := (v 0 q r).2) ?_ ?_
        · filter_upwards [h1.late hXk] with j e
          have e2 : (variationalArray x t).value j q r = varAt (x.coordinate t j) q r := rfl
          rw [e2, loopless_coordinate, ← e]; rfl
        · have h4 := (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h2 0) q) r).snd_nhds
          simpa only [var_surface] using h4
      · obtain ⟨c, hc⟩ := bud_settles h3 q r
        exact tends_liminf ((h1.late hXk).mono fun j e => congrArg (fun s : Stg => budAt T s.1 q r) e) hc
  -- the companion
  refine ⟨Ω × W, inferInstance, x, rfl, hspatial, hobs, hvar, ?_, hcharts⟩
  obtain ⟨c, w, hc, hw, hgw⟩ := hc
  have hp' : ∀ᵐ ω ∂y.primary.law, w ((y.sphere ω).1, c (y.sphere ω)) ≠ 0 ∧ w ((y.sphere ω).1, c (y.sphere ω)) ≠ ⊤ := by
    simpa only [hgw] using ae_of_ae_map hS.aemeasurable hp
  let R : Ω → (S09.SphereSample × Bool) × (ReadChart → SurfaceProfiles) := fun ω =>
    (((y.sphere ω).1, c (y.sphere ω)), fun g => surfaceProfiles g y (sizeUnits T m) ω)
  have hR : Measurable R := (hS.fst.prodMk (hc.comp hS)).prodMk (measurable_pi_iff.2 fun g => (hl g).2.1)
  have hw1 : Measurable fun r : (S09.SphereSample × Bool) × (ReadChart → SurfaceProfiles) => w r.1 := hw.comp measurable_fst
  refine ⟨Ω, inferInstance, y, fun t => c (y.sphere t.1), c, fun r => (w r)⁻¹, hy, hl, (hc.comp hS).comp measurable_fst, hc, hw.inv, ?_, ?_⟩
  · filter_upwards [up hp'] with t ht
    exact ⟨ENNReal.inv_ne_zero.2 ht.2, ENNReal.inv_ne_top.2 ht.1⟩
  · have e1 : x.law.map (fun t => ((x.limit t, c (y.sphere t.1)), fun g => spatialProfiles g x T t)) = μ'.map (R ∘ Prod.fst) := by
      refine Measure.map_congr ?_
      filter_upwards [good] with t h1
      exact Prod.ext rfl (funext fun g => h1.profiles hXk T g)
    have e2 : ν = y.primary.law.withDensity fun ω => w (R ω).1 := by
      change y.primary.law.withDensity (fun ω => g (y.sphere ω)) = _
      simp only [hgw]; rfl
    change y.primary.law.map R = _
    rw [e1, ← Measure.map_map hR measurable_fst, hfst, e2, map_weight hR hw1]
    refine (withDensity_inv_same hw1 ?_ ?_).symm
    · exact (ae_map_iff hR.aemeasurable (hw1 (measurableSet_singleton 0)).compl).2 (hp'.mono fun _ h => h.1)
    · exact (ae_map_iff hR.aemeasurable (hw1 (measurableSet_singleton ⊤)).compl).2 (hp'.mono fun _ h => h.2)

/-- **`P534.Gap7`: the central loop is forgotten.** -/
theorem Gap7_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P534.Gap7 := by
  intro Ω _ _ n T y g hn hT hy hl hb hg
  have hfin : ∀ j, Measurable (y.primary.finite j) := fun j => (hy.1.2.2.1 j).1
  obtain ⟨r, hr, hf⟩ := extraction_forall_of_eventually fun k : ℕ => hg.finite ((1 / 2 : ℝ) ^ k) (by positivity)
  have hs : IsSurface (.unit n) y := hy
  have hy' : IsUnitChartExtraction (n ∘ r) (y.restrict r) := P542.surface_restrict hs (P1620.settled h1 h3 hs) hr
  have hl' : HasSurfaceLimits (y.restrict r) (sizeUnits T (n ∘ r)) := P542.surfaceLimits_restrict hl hr
  have hb' : ∀ᵐ ω ∂(y.restrict r).primary.law, P1382.Settles fun j => budgetBits T ((y.restrict r).primary.finite j ω) := by
    change ∀ᵐ ω ∂y.primary.law, _
    filter_upwards [hb] with ω h k
    obtain ⟨b, hk⟩ := h k
    exact ⟨b, hr.tendsto_atTop.eventually hk⟩
  have hε : ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ j) ≠ ⊤ :=
    (summable_geometric_two).tsum_ofReal_ne_top
  obtain ⟨Ω', i, x, hi, hx⟩ := core (y := y.restrict r) (hn.comp hr) hy' hl' hb' hg.measurable hg.colour hg.proper hg.sphere hε fun j A hA => by
    have hF : Measurable fun ω => dropFlag (y.primary.finite (r j) ω) := dropFlag_measurable.comp (hfin (r j))
    have h := hf j (A.indicator 1) (measurable_one.indicator hA) fun s => indicator_le_self' (fun _ _ => zero_le) s
    refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
    · change (y.primary.law.withDensity fun ω => g (y.sphere ω)) ((fun ω => dropFlag (y.primary.finite (r j) ω)) ⁻¹' A) = _
      rw [withDensity_apply _ (hF hA), ← lintegral_indicator (hF hA)]
      refine lintegral_congr fun ω => ?_
      by_cases h : dropFlag (y.primary.finite (r j) ω) ∈ A <;> simp [indicator, h]
    · congr 1
      unfold sizeLaw
      rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (mk_measurable _)]
      rfl
  exact ⟨Ω', i, x, r, hr, hi, hx⟩

end CriticalFK.P1912
#print axioms CriticalFK.P1912.Gap7_of
