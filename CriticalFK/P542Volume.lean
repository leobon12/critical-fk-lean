import CriticalFK.P542Profiles
import CriticalFK.P542Law
import CriticalFK.P542Restrict
import CriticalFK.I01StatementsActualSpatial
import CriticalFK.P70Units
import CriticalFK.P1600Env
import CriticalFK.K15Companion

/-! P542: Corollary 8.4 for the maps with exactly n edges (p. 148). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P542
open CriticalFK.S15 CriticalFK.I01

/-- In the chart of the limit sphere, with length unit one, the readings are those of `testFam`. -/
theorem placedLength_value (F : ℕ → C(ST1.Sphere, ST1.Sphere)) (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere)
    (hF : ∀ j z, F j z = (f j).symm z) (u : ℕ → ℝ) (hu : ∀ j, u j = 1) (j q k : ℕ) :
    (placedLength F u).value j q k = extremalLength roundArea (testFam (f j) q k) := by
  have h1 : F j = (⟨(f j).symm, (f j).symm.continuous⟩ : C(ST1.Sphere, ST1.Sphere)) := ContinuousMap.ext (hF j)
  change extremalLength (ENNReal.ofReal (u j) • roundArea)
    {γ | (tests q k).Accepts (S12.curveRead ((F j).comp γ))} = _
  rw [hu, ENNReal.ofReal_one, one_smul, h1]; rfl

theorem stageMap_sphere (s : S09.SphereSample) (f : ST1.Sphere ≃ₜ ST1.Sphere) (z : ST1.Sphere) :
    stageMap .sphere s f z = f.symm z := by simp [stageMap, gaugeMap]

/-- The length profile of a test, for one sample. -/
def lower (f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, liminf (fun j => extremalLength roundArea (testFam (f j) q k)) atTop

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

theorem surface_value (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) (j q k : ℕ) :
    (surfaceValues .sphere x T j ω 0 q k).2 =
      extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k) :=
  placedLength_value _ (fun j => primaryCoordinate x.primary ω j)
    (fun j z => stageMap_sphere (x.sphere ω).1 _ z) _ hT j q k

theorem surface_lower (x : RawSurfaceData Ω) (T : CostUnits) (hT : ∀ j, T.length 0 j = 1) (ω : Ω) (q : ℕ) :
    (surfaceProfiles .sphere x T ω 0 q).2.1 = lower (fun j => primaryCoordinate x.primary ω j) q := by
  change ⨆ k, liminf (fun j => (surfaceValues .sphere x T j ω 0 q k).2) atTop = _
  simp only [surface_value x T hT]; rfl

theorem surface_tendsto {x : RawSurfaceData Ω} {T : CostUnits} (hT : ∀ j, T.length 0 j = 1)
    (h : HasSurfaceLimits x T) : ∀ᵐ ω ∂x.primary.law, ∀ q k, ∃ L, Tendsto (fun j =>
      extremalLength roundArea (testFam (primaryCoordinate x.primary ω j) q k)) atTop (𝓝 L) := by
  filter_upwards [(h .sphere).2.2.1 (by decide)] with ω ⟨v, hv⟩ q k
  refine ⟨(v 0 q k).2, ?_⟩
  have h1 := ((continuous_snd.tendsto _).comp
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv 0) q) k))
  refine h1.congr fun j => ?_
  exact surface_value x T hT ω j q k

theorem rawLimits_of {x : RawSurfaceData Ω} {T : CostUnits} (hT : ∀ j, T.length 0 j = 1)
    (h : HasSurfaceLimits x T) : HasRawELLimits x (fun _ => 1) := by
  refine ⟨fun j q k => ?_, ?_⟩
  · have h1 : Measurable fun ω => (surfaceValues .sphere x T j ω 0 q k).2 :=
      ((measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply 0).comp
        ((h .sphere).1 j)))).snd
    simp only [surface_value x T hT] at h1
    exact h1
  · filter_upwards [surface_tendsto hT h] with ω hω q k
    obtain ⟨L, hL⟩ := hω q k
    have h2 : Tendsto (fun j => (rawVariationalArray x ω).value j q k / ENNReal.ofReal 1) atTop (𝓝 L) := by
      simp only [ENNReal.ofReal_one, div_one]; exact hL
    exact h2.liminf_eq.symm ▸ h2

/-- The limits exist along subsequences too, and the readings are Borel. -/
theorem surfaceLimits_restrict {x : RawSurfaceData Ω} {T : CostUnits} (h : HasSurfaceLimits x T) {r : ℕ → ℕ}
    (hr : StrictMono r) : HasSurfaceLimits (x.restrict r) (T.restrict r) := by
  intro g
  have hv : ∀ j, Measurable (surfaceValues g (x.restrict r) (T.restrict r) j) := fun j => (h g).1 (r j)
  have hc : ∀ j a q k, Measurable fun ω => surfaceValues g (x.restrict r) (T.restrict r) j ω a q k :=
    fun j a q k => (measurable_pi_apply k).comp ((measurable_pi_apply q).comp ((measurable_pi_apply a).comp (hv j)))
  refine ⟨hv, ?_, fun hg => ?_, (h g).2.2.2.mono fun ω hω => by rw [P1600.surfaceProfiles_restrict hω hr]; exact hω⟩
  · refine Measurable.of_eval fun a => Measurable.of_eval fun q => ?_
    exact ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).fst).prodMk
      (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).fst)).prodMk
      ((Measurable.iSup fun k => Measurable.liminf fun j => (hc j a q k).snd).prodMk
      (Measurable.iSup fun k => Measurable.limsup fun j => (hc j a q k).snd))
  · filter_upwards [(h g).2.2.1 hg] with ω ⟨v, hv⟩ using ⟨v, hv.comp hr.tendsto_atTop⟩

theorem lower_subseq {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} (h : ∀ q k, ∃ L, Tendsto (fun j =>
    extremalLength roundArea (testFam (f j) q k)) atTop (𝓝 L)) {r : ℕ → ℕ} (hr : StrictMono r) (q : ℕ) :
    lower (fun j => f (r j)) q = lower f q := by
  refine iSup_congr fun k => ?_
  obtain ⟨L, hL⟩ := h q k
  exact (hL.comp hr.tendsto_atTop).liminf_eq.trans hL.liminf_eq.symm

end Surface

/-- All rings of the chart from the bound on the good tests, for one sample; no limits are needed. -/
theorem rings_of_lower {f : ℕ → ST1.Sphere ≃ₜ ST1.Sphere} {R c : ℝ} (hc : 0 < c)
    (h : ∀ q, Good R q → ENNReal.ofReal c ≤ lower f q) (z : ℂ) (s : ℝ) (hz : Allowed R z s) :
    ∀ᶠ j in atTop, ENNReal.ofReal (c / 2) ≤ extremalLength roundArea (ringFam (f j) R ⟨z, s, 1, 2⟩) := by
  have hs := hz.1
  obtain ⟨q, k, h1, h2, h3⟩ := exists_test z hs
  have hq : Good R q := ⟨h3.trans ((Metric.closedBall_subset_closedBall (by linarith)).trans
    (hz.2.1.trans Metric.ball_subset_closedBall)), z, s, k, hz, h2⟩
  have h4 : ENNReal.ofReal (c / 2) < lower f q :=
    ((ENNReal.ofReal_lt_ofReal_iff hc).2 (by linarith)).trans_le (h q hq)
  obtain ⟨k', h5⟩ := lt_iSup_iff.1 h4
  filter_upwards [eventually_lt_of_lt_liminf h5] with j hj
  exact hj.le.trans (test_le_ring (h1 k'))

/-- Statements about the unit maps in the chart `sphere` from those about ONE extraction of maps of random size at the
same scales: a lower bound (c R) for the good tests in every ball gives another one (c' R). -/
def UnitTransfer : Prop :=
  ∀ (P : ℕ → ℝ) (T : CostUnits), (∀ j, 0 < P j) → Tendsto P atTop atTop → T.Positive → (∀ j, T.length 0 j = 1) →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (x : RawSurfaceData Ω) (r : ℕ → ℕ), StrictMono r ∧
      IsRawChartExtraction x ∧ IsSharedInput (inputLaw x) ∧ x.primary.scale = P ∘ r ∧
      HasSurfaceLimits x (T.restrict r) ∧
      ∀ c : ℝ → ℝ, (∀ R, 0 < R → 0 < c R ∧
          ∀ᵐ ω ∂x.primary.law, surfaceProfiles .sphere x (T.restrict r) ω 0 ∉ Bad R (c R)) →
        ∃ c' : ℝ → ℝ, ∀ R, 0 < R → 0 < c' R ∧
          ∀ (n : ℕ → ℕ) (Ω' : Type) [MeasurableSpace Ω'] (y : RawSurfaceData Ω'), IsUnitChartExtraction n y →
            y.primary.scale = P ∘ r → HasSurfaceLimits y (T.restrict r) →
            ∀ᵐ ω ∂y.primary.law, surfaceProfiles .sphere y (T.restrict r) ω 0 ∉ Bad R (c' R)

/-- U8.5-volume (repaired text). -/
theorem U8_5_volume'_from (h1 : ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
      IsUnitChartExtraction n x → Settled x.primary) (hb : U8_5_raw_on') (hT : UnitTransfer)
    (hP : I01.SpatialProfilesMeasurable) : U8_5_volume' := by
  intro Ω _ x T hT' hx
  have key : ∀ R : ℝ, 0 < R → S15.C8_4b (exactChartReaders x R).toRawReadouts := by
    intro R hR
    obtain ⟨-, hxl, hxp⟩ := hP Ω x T hx
    have hxm : Measurable (P534.sphereRecord x T) := hxl.prodMk hxp
    obtain ⟨Ω', m, y, hy, hyT, -, hnull⟩ := P534.repaired_null hxm hx.2.2.2.1.2
    have hscale : y.primary.scale = unitScale ∘ x.index := hy.1.2.1
    have hlim : Tendsto y.primary.scale atTop atTop := by
      rw [hscale]
      refine tendsto_atTop_mono (fun j => le_max_right _ _) ?_
      exact P70.B_tendsto.comp ((tendsto_add_atTop_nat 1).comp hy.1.1)
    have hpos : ∀ j, 0 < y.primary.scale j := fun j => by rw [hscale]; exact unitScale_pos _
    have hTp : (sizeUnits T x.index).Positive := fun a j => ⟨hT' _, one_pos⟩
    obtain ⟨Ω₁, m₁, z, r, hr, hz, hzi, hzs, hzl, htr⟩ := hT y.primary.scale (sizeUnits T x.index) hpos hlim hTp fun _ => rfl
    have hone : ∀ j, ((sizeUnits T x.index).restrict r).length 0 j = 1 := fun _ => rfl
    have hc : ∀ R : ℝ, ∃ c : ℝ, 0 < R → 0 < c ∧
        ∀ᵐ ω ∂z.primary.law, surfaceProfiles .sphere z ((sizeUnits T x.index).restrict r) ω 0 ∉ Bad R c := by
      intro R
      by_cases hR : 0 < R
      · obtain ⟨c, hc, hzb⟩ := raw_testBound hb hz hzi (rawLimits_of hone hzl) hR
        refine ⟨c, fun _ => ⟨hc, ?_⟩⟩
        filter_upwards [hzb] with ω hω
        rintro ⟨q, ⟨-, u, s, k, hu, hf⟩, hlt⟩
        rw [surface_lower _ _ hone] at hlt
        exact absurd (hlt.trans_le ((hω u s q k hu hf).trans
          (le_iSup (fun k => liminf (fun j => extremalLength roundArea
            (testFam (primaryCoordinate z.primary ω j) q k)) atTop) k))) (lt_irrefl _)
      · exact ⟨0, fun h => absurd h hR⟩
    choose c₀ hc₀ using hc
    obtain ⟨c', hc'⟩ := htr c₀ hc₀
    obtain ⟨hc, hyb⟩ := hc' R hR
    set c := c' R
    have hyr : IsUnitChartExtraction (x.index ∘ r) (y.restrict r) :=
      surface_restrict (κ := .unit x.index) hy (h1 x.index Ω' y hy) hr
    have hy1 := hyb (x.index ∘ r) Ω' (y.restrict r) hyr rfl (surfaceLimits_restrict hyT hr)
    have hy2 : ∀ᵐ ω ∂y.primary.law, surfaceProfiles .sphere y (sizeUnits T x.index) ω 0 ∉ Bad R c := by
      change ∀ᵐ ω ∂y.primary.law, _ at hy1
      filter_upwards [hy1, surface_tendsto (T := sizeUnits T x.index) (fun _ => rfl) hyT] with ω hω hl
      rintro ⟨q, hq, hlt⟩
      refine hω ⟨q, hq, ?_⟩
      rw [surface_lower _ _ (fun _ => rfl)] at hlt ⊢
      exact lt_of_eq_of_lt (lower_subseq hl hr q) hlt
    let S : Set (S09.SphereSample × (ReadChart → SurfaceProfiles)) := {v | v.2 .sphere 0 ∈ Bad R c}
    have hSm : MeasurableSet S :=
      ((measurable_pi_apply 0).comp ((measurable_pi_apply ReadChart.sphere).comp measurable_snd))
        (measurableSet_bad R c)
    have hym : Measurable fun ω => ((y.sphere ω).1, fun g => surfaceProfiles g y (sizeUnits T x.index) ω) :=
      hy.2.2.1.fst.prodMk (Measurable.of_eval fun g => (hyT g).2.1)
    have h2 : y.primary.law ((fun ω => ((y.sphere ω).1,
        fun g => surfaceProfiles g y (sizeUnits T x.index) ω)) ⁻¹' S) = 0 := by
      rw [ae_iff] at hy2; simp only [not_not] at hy2; exact hy2
    have h3 : x.law.map (P534.sphereRecord x T) S = 0 := hnull ((Measure.map_apply hym hSm).trans h2)
    rw [Measure.map_apply hxm hSm] at h3
    have hx1 : ∀ᵐ ω ∂x.law, spatialProfiles .sphere x T ω 0 ∉ Bad R c := by
      have h4 : ∀ᵐ ω ∂x.law, ω ∉ _ := measure_eq_zero_iff_ae_notMem.1 h3
      filter_upwards [h4] with ω h5 h7
      exact h5 h7
    refine (c84b_iff (P := x.law) (F := x.coordinate) R).2 ⟨c / 2, by positivity, ?_⟩
    filter_upwards [hx1] with ω hω z' s hz'
    refine rings_of_lower hc (fun q hq => ?_) z' s hz'
    by_contra hcon
    refine hω ⟨q, hq, ?_⟩
    refine lt_of_eq_of_lt ?_ (not_le.1 hcon)
    refine iSup_congr fun k => ?_
    refine congrArg (fun v : ℕ → ℝ≥0∞ => liminf v atTop) (funext fun j => ?_)
    exact placedLength_value _ (x.coordinate ω) (fun j z => stageMap_sphere (x.limit ω) _ z) _ (fun _ => rfl) j q k
  intro R hR
  exact ⟨c84a_of_c84b key R, key R hR⟩

end CriticalFK.P542
