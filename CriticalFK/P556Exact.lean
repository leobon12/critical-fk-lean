import CriticalFK.P1386Main
import CriticalFK.P1442Main
import CriticalFK.P1383Main
import CriticalFK.P541Dens
import CriticalFK.P541Rect
import CriticalFK.P1513
import CriticalFK.P535Final
import CriticalFK.P589Profiles
import CriticalFK.P1514
import CriticalFK.K15Companion

/-! P556: the charts of the maps of area one WITHOUT central loop converge to the prescribed normalization (pp. 148--150). L8.2 is
used for the maps of random size only (K37): there the tests in the chart `marks` have the values of the round sphere
(`P1386.free_round`), L7.27 carries the values to the unit companion (exactly n edges, central loop), and the density of its law
(`HasUnitCompanion`) to the given maps. The orientation excludes the conjugation. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal ComplexConjugate
namespace CriticalFK.P556
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P1386 CriticalFK.P541 CriticalFK.P703

/-! One sample. -/

/-- Uniform limits are limits on the plane. -/
theorem planeLimit_of_uniform {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N)
    (hu : TendstoUniformly (fun n => f n) N atTop) : PlaneLimit f N.symm fun z => z := by
  refine ⟨P46.isMobius_symm _ hN, continuous_id, Function.injective_id, fun K _ => ?_, ⟨N.symm, N.symm.continuous⟩,
    inverses_converge hu⟩
  have h1 := (CompactSpace.uniformContinuous_of_continuous N.symm.continuous).comp_tendstoUniformly hu
  have h2 := (h1.comp fun z : ℂ => (pt z : ST2.Sphere)).tendstoUniformlyOn (s := K)
  refine h2.congr_right fun z _ => ?_
  exact N.symm_apply_apply _

/-- Charts of positive orientation do not converge to a conjugation. -/
theorem not_conj {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N)
    (ho : ∀ n, S16.PositiveOrientation (f n)) (hu : TendstoUniformly (fun n => (f n).trans conjSphere) N atTop) : False := by
  have h1 := P1383.planeLimit_conj (planeLimit_of_uniform hN hu)
  have e : (fun n => ((f n).trans conjSphere).trans conjSphere) = f := funext fun n =>
    Homeomorph.ext fun z => P1383.conj_conj _
  rw [e] at h1
  have h2 := P1442.localTurn_limit ho h1 0
  have h3 : HasFDerivAt (fun z : ℂ => conj z) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.id ℝ ℂ)) 0 :=
    Complex.conjCLE.hasFDerivAt.comp 0 (hasFDerivAt_id 0)
  have h4 := P29.determinant_nonneg_of_localTurn h2 h3
  rw [P1383.det_conj, det_id] at h4
  linarith

/-- Round values and orientation give convergence. -/
theorem converge_of_round {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {a : ℕ → Fin 3 → ST2.Sphere} {b : Fin 3 → ST2.Sphere}
    (hb : Function.Injective b) (ha : ∀ i, Tendsto (fun n => a n i) atTop (𝓝 (b i)))
    (hm : ∀ n i, f n (a n i) = ST2.standardMarks i) (ho : ∀ n, S16.PositiveOrientation (f n))
    (he : P1600.Env fun n => (S16.prescribedNormalization b).symm.trans (f n))
    (hr : IsRound fun n => (S16.prescribedNormalization b).symm.trans (f n)) :
    TendstoUniformly (fun n => f n) (S16.prescribedNormalization b) atTop := by
  set N := S16.prescribedNormalization b with hN
  have hn : Near (fun n => N.symm.trans (f n)) (Homeomorph.refl _) := by
    refine P1600.near_of_round (a := fun n i => N (a n i)) (fun i => ?_) (fun n i => ?_) he hr
    · have := (N.continuous.tendsto _).comp (ha i)
      rwa [prescribed_marks hb i] at this
    · change f n (N.symm (N _)) = _
      rw [Homeomorph.symm_apply_apply, hm]
  rw [uniform_iff]
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, hφ, hn'⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s, hs, hu | hu⟩ := hn _ hn'
  · refine ⟨φ ∘ s, (uniform_iff _ _).1 ?_⟩
    have h1 := hu.comp N
    intro u hv
    filter_upwards [h1 u hv] with n h2 p
    have h3 := h2 p
    simpa using h3
  · refine (not_conj (f := fun n => f (ns (φ (s n)))) (prescribed_mobius b) (fun n => ho _) ?_).elim
    have h1 := hu.comp N
    intro u hv
    filter_upwards [h1 u hv] with n h2 p
    have h3 := h2 p
    simpa using h3

/-! The experiment. -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The comparison chart of the map without central loop, read from the sphere with its marks at 0, 1, ∞. -/
def exactChart (x : SpatialData Ω) (ω : Ω) (j : ℕ) : ST1.Sphere ≃ₜ ST1.Sphere :=
  (S16.prescribedNormalization (x.marks ω)).symm.trans (x.coordinate ω j)

theorem exact_value (x : SpatialData Ω) (T : ℕ → ℝ) (ω : Ω) (j q k : ℕ) :
    (placedLength (spatialMap .marks x ω) ((sizeUnits T x.index).length 0)).value j q k = val (exactChart x ω j) q k :=
  P542.placedLength_value _ (exactChart x ω) (fun j z => by
    change stageMap .marks (x.limit ω) _ z = S16.prescribedNormalization _ (_ : ST1.Sphere)
    simp [stageMap, gaugeMap, SpatialData.marks]) _ (fun _ => rfl) j q k

/-- What is asked of the profiles in the chart `marks`: round values, and lower = upper profile. -/
def Fine : Set SurfaceProfiles := {v | (∀ n, v 0 ∉ Bad n) ∧ ∀ q, (v 0 q).2.1 = (v 0 q).2.2}

theorem measurableSet_fine : MeasurableSet Fine := by
  have h0 : Measurable fun v : SurfaceProfiles => v 0 := measurable_pi_apply 0
  have e : Fine = (⋂ n, (fun v : SurfaceProfiles => v 0) ⁻¹' (Bad n)ᶜ) ∩ ⋂ q, {v | (v 0 q).2.1 = (v 0 q).2.2} := by
    ext v; simp [Fine]
  rw [e]
  refine (MeasurableSet.iInter fun n => h0 (measurableSet_bad n).compl).inter (MeasurableSet.iInter fun q => ?_)
  have h1 : Measurable fun v : SurfaceProfiles => v 0 q := (measurable_pi_apply q).comp h0
  exact measurableSet_eq_fun h1.snd.fst h1.snd.snd

theorem fine_iff (x : SpatialData Ω) (T : ℕ → ℝ) (ω : Ω) (h : spatialProfiles .marks x T ω ∈ Fine) :
    P1600.Env (exactChart x ω) ∧ IsRound (exactChart x ω) := by
  have h1 : ∀ q, (spatialProfiles .marks x T ω 0 q).2.1 = low (exactChart x ω) q := fun q => by
    change ⨆ k, liminf (fun j => (placedLength (spatialMap .marks x ω) ((sizeUnits T x.index).length 0)).value j q k)
      atTop = _
    simp only [exact_value x T]; rfl
  refine ⟨fun q => ?_, fun q ⟨n, hq⟩ => ?_⟩
  · have h2 : ⨆ k, liminf (fun j => (placedLength (spatialMap .marks x ω) ((sizeUnits T x.index).length 0)).value j q k)
        atTop = ⨆ k, limsup (fun j => (placedLength (spatialMap .marks x ω) ((sizeUnits T x.index).length 0)).value j q k)
          atTop := h.2 q
    simpa only [exact_value x T] using h2
  · by_contra hc
    exact h.1 n ⟨q, hq, fun h2 => hc ((h1 q).symm.trans h2)⟩

/-- From the unit companion to the given maps. -/
theorem fine_of_companion {x : SpatialData Ω} {T : ℕ → ℝ} {Ω' : Type} [MeasurableSpace Ω'] {y : RawSurfaceData Ω'}
    (hy : IsUnitChartExtraction x.index y)
    (hl : HasSurfaceLimits y (sizeUnits T x.index)) (hx : Measurable x.limit)
    (hxp : Measurable fun ω (g : ReadChart) => spatialProfiles g x T ω)
    (e : x.law.map (P534.sphereRecord x T) ≪ y.primary.law.map (P534.companionRecord y (sizeUnits T x.index)))
    (h : ∀ᵐ ω ∂y.primary.law, surfaceProfiles .marks y (sizeUnits T x.index) ω ∈ Fine) :
    ∀ᵐ ω ∂x.law, spatialProfiles .marks x T ω ∈ Fine := by
  have hY : Measurable (P534.companionRecord y (sizeUnits T x.index)) :=
    hy.2.2.1.fst.prodMk (measurable_pi_iff.2 fun g => (hl g).2.1)
  have hX : AEMeasurable (P534.sphereRecord x T) x.law := (hx.prodMk hxp).aemeasurable
  have hF : MeasurableSet {r : S09.SphereSample × (ReadChart → SurfaceProfiles) | r.2 .marks ∈ Fine} :=
    ((measurable_pi_apply ReadChart.marks).comp measurable_snd) measurableSet_fine
  have h1 : ∀ᵐ r ∂y.primary.law.map (P534.companionRecord y (sizeUnits T x.index)), r.2 .marks ∈ Fine :=
    (ae_map_iff hY.aemeasurable hF).2 h
  exact ae_of_ae_map hX (e.ae_le h1)

/-- **The charts converge** (P8.5 for the maps of area one). -/
theorem exact_converge (t : S48.TreeExists) (f : S48.FanTheorem) (hfam : SurfaceFamilyExists) (h27 : L7_27_actual) (h84 : C8_4b) (h82 : L8_2_similarity_actual)
    (hc : FieldCompanionExtension) (hm : ExactMarksOrientation) {x : SpatialData Ω} {T : ℕ → ℝ} (hT : ∀ n, 0 < T n)
    (hx : IsEarlySpatialExtraction x T) : ∀ᵐ ω ∂x.law,
      TendstoUniformly (fun j => x.coordinate ω j) (S16.prescribedNormalization (x.marks ω)) atTop := by
  have hP := P589.SpatialProfilesMeasurable_of P535.VariationalMeasurability_repaired_of
  obtain ⟨Ω', m, y, hy, hl, -, e⟩ := P534.repaired_null ((hP Ω x T hx).2.1.prodMk (hP Ω x T hx).2.2) hx.2.2.2.1.2
  have hTp : (sizeUnits T x.index).Positive := fun _ _ => ⟨hT _, one_pos⟩
  have hy' : IsSurface (.unit x.index) y := hy
  -- random size, on the sizes of y
  obtain ⟨Ω₁, m₁, -, z, s, hs, hz, hsc⟩ := hfam (fun _ => y.primary.scale) (fun _ => sizeUnits T x.index)
    fun _ => ⟨(scale_spec hy).1, (scale_spec hy).2, hTp⟩
  obtain ⟨hz1, hzT, hzl, -, -⟩ := hz 0
  have hset : P542.Settled y.primary :=
    P548.settled_of (P1513.Gap1_of t f) (P1514.Gap2_of t f) (Or.inr ⟨_, hy.1⟩) hy.2.1
  have hy2 : IsSurface (.unit (x.index ∘ s)) (y.restrict s) := P542.surface_restrict (κ := .unit x.index) hy hset hs
  have hyl2 := P542.surfaceLimits_restrict hl hs
  have h1 := round_transfer h27 (P589.FieldInputMeasurable_of hc) hz1 hy2 hzT (fun _ => rfl) hzl hyl2 (hsc 0).1
    (free_round h84 h82 hc hz1 (hsc 0).2 hzT (fun _ => rfl) hzl)
  have h2 : ∀ᵐ ω ∂y.primary.law, surfaceProfiles .marks y (sizeUnits T x.index) ω ∈ Fine := by
    filter_upwards [h1, (hl .marks).2.2.2] with ω h3 h4
    have h5 := (round_iff (y.restrict s) ((sizeUnits T x.index).restrict s) (fun _ => rfl) ω).1 h3
    rw [P1600.surfaceProfiles_restrict h4 hs] at h5
    exact ⟨h5, fun q => (h4 0 q).2⟩
  filter_upwards [fine_of_companion hy hl (hP Ω x T hx).2.1 (hP Ω x T hx).2.2 e h2, hm Ω x T hx] with ω h3 ⟨h4, h5, h6⟩
  obtain ⟨h7, h8⟩ := fine_iff x T ω h3
  exact converge_of_round h4 h5 (fun n => (h6 n).2) (fun n => (h6 n).1) h7 h8

end CriticalFK.P556
#print axioms CriticalFK.P556.exact_converge
