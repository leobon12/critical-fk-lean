import CriticalFK.P705Law
import CriticalFK.P705Values
import CriticalFK.P705Sides
import CriticalFK.P192Cutoffs
import CriticalFK.P704Core
import CriticalFK.P514

/-! P705: `I01.OrdinarySurfaceCompanion` from the pieces (R), (D), (S), (T) of `P705Defs`, `SurfaceFamilyExists` and
`P8_5_surface`. An ordinary map is a free map conditioned on the event that the central loop separates the marks 0 and 2. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P705
open I01

local instance : PolishSpace ST3.Loop := ST3.loop_polish
local instance : PolishSpace ST3.LoopCollection := ST3.collection_polish

/-- The ordinary law is the free law on the event of opposite ends, normalized. -/
theorem ordinaryLaw_conditioned (P : ℝ) (h : IsProbabilityMeasure (pairLaw P)) :
    ∃ c : ℝ≥0∞, ordinaryLaw P = c • (pairLaw P).restrict {z | OppositeEnds z} := by
  have hG := P514.oppositeEnds_measurableSet
  set m := ∫⁻ z, palmWeight P z ∂palmSource with hm
  have h1 : m⁻¹ * m = 1 := by
    have := h.measure_univ
    rwa [pairLaw, S15.weightedPrototype, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul] at this
  have hw : ordinaryWeight P = {z | OppositeEnds z}.indicator (palmWeight P) := by
    funext z
    by_cases hz : OppositeEnds z <;> simp [ordinaryWeight, indicator, hz]
  refine ⟨(∫⁻ z, ordinaryWeight P z ∂palmSource)⁻¹ * m, ?_⟩
  rw [ordinaryLaw, pairLaw, S15.weightedPrototype, S15.weightedPrototype, ← hm, Measure.restrict_smul, smul_smul,
    mul_assoc, mul_comm m, h1, mul_one, restrict_withDensity hG, hw, withDensity_indicator hG]

theorem perimeter_tendsto {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (hx : StrictMono x.index) (i : ℤ) :
    Tendsto (x.perimeter i) atTop atTop := by
  refine (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp ?_
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [hx.tendsto_atTop.eventually_ge_atTop (N + i.toNat)] with j hj
  have := Int.self_le_toNat i
  omega

theorem weight_pos (ξ : ℝ) (i : ℤ) : 0 < S18.weight ξ i := Real.rpow_pos_of_pos two_pos _

theorem units_positive {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (hx : ∀ j, 0 < x.unit j) (ξ : ℝ) (i : ℤ)
    (r : ℕ → ℕ) : (ordinaryUnits x ξ i r).Positive :=
  fun _ j => ⟨mul_pos (hx _) (weight_pos ξ i), one_pos⟩

section Free
variable {Ω : Type} [MeasurableSpace Ω]

theorem free_law {y : RawSurfaceData Ω} (hy : IsSurface .free y) :
    IsProbabilityMeasure y.primary.law ∧ Measurable y.sphere ∧ Measurable y.height ∧
      y.primary.law.map (fun ω => (y.sphere ω,y.height ω)) ≪ pairContinuumClass ∧
      ∀ j, Measurable (y.primary.finite j) ∧ y.primary.law.map (y.primary.finite j) = pairLaw (y.primary.scale j) :=
  ⟨(P589.surface_core .free y hy).1, hy.1.2.1, hy.1.2.2.1, hy.1.2.2.2.1,
    fun j => (hy.1.1.1.2.1 j).2⟩

/-- Almost sure statements on the marked sphere hold for the sphere of a free surface. -/
theorem free_ae {y : RawSurfaceData Ω} (hy : IsSurface .free y) {p : S09.SphereMarked → Prop}
    (hp : ∀ᵐ z ∂S09.sphereMarkedLaw, z.2.2 = false → p z) : ∀ᵐ ω ∂y.primary.law, p (y.sphere ω) := by
  obtain ⟨-, h1, h2, h3, -⟩ := free_law hy
  have hf : MeasurableSet {z : S09.SphereMarked | z.2.2 = false} :=
    measurable_snd.snd (measurableSet_singleton false)
  have h4 : ∀ᵐ v ∂pairContinuumClass, p v.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_iff' hf).2 hp)
  exact ae_of_ae_map (h1.prodMk h2).aemeasurable (h3.ae_le h4)

end Free

theorem ordinaryEnds_null (hn : EndsSplit) :
    NullMeasurableSet {z | OrdinaryEnds z} S09.sphereMarkedLaw ∧
      ∀ᵐ z ∂S09.sphereMarkedLaw, OrdinaryEnds z → Splits (gaugeLoop .marks z) := by
  have hm : MeasurableSet {z : S09.SphereMarked | z.2.2 = false ∧ Splits (gaugeLoop .marks z)} :=
    (measurable_snd.snd (measurableSet_singleton false)).inter
      ((P704.gaugeLoop_measurable .marks) splits_measurable)
  refine ⟨hm.nullMeasurableSet.congr ?_, ?_⟩
  · filter_upwards [hn] with z hz
    refine propext ⟨fun h => (hz h.1).2 h.2, fun h => ⟨h.1, (hz h.1).1 h⟩⟩
  · filter_upwards [hn] with z hz h
    exact (hz h.1).1 h

/-- One extraction and one surface with the same perimeters and units. -/
theorem companion_single (hR : ReadingLimits) (hD : DistinctAreas) (hn : EndsSplit) (hs : SidesLimit)
    (hb : BlueLimit) (hT : StateFromArea) (h8 : I01.P8_5_surface) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {y : RawSurfaceData Ω'} (hy : IsSurface .free y)
    (hsh : IsSharedInput (inputLaw y)) {ξ : ℝ} {i : ℤ} {r : ℕ → ℕ} (hr : StrictMono r) (hsc : y.primary.scale = x.perimeter i ∘ r)
    (hl : HasSurfaceLimits y (ordinaryUnits x ξ i r)) :
    let H := {ω | Splits (gaugeLoop .marks (y.sphere ω))}
    y.primary.law H ≠ 0 ∧
    x.law.map (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =
      (y.primary.law.map (fun ω => (markedTarget (y.sphere ω) (y.height ω),
        surfacePassage .marks y (ordinaryUnits x ξ i r) ω))).withDensity
          (fun v => {L | Splits L}.indicator (fun _ => (y.primary.law H)⁻¹) v.1.2.1.1) := by
  intro H
  obtain ⟨hy1, hy2, hy3, -, hy5⟩ := free_law hy
  obtain ⟨-, hx1, hx2, hx3, hx4, hx5, -, hx7, -, -, hx10⟩ := id hx
  obtain ⟨read, hrm, hrx, hry⟩ := hR
  obtain ⟨ρ, hρ, hρs⟩ := hT
  obtain ⟨B, hBm, hBx, hBy⟩ := hb
  obtain ⟨hEn, hEs⟩ := ordinaryEnds_null hn
  have hSm : MeasurableSet {L : ST3.Loop | Splits L} := splits_measurable
  have hgl := P704.gaugeLoop_measurable .marks
  have hHm : MeasurableSet H := hgl.comp hy2 hSm
  have hup {p : S09.SphereSample → Prop} (hp : ∀ᵐ s ∂S09.sphereSamplingLaw, p s) :
      ∀ᵐ z ∂S09.sphereMarkedLaw, p z.1 := P192.marked_of_sample hp
  -- the ordinary limit lies in the class of the free one, on the event of separated ends
  have hxae {p : S09.SphereMarked → Prop} (hp : ∀ᵐ z ∂S09.sphereMarkedLaw, p z) :
      ∀ᵐ ω ∂x.law, p (x.limit ω) := by
    have h4 : ∀ᵐ v ∂ordinaryContinuumClass, p v.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae hp)
    exact ae_of_ae_map (hx3.prodMk hx4).aemeasurable (hx5.ae_le h4)
  have hxS : ∀ᵐ ω ∂x.law, Splits (gaugeLoop .marks (x.limit ω)) := by
    have h4 : ∀ᵐ v ∂ordinaryContinuumClass, Splits (gaugeLoop .marks v.1) := by
      have h5 : ∀ᵐ z ∂S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z}, Splits (gaugeLoop .marks z) := by
        filter_upwards [ae_restrict_of_ae hEs, ae_restrict_mem₀ hEn] with z h1 h2
        exact h1 h2
      exact Measure.quasiMeasurePreserving_fst.ae h5
    exact ae_of_ae_map (hx3.prodMk hx4).aemeasurable (hx5.ae_le h4)
  have hpos : y.primary.law H ≠ 0 := by
    intro h0
    have hB : MeasurableSet {v : S09.SphereMarked × ℝ | Splits (gaugeLoop .marks v.1)} :=
      (hgl.comp measurable_fst) hSm
    have h1 : pairContinuumClass {v | Splits (gaugeLoop .marks v.1)} = 0 := by
      apply hy.1.2.2.2.2.1
      rw [Measure.map_apply (hy2.prodMk hy3) hB]
      exact h0
    have hsf := P192.marked_sfinite
    have h2 : ordinaryContinuumClass ≪ pairContinuumClass :=
      (Measure.restrict_mono (fun z hz => hz.1) le_rfl).absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl
    have h3 := hx5 (h2 h1)
    rw [Measure.map_apply (hx3.prodMk hx4) hB] at h3
    have h4 : ∀ᵐ ω ∂x.law, False := by
      filter_upwards [hxS, measure_eq_zero_iff_ae_notMem.1 h3] with ω h5 h6
      exact h6 h5
    exact h4.exists.choose_spec
  refine ⟨hpos, ?_⟩
  -- convergence of the readings
  let t : ℕ → ℝ := fun j => x.unit (r j) * S18.weight ξ i
  let rd : ℕ → PalmSample → (Reading × (ℕ → ℕ → ℝ≥0∞)) × Bool :=
    fun j z => ((read (y.primary.scale j) z,fun q k => palmValue (t j) z q k),decide (z ∈ B))
  let X : Ω → (Reading × (ℕ → ℕ → ℝ≥0∞)) × Bool := fun ω => ((limitReading (x.limit ω) (x.height ω),
    fun q k => liminf (fun j => palmValue (t j) (x.finite i (r j) ω) q k) atTop),decide (markBlue (x.limit ω)))
  let Y : Ω' → (Reading × (ℕ → ℕ → ℝ≥0∞)) × Bool := fun ω => ((limitReading (y.sphere ω) (y.height ω),
    fun q k => liminf (fun j => palmValue (t j) (y.primary.finite j ω) q k) atTop),decide (markBlue (y.sphere ω)))
  have hBd : Measurable fun z : PalmSample => decide (z ∈ B) := by
    refine measurable_to_bool ?_
    convert hBm using 1
    ext z; simp
  have hrd (j : ℕ) : Measurable (rd j) :=
    ((hrm _).prodMk (Measurable.of_eval fun q => Measurable.of_eval fun k => palmValue_measurable _ q k)).prodMk hBd
  have hbit {l : ℕ → Prop} {b : Prop} (h : ∀ᶠ j in atTop, (l j ↔ b)) :
      Tendsto (fun j => decide (l j)) atTop (𝓝 (decide b)) :=
    tendsto_const_nhds.congr' (h.mono fun j hj => by simp [hj])
  have hXv : ∀ᵐ ω ∂x.law, ∀ q k, Tendsto (fun j => palmValue (x.unit j * S18.weight ξ i) (x.finite i j ω) q k)
      atTop (𝓝 (liminf (fun j => palmValue (x.unit j * S18.weight ξ i) (x.finite i j ω) q k) atTop)) := by
    filter_upwards [hx10 ξ] with ω h q k
    exact h i q k
  have hXv' : ∀ᵐ ω ∂x.law, ∀ q k, (X ω).1.2 q k =
      liminf (fun j => palmValue (x.unit j * S18.weight ξ i) (x.finite i j ω) q k) atTop := by
    filter_upwards [hXv] with ω h q k
    exact ((h q k).comp hr.tendsto_atTop).liminf_eq
  have hXl : ∀ᵐ ω ∂x.law, Tendsto (fun j => rd j (x.finite i (r j) ω)) atTop (𝓝 (X ω)) := by
    filter_upwards [hrx Ω x hx i, hxae (hup hD), hXv, hXv', hBx Ω x hx i] with ω h1 h2 h3 h4 h5
    refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_) (hbit (hr.tendsto_atTop.eventually h5))
    rotate_left
    · refine tendsto_pi_nhds.2 fun q => tendsto_pi_nhds.2 fun k => ?_
      change Tendsto _ _ (𝓝 ((X ω).1.2 q k))
      rw [h4 q k]
      exact (h3 q k).comp hr.tendsto_atTop
    · simpa only [hsc, Function.comp_def] using (h1 h2).comp hr.tendsto_atTop
  have hYv : ∀ᵐ ω ∂y.primary.law, ∀ q k, Tendsto (fun j => palmValue (t j) (y.primary.finite j ω) q k) atTop
      (𝓝 ((Y ω).1.2 q k)) := by
    filter_upwards [(hl .finite).2.2.1 (by decide)] with ω h q k
    obtain ⟨v, hv⟩ := h
    have h1 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv 0) q) k
    have h2 : Tendsto (fun j => palmValue (t j) (y.primary.finite j ω) q k) atTop (𝓝 (v 0 q k).1) :=
      ((continuous_fst.tendsto _).comp h1).congr fun j => surface_value y (ordinaryUnits x ξ i r) ω 0 j q k
    change Tendsto _ _ (𝓝 (liminf _ _))
    rwa [h2.liminf_eq]
  have hpT : (ordinaryUnits x ξ i r).Positive := units_positive x hx2 ξ i r
  obtain ⟨h81, h82⟩ := h8 .free Ω' y _ hy hsh hpT hl
  have hYl : ∀ᵐ ω ∂y.primary.law, Tendsto (fun j => rd j (y.primary.finite j ω)) atTop (𝓝 (Y ω)) := by
    filter_upwards [hry Ω' y hy, h82 ⟨0, fun _ => rfl⟩, hYv, hBy Ω' y hy] with ω h1 h2 h3 h4
    exact (Tendsto.prodMk_nhds (h1 h2.1) (tendsto_pi_nhds.2 fun q => tendsto_pi_nhds.2 fun k => h3 q k)).prodMk_nhds (hbit h4)
  have hside : ∀ᵐ ω ∂y.primary.law, ∀ᶠ j in atTop, (y.primary.finite j ω ∈ {z | OppositeEnds z} ↔ ω ∈ H) := by
    filter_upwards [hs Ω' y hy, free_ae hy hn] with ω h1 h2
    exact h1.mono fun j hj => hj.trans h2
  have hlaw : ∀ j, ∃ c : ℝ≥0∞, x.law.map (x.finite i (r j)) =
      c • (y.primary.law.map (y.primary.finite j)).restrict {z | OppositeEnds z} := by
    intro j
    rw [(hx7 i (r j)).2, (hy5 j).2, hsc]
    refine ordinaryLaw_conditioned _ ?_
    have h1 := (hy5 j).2
    rw [hsc] at h1
    exact h1 ▸ (Measure.isProbabilityMeasure_map_iff (hy5 j).1.aemeasurable).2 inferInstance
  choose c hc using hlaw
  obtain ⟨hmX, hmY, hE⟩ := conditioned_limit (fun j => (hx7 i (r j)).1) (fun j => (hy5 j).1)
    P514.oppositeEnds_measurableSet hc hrd hXl hYl hside hpos
  -- from the reading to the target
  let g : (Reading × (ℕ → ℕ → ℝ≥0∞)) × Bool → MarkedTarget × PassageProfiles := fun v =>
    (((ρ v.1.1.1.1,v.1.1.1.2),((v.1.1.2.1,v.2),v.1.1.2.2)),limitProfiles v.1.2)
  have hg : Measurable g :=
    (((hρ.comp measurable_fst.fst.fst.fst).prodMk measurable_fst.fst.fst.snd).prodMk
      ((measurable_fst.fst.snd.fst.prodMk measurable_snd).prodMk measurable_fst.fst.snd.snd)).prodMk
      (limitProfiles_measurable.comp measurable_fst.snd)
  have hXg : (fun ω => (markedTarget (x.limit ω) (x.height ω),ordinaryProfiles x ξ i ω)) =ᵐ[x.law] g ∘ X := by
    filter_upwards [hxae (hup hρs), hXv, hXv'] with ω h1 h2 h3
    refine Prod.ext (Prod.ext (Prod.ext h1.symm rfl) rfl) (Prod.ext ?_ ?_) <;> funext q
    · exact iSup_congr fun k => (h3 q k).symm
    · exact iSup_congr fun k => ((h2 q k).limsup_eq).trans (h3 q k).symm
  have hYg : (fun ω => (markedTarget (y.sphere ω) (y.height ω),
      surfacePassage .marks y (ordinaryUnits x ξ i r) ω)) =ᵐ[y.primary.law] g ∘ Y := by
    filter_upwards [free_ae hy ((hup hρs).mono fun z h _ => h), h81, hYv] with ω h1 h2 h3
    refine Prod.ext (Prod.ext (Prod.ext h1.symm rfl) rfl) ?_
    change surfacePassage .marks y _ ω = _
    unfold surfacePassage
    rw [← h2]
    refine Prod.ext ?_ ?_ <;> funext q
    · exact (congrArg Prod.fst (surface_profile y (ordinaryUnits x ξ i r) ω 0 q)).trans
        (iSup_congr fun k => (h3 q k).liminf_eq)
    · exact (congrArg Prod.snd (surface_profile y (ordinaryUnits x ξ i r) ω 0 q)).trans
        (iSup_congr fun k => (h3 q k).limsup_eq)
  let V := fun ω => (markedTarget (y.sphere ω) (y.height ω),surfacePassage .marks y (ordinaryUnits x ξ i r) ω)
  have hV : AEMeasurable V y.primary.law := (hg.comp_aemeasurable hmY).congr hYg.symm
  let A : Set (MarkedTarget × PassageProfiles) := {v | Splits v.1.2.1.1}
  have hA : MeasurableSet A := measurable_fst.snd.fst.fst hSm
  have hd : (fun v : MarkedTarget × PassageProfiles =>
      {L | Splits L}.indicator (fun _ => (y.primary.law H)⁻¹) v.1.2.1.1) =
        A.indicator (fun _ => (y.primary.law H)⁻¹) := by
    funext v
    by_cases h : Splits v.1.2.1.1 <;> simp [A, indicator, h]
  rw [Measure.map_congr hXg, ← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hmX, hE, Measure.map_smul,
    AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hmY.restrict, hd, withDensity_indicator hA, withDensity_const,
    Measure.restrict_map_of_aemeasurable hV hA, Measure.map_congr (ae_restrict_of_ae hYg)]
  · rfl
  · exact hg.aemeasurable

theorem OrdinarySurfaceCompanion_of_pieces (hR : ReadingLimits) (hD : DistinctAreas) (hn : EndsSplit) (hs : SidesLimit)
    (hb : BlueLimit) (hT : StateFromArea) (hf : I01.SurfaceFamilyExists) (h8 : I01.P8_5_surface) : I01.OrdinarySurfaceCompanion := by
  intro Ω _ x ξ i hx
  obtain ⟨Ω', _, -, y, r, hr, hy, hsc⟩ := hf (fun e => (x e).perimeter (i e)) (fun e => ordinaryUnits (x e) ξ (i e) id)
    fun e => ⟨fun _ => pow_pos two_pos _, perimeter_tendsto _ (hx e).1 _, units_positive _ (hx e).2.2.1 _ _ _⟩
  have hsph (e : ℕ) : ∀ᵐ ω ∂(y 0).primary.law, (y e).sphere ω = (y 0).sphere ω := by
    filter_upwards [(hy e).2.2.2.2] with ω h
    exact congrArg (fun v : SurfaceInput => v.2.1.1) h
  let H := fun e => {ω | Splits (gaugeLoop .marks ((y e).sphere ω))}
  have hH (e : ℕ) : (y e).primary.law (H e) = (y 0).primary.law (H 0) := by
    rw [(hy e).2.2.2.1]
    refine measure_congr ?_
    filter_upwards [hsph e] with ω h
    exact congrArg (fun s => Splits (gaugeLoop .marks s)) h
  refine ⟨Ω', _, y, r, fun v => {L | Splits L}.indicator (fun _ => ((y 0).primary.law (H 0))⁻¹) v.2.1.1, hr, hy,
    (measurable_const.indicator splits_measurable).comp measurable_snd.fst.fst, fun e => ⟨(hsc e).1, (hsc e).2, ?_⟩⟩
  have h := (companion_single hR hD hn hs hb hT h8 (hx e) (hy e).1 (hsc e).2 hr (hsc e).1 (hy e).2.2.1).2
  rw [← hH e]
  exact h

end CriticalFK.P705
