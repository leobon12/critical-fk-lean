import CriticalFK.P1069Ambient
import CriticalFK.P1069Mean
import IGBlueprint.Lib.N22_1PlaneExteriorGlue
import IGBlueprint.Lib.N22_1PlaneLocal
import IGBlueprint.Lib.N22_1CutCore

/-! P1069: one conditional law of the whole field, given the field near a compact set `K`, serves the unpinned
field and the field of every simple loop in `K` with constant boundary values. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl restrictDist restrictDist_apply IsZBGFFExtOn measurable_restrictDist)
namespace CriticalFK.P1069
open S10 Lib.N22_1

theorem locConst_wallMean {W : Wall} (hW : W.Valid) (x y : ℝ) : LocConst (pt ⁻¹' W.loop.trace) (wallMean W x y) := by
  intro z hz
  have hzO : z ∈ (offWall W : Set ℂ) := hz
  rw [side_union hW] at hzO
  have key : ∀ s, z ∈ points (sideWindow W s) → wallMean W x y =ᶠ[𝓝 z] fun _ => wallMean W x y z := fun s hs => by
    filter_upwards [(sideWindow W s).isOpen.mem_nhds hs] with u hu
    rw [wallMean_side hW x y s hu, wallMean_side hW x y s hs]
  exact hzO.elim (key .left) (key .right)

theorem trace_compact {W : Wall} {K : Set ℂ} (hK : IsCompact K) (hWK : W.loop.trace ⊆ pt '' K) :
    pt ⁻¹' W.loop.trace ⊆ K ∧ IsCompact (pt ⁻¹' W.loop.trace) := by
  have h1 : pt ⁻¹' W.loop.trace ⊆ K := fun z hz => by
    obtain ⟨u, hu, he⟩ := hWK hz
    exact OnePoint.coe_injective he ▸ hu
  exact ⟨h1, hK.of_isClosed_subset ((P209.isClosed_trace W.loop).preimage OnePoint.continuous_coe) h1⟩

theorem pole_off {W : Wall} {K : Set ℂ} (hWK : W.loop.trace ⊆ pt '' K) : pole ∉ W.loop.trace := fun h => by
  obtain ⟨u, -, he⟩ := hWK h
  exact OnePoint.coe_ne_infty u he

theorem closure_collar {K : Set ℂ} {a d : ℝ} (hK : IsCompact K) :
    IsCompact (closure (points (collarWindow K a d))) ∧
      Disjoint (closure (points (collarWindow K a d))) (thickening a K) := by
  have h1 : points (collarWindow K a d) ⊆ cthickening d K := fun z hz => thickening_subset_cthickening _ _ hz.1
  refine ⟨hK.cthickening.of_isClosed_subset isClosed_closure (closure_minimal h1 isClosed_cthickening), ?_⟩
  exact Disjoint.closure_left (disjoint_left.2 fun z hz h => hz.2 (thickening_subset_cthickening _ _ h))
    isOpen_thickening

/-- Off the loop, the law is absolutely continuous on the collar. -/
theorem collar_ac {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField}
    (hh : IsWholePlaneGFF h P) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {a d : ℝ} (ha : 0 < a) (had : a < d)
    {W : Wall} (hW : W.Valid) (hWK : W.loop.trace ⊆ pt '' K) (x y : ℝ) {ν : Measure PlaneField}
    [IsProbabilityMeasure ν] (hν : IsZBGFFExtOn (offWall W) ⊤ id ν) :
    (ν.map fun T => T + wallShift W x y).map (restrictDist (collarWindow K a d)) ≪
      ((P.prod volume).map (Lib.N25_2.model 1 h)).map (restrictDist (collarWindow K a d)) := by
  set Y := collarWindow K a d with hY
  set D := offWall W with hDd
  have hD : ZBAdmissible D := offWall_adm hW (pole_off hWK)
  obtain ⟨hwK, -⟩ := trace_compact hK hWK
  obtain ⟨hYc, hYd⟩ := closure_collar (a := a) (d := d) hK
  have hYD : closure (points Y) ⊆ points D := fun z hz hzw =>
    disjoint_left.1 hYd hz (self_subset_thickening ha K (hwK hzw))
  obtain ⟨ρ, hρ⟩ := hYc.isBounded.subset_ball (0 : ℂ)
  let V : Window := D ⊓ ⟨ball 0 ρ, isOpen_ball⟩
  have hYV : closure (points Y) ⊆ points V := fun z hz => ⟨hYD hz, hρ hz⟩
  have hYne : (points Y).Nonempty := collarWindow_nonempty hK hKne ha had
  have hVne : (points V).Nonempty := hYne.mono (subset_closure.trans hYV)
  have hVb : Bornology.IsBounded (points V) := isBounded_ball.subset fun z hz => hz.2
  have hm : Harmonic (points D) (wallMean W x y) :=
    (locConst_wallMean hW x y).harmonic fun z hz => ⟨hz, EventuallyEq.rfl⟩
  have h1 := Lib.N25_2.proper_equiv_ref (V := Y) hD hm (inf_le_left : V ≤ D) hYc hYV hVne
  have h2 := unpinned_local_equiv hVb hVne ⟨hYc, hYV⟩ hh
  have hYD' : Y ≤ D := subset_closure.trans hYD
  have e : (ν.map fun T => T + wallShift W x y).map (restrictDist Y) =
      (gffLaw D (wallMean W x y)).map (restrictField Y) := by
    have h3 : ν.map (restrictDist D) = gffLaw D fun _ => 0 :=
      Lib.N25_2.map_eq_gffLaw_zero hD (hν.isZeroBoundaryGFF_restrictDist le_top)
    rw [P203.gffLaw_eq_map_zero hD (locInt_wallMean W x y _), ← h3,
      Measure.map_map (Lib.N25_2.measurable_add_fld _) (measurable_restrictDist D),
      Measure.map_map (Lib.N2_3R.measurable_restrictField hYD')
        ((Lib.N25_2.measurable_add_fld _).comp (measurable_restrictDist D)),
      Measure.map_map (measurable_restrictDist Y) (Lib.N25_2.measurable_add_fld _)]
    congr 1
    funext T
    refine Lib.N25_2.fld_ext fun φ => ?_
    show restrictDist Y (T + wallShift W x y) φ =
      restrictField Y (restrictDist D T + regular D (wallMean W x y)) φ
    rw [Lib.N25_2.restrictField_eq hYD', restrictDist_apply, restrictDist_apply]
    show T _ + wallShift W x y _ = restrictDist D T _ + regular D (wallMean W x y) _
    rw [wallShift_apply, Lib.N25_2.regular_apply (locInt_wallMean W x y _), restrictDist_apply, coe_testIncl le_top,
      coe_testIncl hYD']
    congr 2
    refine TestFunction.ext fun z => ?_
    rw [coe_testIncl le_top, coe_testIncl le_top, coe_testIncl hYD']
  have hYV' : Y ≤ V := subset_closure.trans hYV
  have e2 : (restrictField Y : Fld V → Fld Y) = restrictDist Y := funext fun T => Lib.N25_2.restrictField_eq hYV' T
  rw [e]
  refine h1.1.trans ?_
  show (gffLaw V fun _ => 0).map (restrictField Y) ≪ _
  rw [e2]
  exact h2.2

/-- The window near `K`. -/
def near (K : Set ℂ) (d : ℝ) : Window := ⟨thickening d K, isOpen_thickening⟩

/-- **One kernel for all loops in `K`.** -/
theorem exists_glue {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → PlaneField}
    (hh : IsNormalizedWPGFF h P) {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) {d : ℝ} (hd : 0 < d) :
    ∃ κ : Kernel (Fld (near K d)) PlaneField, IsMarkovKernel κ ∧
      Given ((P.prod volume).map (Lib.N25_2.model 1 h)) (restrictDist (near K d)) id κ ∧
      ∀ W : Wall, W.Valid → W.loop.trace ⊆ pt '' K → ∀ (x y : ℝ) (ν : Measure PlaneField), IsProbabilityMeasure ν →
        IsZBGFFExtOn (offWall W) ⊤ id ν →
          Given (ν.map fun T => T + wallShift W x y) (restrictDist (near K d)) id κ := by
  obtain ⟨a, ha, had⟩ : ∃ a, 0 < a ∧ a < d := ⟨d / 2, by linarith, by linarith⟩
  obtain ⟨J⟩ := exists_seam_collar_data hK hKne ha had
  let E : Window := ⟨(cthickening a K)ᶜ, isClosed_cthickening.isOpen_compl⟩
  have hYne := collarWindow_nonempty hK hKne ha had
  have : SigmaFinite (((P.prod volume).map (Lib.N25_2.model 1 h)).map (restrictDist (collarWindow K a d))) :=
    sigmaFinite_local_unpinned hh.1.measurable hYne
  have : StandardBorelSpace (Fld E) := standardBorelSpace_distOn _
  have : Nonempty (Fld E) := ⟨0⟩
  obtain ⟨L, hLm, hL⟩ := exists_sigmaFinite_given (P := (P.prod volume).map (Lib.N25_2.model 1 h))
    (measurable_restrictDist (collarWindow K a d)) (measurable_restrictDist E)
  let H : points (⊤ : Window) ∩ tsupport J.ψ ⊆ points (near K d) := inter_subset_right.trans (J.ψside.trans J.Binner)
  let H' : points (⊤ : Window) ∩ tsupport (fun z => 1 - J.ψ z) ⊆ points E := inter_subset_right.trans J.ψcomplement
  let κ : Kernel (Fld (near K d)) PlaneField :=
    (Kernel.id ×ₖ L.comap (restrictDist (collarWindow K a d) : Fld (near K d) → Fld (collarWindow K a d))
      (measurable_restrictDist _)).map (glue_field J.ψsmooth H H')
  have key : ∀ W : Wall, W.Valid → W.loop.trace ⊆ pt '' K → ∀ (x y : ℝ) (ν : Measure PlaneField),
      IsProbabilityMeasure ν → IsZBGFFExtOn (offWall W) ⊤ id ν → IsMarkovKernel κ ∧
        Given ((P.prod volume).map (Lib.N25_2.model 1 h)) (restrictDist (near K d)) id κ ∧
        Given (ν.map fun T => T + wallShift W x y) (restrictDist (near K d)) id κ := by
    intro W hW hWK x y ν hν1 hν
    obtain ⟨hwK, hwc⟩ := trace_compact hK hWK
    obtain ⟨f, hf, hfD, hfE, hfB, hfm⟩ := exists_smooth_mean hwc (locConst_wallMean hW x y) (abs_wallMean W x y) ha
    have hCD : J.C ≤ offWall W := fun z hz hzw =>
      disjoint_left.1 J.Couter (self_subset_thickening ha K (hwK hzw)) hz
    have hYD : collarWindow K a d ≤ offWall W := fun z hz hzw =>
      hz.2 (self_subset_cthickening K (hwK hzw))
    have hM : Represents (wallShift W x y) (cthickening a K)ᶜ f := fun φ hφ => by
      rw [wallShift_apply]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      show wallMean W x y z * φ z = f z * φ z
      by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
      · rw [(hfm z fun h => hφ hz (thickening_subset_cthickening _ _ (thickening_subset_of_subset a hwK h))).self_of_nhds]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    have hH : Harmonic (points J.C) f := (locConst_wallMean hW x y).harmonic fun z hz =>
      ⟨fun hzw => hCD hz hzw, hfm z fun h => disjoint_left.1 J.Couter (thickening_subset_of_subset a hwK h) hz⟩
    have h1 := plane_exterior_glue hh hK hKne ha had J (offWall_adm hW (pole_off hWK)) (hYne.mono hYD) hCD hYD hM hf hfD
      hfE (add_nonneg (abs_nonneg x) (abs_nonneg y)) hfB hH hν (collar_ac hh.1 hK hKne ha had hW hWK x y hν) L hL
    exact ⟨h1.1, h1.2.1, h1.2.2.1⟩
  by_cases hex : ∃ W : Wall, W.Valid ∧ W.loop.trace ⊆ pt '' K
  · obtain ⟨W, hW, hWK⟩ := hex
    obtain ⟨ν, hν1, hν, -⟩ := exists_plane_ambient_zb_law (offWall_adm hW (pole_off hWK))
    have h1 := key W hW hWK 0 0 ν hν1 hν
    exact ⟨κ, h1.1, h1.2.1, fun V hV hVK x y ν' hν1' hν' => (key V hV hVK x y ν' hν1' hν').2.2⟩
  · have : SigmaFinite (((P.prod volume).map (Lib.N25_2.model 1 h)).map (restrictDist (near K d))) :=
      sigmaFinite_local_unpinned hh.1.measurable (hKne.mono (self_subset_thickening hd K))
    have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
    have : Nonempty PlaneField := ⟨0⟩
    obtain ⟨κ', hκ', h1⟩ := exists_sigmaFinite_given (P := (P.prod volume).map (Lib.N25_2.model 1 h))
      (measurable_restrictDist (near K d)) measurable_id
    exact ⟨κ', hκ', h1, fun W hW hWK => absurd ⟨W, hW, hWK⟩ hex⟩

#print axioms exists_glue
end CriticalFK.P1069
