import CriticalFK.P1205Means
import CriticalFK.P1139Surround
import CriticalFK.P1085FiniteWindows

/-! P1205: a fresh sphere record gives the root law at the pole. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1205
open S10 P38 P203 P1065 P1167

/-- The shells of walls by diameter. -/
def shell : ℕ → Set S10.Wall := disjointed P1085.largeWalls

theorem measurableSet_shell (m : ℕ) : MeasurableSet (shell m) :=
  MeasurableSet.disjointed P1085.measurableSet_largeWalls m

/-- The walls outside the bounded side have a countable code. -/
theorem exists_outer : ∃ (ℬ : MeasurableSpace PalmSample) (ν : PalmSample → Measure S10.Wall),
    @MeasurableSpace.CountablyGenerated PalmSample ℬ ∧
    (∀ χ, ℬ ≤ outRec χ) ∧ Measurable[ℬ] ν ∧
    ∀ x : PalmSample, ValidSystem false x.1.2 → ν x = outside x.2 (wallCounting x.1.2) := by
  let := P206.wall_standardBorel
  obtain ⟨ℬ, ν, h1, h2, h3, h4⟩ := exists_code
    (fun x : PalmSample => outside x.2 (wallCounting x.1.2)) measurableSet_shell
    (disjoint_disjointed P1085.largeWalls)
  refine ⟨ℬ, ν, h1, fun χ => h2 _ nu_out, h3, fun x hv => h4 x (fun m => ?_) ?_⟩
  · refine ((Measure.restrict_apply_le _ _).trans (measure_mono (disjointed_subset _ m))).trans_lt
      (P1085.wallCounting_large_finite hv m)
  · refine le_antisymm ((Measure.restrict_apply_le _ _).trans
      (P1139.wallCounting_zero fun W hW h => ?_).le) zero_le
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (P1207.diameter_pos (hv.1 W hW).1)
    refine h ?_
    rw [show (⋃ m, shell m) = ⋃ m, P1085.largeWalls m from iUnion_disjointed]
    exact mem_iUnion.2 ⟨m, hm.le⟩

/-- Everything demanded of one counted wall. -/
theorem core {x : PalmSample} {κ : ℕ → ℝ} (hP : PalmFacts x κ) (hW : x.2.Valid)
    (hp : pole ∉ x.2.loop.trace) {gb gc : PlaneField} {ν : Measure S10.Wall}
    (hν : ν = outside x.2 (wallCounting x.1.2))
    (hb : ∀ φ : PlaneTest, tsupport φ ⊆ points (inner x.2) → gb φ = innerDatum x.2 * mass φ)
    (hc : ∀ φ : PlaneTest, tsupport φ ⊆ points (inner x.2) → gc φ =
      ∫ z, childValue x.1.2 x.2 (innerSide x.2) κ (innerDatum x.2) z * φ z)
    {s : Side} (hs : innerSide x.2 = s) :
    ν = (wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s} ∧
      IsRealLift x.1.1 (sphereLift x) ∧
      (∀ c : ℝ, AngularTrace (sphereLift x) (sideChart x.2 s) c → c = x.2.datum s) ∧
      inner x.2 = sideWindow x.2 s ∧ P201.off (inner x.2) (lay x) = childWindow x.1.2 x.2 s ∧
      volume (points (sideWindow x.2 s) \ points (childWindow x.1.2 x.2 s)) = 0 ∧
      (∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 s X →
        κ n = x.2.datum s + 2 * heightGap ∨ κ n = x.2.datum s - 2 * heightGap) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow x.2 s) →
        gb φ = x.2.datum s * mass φ ∧
        gc φ = ∫ z, childValue x.1.2 x.2 s κ (x.2.datum s) z * φ z := by
  subst hs
  have he : inner x.2 = sideWindow x.2 (innerSide x.2) := P202.sw_eq hW _
  refine ⟨?_, sphereLift_real x, fun c hc => trace_datum hW hp hP.level hc, he,
    TopologicalSpace.Opens.ext hP.cells, ?_, hP.height, fun φ hφ => ?_⟩
  · rw [hν, outside, onSphere_inner hW]
  · rw [← he]; exact hP.null
  · rw [← he] at hφ
    exact ⟨hb φ hφ, hc φ hφ⟩

theorem measurableSet_region (s : Side) : MeasurableSet {W : S10.Wall | innerSide W = s} := by
  have h := P1084.measurableSet_pole_left
  cases s with
  | left =>
    convert h.compl using 1
    ext W
    by_cases hW : pole ∈ W.side .left <;> simp [innerSide, hW]
  | right =>
    convert h using 1
    ext W
    by_cases hW : pole ∈ W.side .left <;> simp [innerSide, hW]

/-- The character given a countably generated part of a record. -/
theorem palmRecord_of {X : Type} {ℬ ℰ : MeasurableSpace X} [mX : MeasurableSpace X]
    {M : Measure X} (hBE : ℬ ≤ ℰ) (hE : ℰ ≤ mX)
    (hB : @MeasurableSpace.CountablyGenerated X ℬ) {R : Set X}
    (hR : MeasurableSet[ℬ] R) {L g : X → PlaneField} (hL : Measurable L) (hg : Measurable[ℬ] g)
    {O : X → Window} (hO : Measurable[ℬ] O)
    (hOb : ∀ᵐ x ∂M, Bornology.IsBounded (points (O x))) {V Y a : PlaneTest → X → ℝ}
    (e : ∀ φ x, Y φ x + V φ x = L x φ) (hV : ∀ φ, Measurable (V φ))
    (hY : ∀ φ, Measurable[ℰ] (Y φ)) (ha : ∀ φ, Measurable[ℰ] (a φ))
    (hm : ∀ φ, ∀ᵐ x ∂M, g x φ = Y φ x + a φ x)
    (hc : ∀ E : Set X, MeasurableSet[ℰ] E → M E < ∞ → ∀ φ : PlaneTest,
      (∫ x in E, cis (V φ x) ∂M) =
        ∫ x in E, charGaussian (a φ x) (greenCov (points (O x)) φ φ) ∂M) :
    PalmRecord ℬ M R L g O where
  le := hBE.trans hE
  generated := hB
  lm := hL
  gm := hg
  om := hO
  region := hR
  cond E hEm _ hf φ := by
    have hv : Measurable[ℰ] fun x => greenCov (points (O x)) φ φ :=
      (@measurable_gv X ℬ O hO φ).mono hBE le_rfl
    have h := char_add hE (hV φ) (hY φ) (ha φ) hv (hOb.mono fun x hx => gv_nonneg_plane hx φ)
      (fun F hF hf => hc F hF hf φ) (hBE _ hEm) hf
    simp only [e] at h
    rw [h]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hm φ] with x hx
    rw [hx]

/-- **One side.** -/
theorem sideFresh (hF : S43.U6_1a) {χ : ℕ → Window → PlaneTest} (hχ : IsCut χ)
    {Q : Measure WallSample} (hg : SphereGeometry false Q) (hS : SphereFresh χ Q)
    {κ : PalmSample → ℕ → ℝ} (hκ : @Measurable PalmSample (ℕ → ℝ) Prod.instMeasurableSpace
      inferInstance κ) (hP : ∀ᵐ x ∂wallCampbell Q, PalmFacts x (κ x)) (s : Side) :
    SideFresh pole Q s := by
  let := P206.wall_standardBorel
  let : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have := window_cg
  have hG : ∀ᵐ x ∂wallCampbell Q, x.2.Valid ∧ pole ∉ x.2.loop.trace ∧ ValidSystem false x.1.2 := by
    refine (P208.ae_wallCampbell_iff Q _).2 ?_
    filter_upwards [hg.valid, hg.avoids_pole] with x h1 h2 W hW
    exact ⟨(h1.1 W hW).1, h2 W hW, h1⟩
  have hbd : ∀ᵐ x ∂wallCampbell Q, Bornology.IsBounded (points (inner x.2)) :=
    hG.mono fun x hx => (boundedDisk_inner hx.1 hx.2.1).2
  have hbd' : ∀ᵐ x ∂wallCampbell Q, Bornology.IsBounded (points (P201.off (inner x.2) (lay x))) :=
    hbd.mono fun x hx => hx.subset sdiff_subset
  obtain ⟨T, hT, hcov⟩ := hS.windows
  have hS1 := hS.first
  have hS2 := hS.layer
  have recB := outRec_le hχ
  have recC := layRec_le hF hχ
  have baseB (φ : PlaneTest) : Measurable[outRec χ] fun x : PalmSample =>
      innerDatum x.2 * ∫ z in points (inner x.2), φ z :=
    Measurable.mul (measurable_innerDatum.comp wall_out)
      (@measurable_areaInt PalmSample (outRec χ) _ inner_out φ)
  have baseC (φ : PlaneTest) : Measurable[layRec χ] fun x : PalmSample =>
      ∫ z, layerMean (inner x.2) (lay x) z * φ z :=
    @measurable_layerInt PalmSample (layRec χ) _ _ (inner_out.mono out_le_lay le_rfl) lay_lay φ
  have e (φ : PlaneTest) (x : PalmSample) :
      extPart χ φ x + inn χ (inner x.2) φ (sphereLift x) = sphereLift x φ := sub_add_cancel _ _
  have hinn (φ : PlaneTest) : Measurable fun x : PalmSample => inn χ (inner x.2) φ (sphereLift x) :=
    measurable_inn hχ (measurable_inner.comp measurable_snd) measurable_sphereLift φ
  obtain ⟨gB, hgB, hmB⟩ := exists_mean recB measurable_sphereLift inner_out hbd (meanB_out (χ := χ))
    (meanB_smul hS.lim) hT hcov fun E hE hf φ => by
      have h := char_add recB (hinn φ) (ext_out φ) (baseB φ)
        (@measurable_gv PalmSample (outRec χ) _ inner_out φ)
        (hbd.mono fun x hx => gv_nonneg_plane hx φ) (fun F hF hf => hS.first F hF hf φ) hE hf
      simp only [e] at h
      exact h
  obtain ⟨gC, hgC, hmC⟩ := exists_mean recC measurable_sphereLift offLay_lay hbd'
    (meanC_lay (χ := χ)) (meanC_smul hS.lim) (fun n => ⟨out_le_lay _ (hT n).1, (hT n).2⟩) hcov
    fun E hE hf φ => by
      have h := char_add recC (hinn φ) ((ext_out φ).mono out_le_lay le_rfl) (baseC φ)
        (@measurable_gv PalmSample (layRec χ) _ offLay_lay φ)
        (hbd'.mono fun x hx => gv_nonneg_plane hx φ) (fun F hF hf => hS.layer F hF hf φ) hE hf
      simp only [e] at h
      exact h
  obtain ⟨ℬ₀, ν, h1, h2, h3, h4⟩ := exists_outer
  let ℬ : MeasurableSpace PalmSample :=
    (MeasurableSpace.comap Prod.snd inferInstance ⊔ ℬ₀) ⊔ MeasurableSpace.comap gB inferInstance
  let 𝒞 : MeasurableSpace PalmSample := (ℬ ⊔ MeasurableSpace.comap gC inferInstance) ⊔
    MeasurableSpace.comap (fun x : PalmSample => P201.off (inner x.2) (lay x)) inferInstance
  have hBE : ℬ ≤ outRec χ := sup_le (sup_le wall_out.comap_le (h2 χ)) hgB.comap_le
  have hCE : 𝒞 ≤ layRec χ :=
    sup_le (sup_le (hBE.trans out_le_lay) hgC.comap_le) offLay_lay.comap_le
  have hBC : ℬ ≤ 𝒞 := le_sup_left.trans le_sup_left
  have cB : @MeasurableSpace.CountablyGenerated PalmSample ℬ :=
    ((MeasurableSpace.CountablyGenerated.comap _).sup h1).sup
      (MeasurableSpace.CountablyGenerated.comap _)
  have cC : @MeasurableSpace.CountablyGenerated PalmSample 𝒞 :=
    (cB.sup (MeasurableSpace.CountablyGenerated.comap _)).sup
      (MeasurableSpace.CountablyGenerated.comap _)
  have mW : Measurable[ℬ] (Prod.snd : PalmSample → S10.Wall) :=
    measurable_iff_comap_le.2 (le_sup_left.trans le_sup_left)
  have mR : MeasurableSet[ℬ] {x : PalmSample | innerSide x.2 = s} := mW (measurableSet_region s)
  refine ⟨ℬ, 𝒞, {x | innerSide x.2 = s}, sphereLift, gB, gC, fun x => inner x.2,
    fun x => P201.off (inner x.2) (lay x), ν, κ, hBC, mW,
    h3.mono (le_sup_right.trans le_sup_left) le_rfl, hκ, ?_, ?_, ?_⟩
  · exact palmRecord_of (mX := Prod.instMeasurableSpace) (O := fun x => inner x.2) hBE recB cB mR
      measurable_sphereLift (measurable_iff_comap_le.2 le_sup_right)
      (measurable_inner.comp mW) hbd e hinn ext_out baseB hmB hS1
  · exact palmRecord_of (mX := Prod.instMeasurableSpace)
      (O := fun x => P201.off (inner x.2) (lay x)) hCE recC cC (hBC _ mR) measurable_sphereLift
      (measurable_iff_comap_le.2 (le_sup_right.trans le_sup_left))
      (measurable_iff_comap_le.2 le_sup_right) hbd' e hinn
      (fun φ => (ext_out φ).mono out_le_lay le_rfl) baseC hmC hS2
  · filter_upwards [hG, hP, ae_cutoffs hχ hmB, ae_cutoffs hχ hmC] with x hx hPx hb hc
    have hD := (boundedDisk_inner hx.1 hx.2.1).2
    refine ⟨⟨fun h => ?_, fun h => (eq_innerSide hx.2.1 h).symm⟩, fun h => ?_⟩
    · have h' : innerSide x.2 = s := h
      rw [← h']
      exact innerSide_noPole _
    · exact core hPx hx.1 hx.2.1 (h4 x hx.2.2) (fun φ hφ => meanB_eval hχ hD hb hφ)
        (fun φ hφ => meanC_eval hχ hPx hD hc hφ) h

end CriticalFK.P1205
