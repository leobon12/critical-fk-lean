import CriticalFK.P1914Back
import CriticalFK.P1747
import CriticalFK.P1874Plan

/-! P1914: `P1874.Gap1`, from the prototype to one place. One finite list (Theorem 7.24) bounds the conditional law of the read
at the place, given the fields, by a function of the fields on the patch. The conversion of p. 139, for ONE surface and the inverse
map with t = 1, turns this into a bound of the near read (`back_step`); the same coupling compares the null sets. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1914
open I01 P705 P1874 S15

section Ordinary
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The mean of the conditional probability over the ordinary fields. -/
theorem value_mean (hK : FieldCompanionExtension) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ξ : ℝ}
    [IsFiniteMeasure (ordinaryFieldLaw x)] {i : ℤ} {y : RawSurfaceData Ω'} {r : ℕ → ℕ} {w : MarkedTarget → ℝ≥0∞}
    (hw : Measurable w) (hy : IsSurface .free y) [IsFiniteMeasure (surfaceLaw .marks y)]
    (hl : HasSurfaceLimits y (ordinaryUnits x ξ i r)) (hid : P1747.IsCompanion x ξ i r y w)
    {G : PassageProfiles → PassageProfiles} (hG : Measurable G)
    (hr : ∀ᵐ s ∂surfaceLaw .marks y,
      condDistrib (fun s : Ω' × S10.WallSample => G (surfacePassage .marks y (ordinaryUnits x ξ i r) s.1)) (fieldInput y)
        (surfaceLaw .marks y) (fieldInput y s) =
          readKernel y (ordinaryUnits x ξ i r) G (inputFields .marks (fieldInput y s)))
    {U : Window} {A : Set (LocalPair U × PassageProfiles)} (hA : MeasurableSet A) :
    ∫⁻ F, value U G y (ordinaryUnits x ξ i r) A F ∂(ordinaryFieldLaw x).map (ordinaryFields x) =
      ordinaryFieldLaw x {ω | (S16.localFields U (ordinaryFields x ω),G (ordinaryProfiles x ξ i ω.1)) ∈ A} := by
  obtain ⟨ht, -⟩ := transfer_offset hK hx hy hl hw hid hG hr
  have hF : Measurable (ordinaryFields x) := P519.fields_measurable x hx
  have hX : Measurable fun ω : OrdinaryFieldSample Ω => G (ordinaryProfiles x ξ i ω.1) :=
    hG.comp ((P519.OrdinaryProfilesMeasurable_of Ω x hx ξ i).comp measurable_fst)
  have h2 := P1747.prob_section (P := ordinaryFieldLaw x) hF hX (P589.localFields_measurable U) hA MeasurableSet.univ
  rw [preimage_univ, univ_inter, Measure.restrict_univ] at h2
  refine Eq.trans (lintegral_congr_ae ?_) h2.symm
  filter_upwards [ht] with F hF
  rw [value, hF]
  rfl

theorem to_places (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hX : I01.WholeWallExhaustion)
    (hcomp : I01.OrdinarySurfaceCompanion) (h724 : I01.T7_24_family_actual) (hconv : I01.U8_2_conversion_actual)
    (h87 : I01.P8_7_actual) {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) : ToPlaces x ξ := by
  rintro ⟨z, a⟩ ha hfree p hp
  dsimp only at ha hfree
  by_contra hno
  have hB := BothColours_of hC h9 h6 hX
  have hU := h6.1
  have hK := P513.FieldCompanionExtension_of hC hU
  have hi := P589.FieldInputMeasurable_of hK
  have : IsProbabilityMeasure x.law := hx.2.1
  have hO : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  -- a contrary sequence, over one input
  have hseq : ∀ n : ℕ, ∃ (i : ℤ) (E : Set NearRead), MeasurableSet E ∧ p ≤ ordinaryFieldLaw x (P567.nearRead x ξ i ⁻¹' E) ∧
      ordinaryFieldLaw x (placeRead x ξ i (z,a) ⁻¹' E) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    intro n
    by_contra h
    refine hno ⟨ENNReal.ofReal (1 / ((n : ℝ) + 1)), ENNReal.ofReal_pos.2 (by positivity), fun i E hE h1 => ?_⟩
    by_contra h2
    exact h ⟨i, E, hE, h1, not_le.1 h2⟩
  choose i E hE hnear hplace using hseq
  obtain ⟨Ω', _, y, r, w, hr, hy, hw, hid⟩ := hcomp (fun _ => Ω) (fun _ => x) ξ i fun _ => hx
  have hpr : ∀ e, IsProbabilityMeasure (surfaceLaw .marks (y e)) := fun e => (hi .free Ω' (y e) (hy e).1 .marks marks_ne).1
  have hfin : ∀ e, IsProbabilityMeasure (P701.fieldsLaw (y e)) := fun e => by
    have h := hi .free Ω' (y e) (hy e).1 .marks marks_ne
    have : IsProbabilityMeasure (fieldInputLaw .marks (y e)) :=
      (Measure.isProbabilityMeasure_map_iff h.2.2.1).2 inferInstance
    exact (Measure.isProbabilityMeasure_map_iff inputFields_marks_measurable.aemeasurable).2 this
  have hsame : ∀ e, P701.fieldsLaw (y e) = P701.fieldsLaw (y 0) := fun e =>
    congrArg (Measure.map (inputFields .marks)) (P557.family_input hy hi e)
  have hlaw : P701.fieldsLaw (y 0) = (surfaceLaw .marks (y 0)).map (inputFields .marks ∘ fieldInput (y 0)) :=
    AEMeasurable.map_map_of_aemeasurable inputFields_marks_measurable.aemeasurable (fieldInput_aemeasurable hK (hy 0).1)
  have hN := fun e => near_reads hK h87 (hy e).1 (hid e).2.1 (hy e).2.1 (hy e).2.2.1 z ha
  have hP := fun e => place_reads hK h87 (hy e).1 (hid e).2.1 (hy e).2.1 (hy e).2.2.1 z ha
  let ν := (ordinaryFieldLaw x).map (ordinaryFields x)
  have hac : P701.fieldsLaw (y 0) ≪ ν := by rw [hlaw]; exact fields_ac hC hU hB hx (hy 0).1
  have hac' : ν ≪ P701.fieldsLaw (y 0) := by
    rw [hlaw]
    exact (transfer_offset hK hx (hy 0).1 (hy 0).2.2.1 hw (hid 0).2.2 (readTests_measurable K4) (hN 0).1).2
  have hstep := fun e => back_step hK h6 hconv h87 (hy e).1 (hid e).2.1 (hy e).2.1 (hy e).2.2.1 (by
    have h := perimeter_ratio x hx.1 (i e) (i e) hr
    rw [sub_self, zpow_zero] at h
    rw [(hid e).1]; exact h) ha hfree
  have hbm := backFields_measurable h6 z ha
  have hUm := P589.localFields_measurable (patch z a)
  -- the constants
  have hp1 : p ≠ ∞ := ((hnear 0).trans_lt (measure_lt_top _ _)).ne
  obtain ⟨c1, h1, H1⟩ := small_mean' hac' (ENNReal.half_pos hp.ne').ne' (ENNReal.div_ne_top hp1 two_ne_zero)
  have : IsProbabilityMeasure ((P701.fieldsLaw (y 0)).map (backFields z a)) :=
    (Measure.isProbabilityMeasure_map_iff hbm.aemeasurable).2 inferInstance
  obtain ⟨c2, h2, H2⟩ := P557.small_mean prob_le_one (hstep 0).1 (lt_min h1 one_pos)
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨c3, h3, h3', H3⟩ := family_bound hK h724 hy (hid 0).2.1.2.2.2 (core_patches (z := z) ha) (nearOf_measurable z a) (G := placeTests z a)
    (fun e => (hP e).2) (lt_min h2 one_pos) (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))
  obtain ⟨c4, h4, H4⟩ := P557.small_mean prob_le_one hac h3 h3'
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ c4 := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ((h1.eventually (gt_mem_nhds h4)).exists).imp fun n h => h.le
  -- the n-th member
  have hA := patchEvent_measurable (z := z) ha (hE n)
  obtain ⟨φ, f1, f2, f3, f4⟩ := H3 n _ hA
  have hb := (hstep n).2 (E n) (hE n) φ f1 f3
  rw [hsame n] at f4 hb
  have m1 : ∫⁻ F, value (patch z a) (placeTests z a) (y n) (ordinaryUnits x ξ (i n) r) (patchEvent z a (E n)) F ∂ν ≤ c4 := by
    refine (value_mean hK hx hw (hy n).1 (hy n).2.2.1 (hid n).2.2 (placeTests_measurable z a) (hP n).1 hA).trans_le ?_
    refine le_trans (le_of_eq (congrArg _ ?_)) ((hplace n).le.trans hn)
    ext ω
    change (toNear z a _,_) ∈ E n ↔ _
    rw [toNear_local ha]
    rfl
  have m2 := f4 (H4 _ (value_measurable _ _ _ hA) (value_le _ _ _ _) m1)
  have m3 : ∫⁻ F, φ (backFields z a F) ∂P701.fieldsLaw (y 0) ≤ c1 := by
    rw [← lintegral_map f1 hbm]
    refine (H2 φ f1 f2 ?_).trans (min_le_left _ _)
    rw [lintegral_map f1 hUm]
    exact m2.trans (min_le_left _ _)
  have m4 := H1 _ (value_measurable (U := near) (readTests K4) (y n) (ordinaryUnits x ξ (i n) r) (hE n)) (value_le _ _ _ _)
    ((lintegral_mono_ae hb).trans m3)
  have m5 := value_mean hK hx hw (hy n).1 (hy n).2.2.1 (hid n).2.2 (readTests_measurable K4) (hN n).1 (U := near) (hE n)
  exact absurd ((hnear n).trans (m5.symm.trans_le m4)) (not_le.2 (ENNReal.half_lt_self hp.ne' hp1))

end Ordinary

/-- **`P1874.Gap1`.** -/
theorem Gap1_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) (h6 : CriticalFK.S10.P6_1)
    (hX : CriticalFK.I01.WholeWallExhaustion) (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion)
    (h724 : CriticalFK.I01.T7_24_family_actual) (hconv : CriticalFK.I01.U8_2_conversion_actual)
    (h87 : CriticalFK.I01.P8_7_actual) : CriticalFK.P1874.Gap1 := by
  intro Ω _ _ x ξ
  exact to_places hC h9 h6 hX hcomp h724 hconv h87 x.property.1 ξ

end CriticalFK.P1914
#print axioms CriticalFK.P1914.Gap1_of
