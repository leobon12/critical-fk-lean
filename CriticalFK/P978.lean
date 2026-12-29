import CriticalFK.P474AuxFields
import CriticalFK.P474TameComponents
import CriticalFK.P931Plan

/-! Joint law of the geometry and finitely many negative raw fields.
The three-step outline below is discharged entirely in this file. -/

noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P978

/-- Raw fields are measurable, including their identity fallback at invalid cuts. -/
def RawMeas : Prop := ∀ (_ht : S44.Q13_transport) c x y,
  S44.GoodMarks x y → ∀ n, Measurable (P931.rawField c x y n)

/-- Indicator tests of Q13_fresh on a further measurable geometry event. -/
def RawRectangles : Prop := ∀ (_ht : S44.Q13_transport) (_hf : S44.Q13_fresh)
    c x y, S44.GoodMarks x y →
  ∀ (S : Finset ℕ) (B : Set S05.Geometry), MeasurableSet B →
  (∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B → ∀ n ∈ S,
    ∃ ch, S05.rawCut 2 (S07.geometricMarks x y) (S44.geo c x y J) n = some ch ∧
      ch.positive = false) →
  ∀ (A : Set S05.Geometry), MeasurableSet A →
  ∀ T : S → Set (Fld dWin), (∀ n, MeasurableSet (T n)) →
  let μ := (S44.levelLaw c).restrict (S44.geo c x y ⁻¹' B)
  μ (S44.geo c x y ⁻¹' A ∩
    (fun J (n : S) => P931.rawField c x y n J) ⁻¹' Set.pi univ T) =
    μ (S44.geo c x y ⁻¹' A) * ∏ n, S44.levelLaw c (T n)

/-- Finite measure uniqueness on geometry times finite-pi rectangles. -/
def RectangleExtension : Prop := ∀ (X Y Z : Type) [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (ι : Type) [Fintype ι]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Z) [IsProbabilityMeasure ν]
    (g : X → Y) (f : X → ι → Z), Measurable g → Measurable f →
    (∀ (A : Set Y), MeasurableSet A → ∀ T : ι → Set Z,
      (∀ i, MeasurableSet (T i)) →
      μ (g ⁻¹' A ∩ f ⁻¹' Set.pi univ T) = μ (g ⁻¹' A) * ∏ i, ν (T i)) →
    μ.map (fun x => (g x, f x)) = (μ.map g).prod (Measure.pi fun _ : ι => ν)

theorem Gap1_outline (hm : RawMeas) (hr : RawRectangles)
    (he : RectangleExtension) : P931.Gap1 := by
  intro ht hf c x y hxy S B hB hn
  have hg : Measurable (S44.geo c x y) := (P474.measurable_geo ht).comp
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hF : Measurable (fun J => fun n : S => P931.rawField c x y n J) :=
    measurable_pi_iff.2 fun n => hm ht c x y hxy n
  have := P474.field_prob c
  refine ⟨(hg.prodMk hF).aemeasurable, ?_⟩
  exact he _ _ _ S _ (S44.levelLaw c) _ _ hg hF (hr ht hf c x y hxy S B hB hn)

open S05

theorem rawMeas_of : RawMeas := by
  intro ht c x y hxy n
  let P : P474.TameSamples (Fld dWin) := {
    disk := fun _ => S07.geometricMarks x y
    geo := S44.geo c x y
    disk_meas := measurable_const
    geo_meas := (P474.measurable_geo ht).comp
      (measurable_const.prodMk (measurable_const.prodMk
        (measurable_const.prodMk measurable_id)))
    marks := fun _ => hxy
    tame := fun J => ⟨(S44.steady_signed c x y J).1, fun t => by
      change 0 ≤ ((S44.signedExploration c x y J).geometry.full t).im
      rw [S44.geometry_eq c x y J hxy]
      exact S44.half_crit _ t⟩ }
  have hp : Measurable fun J : {J | P.valid n J} => P931.rawField c x y n J := by
    have hm := (P.cutRegions n).pullAux_meas
      (J := fun J => (J : Fld dWin)) measurable_subtype_coe
    convert hm using 1
    funext J
    have hv := (P.valid_iff n J).1 J.property
    have he : rawCut 2 (P.disk J) (P.geo J) n =
        some (P100.recd 2 (P.disk J) (P.geo J) (rationalPoint n)) :=
      P100.raw_iff.2 ⟨hv.1, hv.2, rfl⟩
    change (rawCut 2 (P.disk J) (P.geo J) n).elim _ _ = _
    rw [he]
    simp only [Option.elim_some, S44.cutField, P100.recd,
      P474.TameSamples.cutRegions, P.region_eq]
  have hn : Measurable fun J : {J | ¬ P.valid n J} => P931.rawField c x y n J := by
    convert (measurable_subtype_coe : Measurable fun J : {J | ¬ P.valid n J} =>
      (J : Fld dWin)) using 1
    funext J
    have he : rawCut 2 (P.disk J) (P.geo J) n = none := by
      cases hh : rawCut 2 (P.disk J) (P.geo J) n with
      | none => rfl
      | some ch =>
        have hv := P100.raw_iff.1 hh
        exact False.elim (J.property ((P.valid_iff n J).2 ⟨hv.1, hv.2.1⟩))
    change (rawCut 2 (P.disk J) (P.geo J) n).elim _ _ = _
    rw [he]
    rfl
  exact measurable_of_restrict_of_restrict_compl (P.valid_meas n) hp hn


theorem finite_pi_ext {ι Z : Type*} [Fintype ι] [MeasurableSpace Z]
    {μ ν : Measure (ι → Z)} [IsFiniteMeasure μ]
    (h : ∀ T : ι → Set Z, (∀ i, MeasurableSet (T i)) →
      μ (Set.pi univ T) = ν (Set.pi univ T)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
  · rintro _ ⟨T, hT, rfl⟩
    exact h T (fun i => hT i (mem_univ i))
  · simpa only [Set.pi_univ] using h (fun _ => univ) (fun _ => MeasurableSet.univ)

theorem rectangleExtension_of : RectangleExtension := by
  intro X Y Z _ _ _ ι _ μ _ ν _ g f hg hf hr
  apply Measure.ext_prod
  intro A T hA hT
  have he : (μ.restrict (g ⁻¹' A)).map f =
      μ (g ⁻¹' A) • (Measure.pi fun _ : ι => ν) := by
    apply finite_pi_ext
    intro U hU
    rw [Measure.map_apply hf (MeasurableSet.univ_pi hU),
      Measure.restrict_apply (hf (MeasurableSet.univ_pi hU)),
      Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
    simpa only [inter_comm] using hr A hA U hU
  rw [Measure.map_apply (hg.prodMk hf) (hA.prod hT), Measure.prod_prod,
    Measure.map_apply hg hA]
  calc
    μ ((fun x => (g x, f x)) ⁻¹' (A ×ˢ T)) =
        ((μ.restrict (g ⁻¹' A)).map f) T := by
      rw [Measure.map_apply hf hT, Measure.restrict_apply (hf hT)]
      congr 1
      ext x
      simp only [mem_preimage, mem_prod, mem_inter_iff, and_comm]
    _ = μ (g ⁻¹' A) * (Measure.pi fun _ : ι => ν) T := by
      rw [he, Measure.smul_apply, smul_eq_mul]


theorem negative_tests (ht : S44.Q13_transport) (hf : S44.Q13_fresh)
    (c : ℝ) (x y : ℂ) (hxy : S44.GoodMarks x y)
    (S : Finset ℕ) (B : Set S05.Geometry) (hB : MeasurableSet B)
    (hn : ∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B → ∀ n ∈ S,
      ∃ ch, S05.rawCut 2 (S07.geometricMarks x y) (S44.geo c x y J) n = some ch ∧
        ch.positive = false)
    (Φ : ℕ → Fld dWin → ℝ≥0∞) (hΦ : ∀ n, Measurable (Φ n)) :
    (∫⁻ J in S44.geo c x y ⁻¹' B, ∏ n ∈ S, Φ n (P931.rawField c x y n J)
      ∂S44.levelLaw c) =
    S44.levelLaw c (S44.geo c x y ⁻¹' B) *
      ∏ n ∈ S, ∫⁻ K, Φ n K ∂S44.levelLaw c := by
  have hg : Measurable (S44.geo c x y) := (P474.measurable_geo ht).comp
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  have hn' := (ae_restrict_iff' (hg hB)).2 hn
  have hc : ∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B →
      ∀ n ∈ S, (S05.rawCut 2 (S07.geometricMarks x y) (S44.geo c x y J) n).isSome := by
    filter_upwards [hn] with J hJ hmem n hnS
    obtain ⟨ch, he, _⟩ := hJ hmem n hnS
    simp only [he, Option.isSome_some]
  have h := hf c x y hxy S B hB hc Φ hΦ
  calc
    _ = ∫⁻ J in S44.geo c x y ⁻¹' B, ∏ n ∈ S,
        (S05.rawCut 2 (S07.geometricMarks x y) (S44.geo c x y J) n).elim 1
          (fun ch => Φ n (S44.cutField J ch)) ∂S44.levelLaw c := by
      apply lintegral_congr_ae
      filter_upwards [hn'] with J hJ
      apply Finset.prod_congr rfl
      intro n hnS
      obtain ⟨ch, he, _⟩ := hJ n hnS
      simp only [P931.rawField, he, Option.elim_some]
    _ = _ := h
    _ = ∫⁻ _J in S44.geo c x y ⁻¹' B,
        ∏ n ∈ S, ∫⁻ K, Φ n K ∂S44.levelLaw c ∂S44.levelLaw c := by
      apply lintegral_congr_ae
      filter_upwards [hn'] with J hJ
      apply Finset.prod_congr rfl
      intro n hnS
      obtain ⟨ch, he, hp⟩ := hJ n hnS
      simp only [he, Option.elim_some, S44.cutConst, hp, Bool.false_eq_true, ↓reduceIte]
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]


theorem rawRectangles_of : RawRectangles := by
  intro ht hf c x y hxy S B hB hn A hA T hT
  have hg : Measurable (S44.geo c x y) := (P474.measurable_geo ht).comp
    (measurable_const.prodMk (measurable_const.prodMk
      (measurable_const.prodMk measurable_id)))
  let F : Fld dWin → S → Fld dWin := fun J n => P931.rawField c x y n J
  have hF : Measurable F := measurable_pi_iff.2 fun n => rawMeas_of ht c x y hxy n
  let Φ : ℕ → Fld dWin → ℝ≥0∞ := fun n =>
    if hn : n ∈ S then (T ⟨n, hn⟩).indicator 1 else 1
  have hΦ : ∀ n, Measurable (Φ n) := by
    intro n
    dsimp [Φ]
    split_ifs
    · exact measurable_const.indicator (hT _)
    · exact measurable_const
  have hn' : ∀ᵐ J ∂S44.levelLaw c, S44.geo c x y J ∈ B ∩ A → ∀ n ∈ S,
      ∃ ch, S05.rawCut 2 (S07.geometricMarks x y) (S44.geo c x y J) n = some ch ∧
        ch.positive = false := hn.mono fun J hJ hmem => hJ hmem.1
  have he := negative_tests ht hf c x y hxy S (B ∩ A) (hB.inter hA) hn' Φ hΦ
  have hp (J : Fld dWin) : (∏ n ∈ S, Φ n (P931.rawField c x y n J)) =
      (F ⁻¹' Set.pi univ T).indicator 1 J := by
    rw [← Finset.prod_attach S]
    change (∏ n : S, Φ n (P931.rawField c x y n J)) = _
    simp only [Φ, dite_eq_left (Subtype.property _), Set.indicator_apply, Pi.one_apply]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_const, mem_preimage, mem_pi, mem_univ, F]
  have hi : (∏ n ∈ S, ∫⁻ K, Φ n K ∂S44.levelLaw c) =
      ∏ n : S, S44.levelLaw c (T n) := by
    rw [← Finset.prod_attach S]
    change (∏ n : S, ∫⁻ K, Φ n K ∂S44.levelLaw c) = _
    apply Finset.prod_congr rfl
    intro n _
    simp only [Φ, dite_eq_left n.property]
    exact lintegral_indicator_one (hT n)
  rw [hi] at he
  simp_rw [hp] at he
  rw [lintegral_indicator_one (hF (MeasurableSet.univ_pi hT)),
    Measure.restrict_apply (hF (MeasurableSet.univ_pi hT))] at he
  change (S44.levelLaw c).restrict (S44.geo c x y ⁻¹' B)
      (S44.geo c x y ⁻¹' A ∩ F ⁻¹' Set.pi univ T) = _
  rw [Measure.restrict_apply ((hg hA).inter (hF (MeasurableSet.univ_pi hT))),
    Measure.restrict_apply (hg hA)]
  convert he using 1
  · congr 1
    ext J
    simp only [mem_preimage, mem_inter_iff]
    tauto
  · congr 2
    ext J
    simp only [mem_preimage, mem_inter_iff]
    tauto

theorem Gap1_of : CriticalFK.P931.Gap1 :=
  Gap1_outline rawMeas_of rawRectangles_of rectangleExtension_of

end CriticalFK.P978

#print axioms CriticalFK.P978.Gap1_of
