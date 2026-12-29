import CriticalFK.P231FieldGood
import CriticalFK.P474ListChildren

/-! Genuine tours on the random-list sample space. The measurable envelope is
taken on the field space; no measurability of `IsTour` is assumed. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P929
open S05 S07 P474

theorem exists_tourQuad (h : S44.P5_3) (ht : S44.Q13_transport) :
    ∃ R : Set P231.Quad, MeasurableSet R ∧
      (∀ c x y, S44.GoodMarks x y →
        ∀ᵐ J ∂S44.levelLaw c, (c, x, y, J) ∈ R) ∧
      ∀ c x y J, S44.GoodMarks x y → (c, x, y, J) ∈ R →
        S44.IsTour (S44.chordField c x y J) (S44.geo c x y J) := by
  have h0 := (S44.crit_spec (critMap_exists_of h)).2.2
  let N := toMeasurable S44.zeroLaw {J | ¬ S44.IsTour J (S44.crit J)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : S44.zeroLaw N = 0 := by rw [measure_toMeasurable]; exact h0
  let S : Set P231.Quad := {p | S44.GoodMarks p.2.1 p.2.2.1}
  have hS : MeasurableSet S :=
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst) :
      Measurable fun p : P231.Quad => (p.1, p.2.1, p.2.2.1)) P231.measurableSet_marks
  let r : S → Fld dWin × P231.MarkSp :=
    fun p => (p.1.2.2.2, ⟨(p.1.1, p.1.2.1, p.1.2.2.1), p.2⟩)
  have hr : Measurable r := measurable_subtype_coe.snd.snd.snd.prodMk
    (Measurable.subtype_mk (measurable_subtype_coe.fst.prodMk
      (measurable_subtype_coe.snd.fst.prodMk measurable_subtype_coe.snd.snd.fst)))
  let B : Set S :=
    (fun p : S => S44.chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) ⁻¹' N
  have hB : MeasurableSet B := (P231.measurable_chordFam.comp hr) hN
  refine ⟨(Subtype.val '' B)ᶜ, (hS.subtype_image hB).compl,
    fun c x y hg => ?_, fun c x y J hg hR => ?_⟩
  · have h3 : ∀ᵐ J ∂S44.zeroLaw, J ∉ N := measure_eq_zero_iff_ae_notMem.1 hN0
    obtain ⟨m, e⟩ := ht.2.1 c x y hg
    have e' : Measure.map (S44.chordField c x y) (S44.levelLaw c) = S44.zeroLaw := e
    rw [← e'] at h3
    refine (ae_of_ae_map m.aemeasurable h3).mono fun J hJ => ?_
    rintro ⟨p, hp, e2⟩
    apply hJ
    have h4 : S44.chordField p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∈ N := hp
    rw [e2] at h4
    exact h4
  · have hJ : S44.IsTour (S44.chordField c x y J)
        (S44.crit (S44.chordField c x y J)) := by
      by_contra hn
      exact hR ⟨⟨(c, x, y, J), hg⟩, subset_toMeasurable _ _ hn, rfl⟩
    simpa only [S44.geo, S44.geometry_eq c x y J hg] using hJ

theorem random_tour (h : S44.P5_3) (ht : S44.Q13_transport)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (c : ℝ)
    {X Y : Ω → ℂ} (hx : Measurable X) (hy : Measurable Y)
    (hg : ∀ᵐ ω ∂μ, S44.GoodMarks (X ω) (Y ω)) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c),
      S44.IsTour (S44.chordField c (X w.1) (Y w.1) w.2)
        (S44.geo c (X w.1) (Y w.1) w.2) := by
  have := field_prob c
  obtain ⟨R, hR, hfixed, hgood⟩ := exists_tourQuad h ht
  have hmem : ∀ᵐ w ∂μ.prod (S44.levelLaw c), (c, X w.1, Y w.1, w.2) ∈ R := by
    apply (Measure.ae_prod_iff_ae_ae (hR.preimage (measurable_const.prodMk
      ((hx.comp measurable_fst).prodMk ((hy.comp measurable_fst).prodMk
        measurable_snd))))).2
    exact hg.mono fun ω hω => hfixed c (X ω) (Y ω) hω
  filter_upwards [hmem, Measure.quasiMeasurePreserving_fst.ae hg] with w hw hm
  exact hgood c (X w.1) (Y w.1) w.2 hm hw

theorem list_tours (h : S44.P5_3) (ht : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      S44.IsTour (S44.chordField c w.2.1.1.2 (listTargets (w.1, w.2.1) i) w.2.2)
        (listCut c i w).2 := by
  have := marked_prob hz
  have := field_prob c
  let ν := μ.prod (S05.J 2 z)
  have hg := list_marks_good hz μ hu
  have H : ∀ᵐ w ∂ν.prod (S44.levelLaw c), ∀ i,
      S44.IsTour (S44.chordField c (listSource w.1) (listTargets w.1 i) w.2)
        (S44.geo c (listSource w.1) (listTargets w.1 i) w.2) :=
    ae_all_iff.2 fun i => random_tour h ht ν c
      (X := listSource) (Y := fun ω => listTargets ω i) measurable_listSource
      ((measurable_pi_apply i).comp measurable_listTargets) (hg.mono fun _ hw => hw i)
  have H' := ((measurePreserving_prodAssoc μ (S05.J 2 z) (S44.levelLaw c)).symm
    MeasurableEquiv.prodAssoc).quasiMeasurePreserving.ae H
  convert H' using 1 <;> rfl

end CriticalFK.P929
