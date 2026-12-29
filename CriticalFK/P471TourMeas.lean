import CriticalFK.P471Tours
import CriticalFK.P471RandomTargets

/-! The tour properties needed for prefix clocks can be transported by their Borel laws. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44 P106

theorem inTour_iff {g : Geometry} {r : ℝ≥0} :
    InTour g r ↔ ∃ j, has j g ∧ (ends j g).1 < r ∧ r < (ends j g).2 := by
  constructor
  · rintro ⟨j, a, b, hj, ha, hb⟩
    obtain ⟨hh, e1, e2⟩ := exc_iff.1 hj
    exact ⟨j, hh, e1 ▸ ha, e2 ▸ hb⟩
  · rintro ⟨j, hj, ha, hb⟩
    exact ⟨j, _, _, exc_iff.2 ⟨hj, rfl, rfl⟩, ha, hb⟩

theorem measurableSet_inTour {r : Geometry → ℝ≥0} (hr : Measurable r) :
    MeasurableSet {g | InTour g (r g)} := by
  have he : {g | InTour g (r g)} = ⋃ j, {g | has j g ∧
      (ends j g).1 < r g ∧ r g < (ends j g).2} := by
    ext g; simp only [mem_ofPred_eq, mem_iUnion, inTour_iff]
  rw [he]
  exact MeasurableSet.iUnion fun j => (has_meas j).inter
    ((measurableSet_lt (ends_meas j).fst hr).inter
      (measurableSet_lt (NNReal.continuous_coe.measurable.comp hr) (NNReal.continuous_coe.measurable.comp (ends_meas j).snd)))

theorem measurableSet_toured : MeasurableSet {g | Toured g} := by
  have he : {g | Toured g} = {g | P100.Fair g} ∩ ⋂ j,
      ({g | has j g}ᶜ ∪ {g | (ends j g).1 < (ends j g).2 ∧
        ¬ InTour g (ends j g).1 ∧ ¬ InTour g (ends j g).2}) := by
    ext g
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hg
      exact ⟨hg.fair, fun j => or_iff_not_imp_left.2 fun hj =>
        hg.endpoints j _ _ (exc_iff.2 ⟨not_not.1 hj, rfl, rfl⟩)⟩
    · rintro ⟨hg, hh⟩
      refine ⟨hg, fun j a b hj => ?_⟩
      obtain ⟨hhj, e1, e2⟩ := exc_iff.1 hj
      simpa only [e1, e2] using (hh j).resolve_left (not_not.2 hhj)
  rw [he]
  refine (P103.measurableSet_tame.inter
    ((measurable_full 0) (measurableSet_singleton 0))).inter ?_
  exact MeasurableSet.iInter fun j => (has_meas j).compl.union
    ((measurableSet_lt (ends_meas j).fst (ends_meas j).snd).inter
      ((measurableSet_inTour (ends_meas j).fst).compl.inter
        (measurableSet_inTour (ends_meas j).snd).compl))

theorem ae_toured_crit :
    ∀ᵐ h ∂gffLaw hWin (fun _ => 0), Toured (crit h) := by
  by_cases H : ∃ G, IsCritMap G
  · exact (crit_spec H).2.2.mono fun _ h => toured_of_isTour h
  · refine ae_of_all _ fun h => ?_
    simp only [S44.crit, dite_eq_right H]
    exact ⟨⟨⟨continuous_const, fun _ => le_rfl⟩, rfl⟩,
      fun j a b hj => by simp [emptyGeometry] at hj⟩

theorem ae_toured_law : ∀ᵐ g ∂critLaw, Toured g :=
  ae_critLaw measurableSet_toured.nullMeasurableSet ae_toured_crit

theorem ae_toured_geo (htransport : Q13_transport) {c : ℝ} {x y : ℂ}
    (hxy : GoodMarks x y) : ∀ᵐ J ∂levelLaw c, Toured (geo c x y J) := by
  obtain ⟨hm, hl⟩ := htransport.2.1 c x y hxy
  have h := ae_toured_crit
  rw [← hl] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with J hJ
  simpa only [geo, geometry_eq c x y J hxy] using hJ

theorem ae_toured_random (htransport : Q13_transport)
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [SFinite μ]
    (c : ℝ) {x y : A → ℂ} (hx : Measurable x) (hy : Measurable y)
    (hgood : ∀ᵐ a ∂μ, GoodMarks (x a) (y a)) :
    ∀ᵐ w ∂μ.prod (levelLaw c), Toured (geo c (x w.1) (y w.1) w.2) := by
  have : IsProbabilityMeasure (levelLaw c) :=
    P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  have hm : Measurable fun w : A × Fld dWin => geo c (x w.1) (y w.1) w.2 :=
    (measurable_geo htransport).comp
      (measurable_const.prodMk ((hx.comp measurable_fst).prodMk
        ((hy.comp measurable_fst).prodMk measurable_snd)))
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_toured.preimage hm)).2
    (hgood.mono fun a ha => ae_toured_geo htransport ha)

#print axioms ae_toured_random
end CriticalFK.P471
