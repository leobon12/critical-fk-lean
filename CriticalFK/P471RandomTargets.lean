import CriticalFK.P471ApproachGeometry
import CriticalFK.S44Bridge
import IGBlueprint.Lib.N31_1FinN2Ch

/-! Q17: countably many target comparisons on the original field sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P471

theorem ae_tame_crit :
    ∀ᵐ h ∂gffLaw hWin (fun _ => 0), P103.Tame (S44.crit h) := by
  by_cases H : ∃ G, S44.IsCritMap G
  · exact (S44.crit_spec H).2.2.mono fun _ h => h.full
  · exact ae_of_all _ fun h => by
      simp only [S44.crit, dite_eq_right H]
      exact ⟨continuous_const, fun _ => le_rfl⟩

theorem ae_tame_geo (htransport : S44.Q13_transport) {c : ℝ} {x y : ℂ}
    (hxy : S44.GoodMarks x y) :
    ∀ᵐ J ∂S44.levelLaw c, P103.Tame (S44.geo c x y J) := by
  obtain ⟨hm, hl⟩ := htransport.2.1 c x y hxy
  have h := ae_tame_crit
  rw [← hl] at h
  filter_upwards [ae_of_ae_map hm.aemeasurable h] with J hJ
  simpa only [S44.geo, S44.geometry_eq c x y J hxy] using hJ

theorem measurable_geo (htransport : S44.Q13_transport) :
    Measurable fun p : ℝ × ℂ × ℂ × Fld dWin => S44.geo p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (measurable_fst.comp (comap_measurable fun e : S07.SignedRecord =>
    (e.geometry, e.revealed))).comp htransport.1

theorem measurableSet_goodMarks : MeasurableSet {p : ℂ × ℂ | S44.GoodMarks p.1 p.2} :=
  (P91.measurableSet_circle.preimage measurable_fst).inter
    ((P91.measurableSet_circle.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl)

theorem measurableSet_twoTargets :
    MeasurableSet {p : ℂ × ℂ × ℂ | S44.GoodMarks p.1 p.2.1 ∧
      S44.GoodMarks p.1 p.2.2 ∧ p.2.1 ≠ p.2.2} :=
  (measurableSet_goodMarks.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    ((measurableSet_goodMarks.preimage (measurable_fst.prodMk measurable_snd.snd)).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)

/-- The common initial segments for a random sequence of boundary targets. -/
theorem approach_random_targets (htransport : S44.Q13_transport) (htarget : S44.Q13_target)
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (c : ℝ) {x y : A → ℂ} {yn : A → ℕ → ℂ}
    (hx : Measurable x) (hy : Measurable y) (hyn : ∀ n, Measurable fun a => yn a n)
    (hgood : ∀ᵐ a ∂μ, S44.GoodMarks (x a) (y a) ∧
      (∀ n, S44.GoodMarks (x a) (yn a n) ∧ y a ≠ yn a n) ∧
      Tendsto (yn a) atTop (𝓝 (y a))) :
    ∀ᵐ w ∂μ.prod (S44.levelLaw c), ∀ s, ∀ᶠ n in atTop,
      ∃ t, S44.SameUntil (x w.1) (y w.1) (yn w.1 n)
        (S44.geo c (x w.1) (y w.1) w.2) (S44.geo c (x w.1) (yn w.1 n) w.2) s t := by
  have : IsProbabilityMeasure (S44.levelLaw c) :=
    P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  have hT : ∀ n, ∀ᵐ w ∂μ.prod (S44.levelLaw c), ∀ s,
      S05.targetCollar (S05.targetComponent (S07.geometricMarks (x w.1) (y w.1))
        (S44.geo c (x w.1) (y w.1) w.2) s) (yn w.1 n) →
      ∃ t, S44.SameUntil (x w.1) (y w.1) (yn w.1 n)
        (S44.geo c (x w.1) (y w.1) w.2) (S44.geo c (x w.1) (yn w.1 n) w.2) s t := by
    intro n
    let f : A → ℂ × ℂ × ℂ := fun a => (x a, y a, yn a n)
    have hf : Measurable f := hx.prodMk (hy.prodMk (hyn n))
    have hν : S44.TwoTargets (μ.map f) :=
      ⟨(Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance,
      (ae_map_iff hf.aemeasurable measurableSet_twoTargets).mpr
        (hgood.mono fun a ha => ⟨ha.1, (ha.2.1 n).1, (ha.2.1 n).2⟩)⟩
    have h := htarget c (μ.map f) hν
    have he : (μ.prod (S44.levelLaw c)).map (Prod.map f id) =
        (μ.map f).prod (S44.levelLaw c) := by
      rw [← Measure.map_prod_map μ (S44.levelLaw c) hf measurable_id, Measure.map_id]
    rw [← he] at h
    exact ae_of_ae_map (hf.prodMap measurable_id).aemeasurable h
  have hm : Measurable fun w : A × Fld dWin => S44.geo c (x w.1) (y w.1) w.2 :=
    (measurable_geo htransport).comp
      (measurable_const.prodMk ((hx.comp measurable_fst).prodMk
        ((hy.comp measurable_fst).prodMk measurable_snd)))
  have hG : ∀ᵐ w ∂μ.prod (S44.levelLaw c), P103.Tame (S44.geo c (x w.1) (y w.1) w.2) :=
    (Measure.ae_prod_iff_ae_ae (P103.measurableSet_tame.preimage hm)).mpr
      (hgood.mono fun a ha => ae_tame_geo htransport ha.1)
  filter_upwards [ae_all_iff.mpr hT, hG, Measure.quasiMeasurePreserving_fst.ae hgood]
    with w hw hg hd
  exact sameUntil_of_target_collar hd.1 hg (fun n => (hd.2.1 n).1.2.1) hd.2.2 hw

end CriticalFK.P471
