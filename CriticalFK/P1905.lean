import CriticalFK.P1905Chain
import CriticalFK.P1862Plan
import CriticalFK.P472SeamE

/-! P1905, part 5: every branch of a fresh disk is a good sample of the critical cut (`fulls_ae`), and **`P1862.Gap6`**. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1905
open P1862 P212
open S10 (MarkSample heightGap)
open S44 (cutMix cutLaw critLaw SplitLaw)

/-- Disk, source and one target of a fresh disk are absolutely continuous to a mixture of the marked critical disks. (The proof is the one of
`P1862.readable`, with the mixture shown.) -/
theorem marks_ac (hL : CriticalFK.S04.L4_4_limit) {P : Measure MarkSample} (hP : FreshMarks P) :
    ∃ ζ : Measure (ℝ × ℝ), SplitLaw ζ ∧ ∀ j, P.map (fun m : MarkSample => (((m.1, m.2.1), m.2.2 j) : S05.MarkedD)) ≪ ζ.bind (S05.J 2) := by
  obtain ⟨p, ρ, pρ, hρ, h⟩ := hP
  have pu : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let f : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 * p.2, p.1 * (1 - p.2))
  have hf : Measurable f := (measurable_fst.mul measurable_snd).prodMk (measurable_fst.mul (measurable_const.sub measurable_snd))
  set ζ := (ρ.prod (volume.restrict (Ioo (0 : ℝ) 1))).map f with hζ
  have pz : IsProbabilityMeasure ζ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hq : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  have hz : ∀ᵐ z ∂ζ, z ∈ F04.positiveQuadrant := by
    refine (ae_map_iff hf.aemeasurable hq).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ, Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioo)] with x a b
    exact ⟨mul_pos a b.1, mul_pos a (sub_pos.2 b.2)⟩
  refine ⟨ζ, ⟨pz, hz⟩, fun j => ?_⟩
  have hm : Measurable fun m : MarkSample => (((m.1, m.2.1), m.2.2 j) : S05.MarkedD) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  refine Measure.AbsolutelyContinuous.mk fun B hB2 hB3 => ?_
  have mJ : Measurable (S05.J 2) := P101.measurable_J (Or.inr rfl)
  have mJB : Measurable fun z => S05.J 2 z B := (Measure.measurable_coe hB2).comp mJ
  have h1 : ∀ᵐ l ∂ρ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), S05.J 2 (l * t, l * (1 - t)) B = 0 := by
    rw [Measure.bind_apply hB2 mJ.aemeasurable, lintegral_eq_zero_iff mJB] at hB3
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map hf.aemeasurable hB3)
  have := P1862.fresh_null h (hm hB2) (by
    filter_upwards [h1, hρ] with l a b
    exact split_marks hL hB2 b a j)
  rw [Measure.map_apply hm hB2]
  exact measure_eq_zero_iff_ae_notMem.2 this

/-- **What holds for all random critical cuts holds for all branches of a fresh disk.** -/
theorem cuts_ae (hL : CriticalFK.S04.L4_4_limit) (hS : CriticalFK.S07.P5_7a) {R : S07.CutSample → Prop}
    (hR : ∀ ρ : Measure (ℝ × ℝ), SplitLaw ρ → ∀ᵐ p ∂cutMix ρ, R p) :
    OnFresh fun m c h => ∀ j, R (((m.1, m.2.1), m.2.2 j), geo c m.2.1 (m.2.2 j) h) := by
  intro P hF c
  have hO := ordinary hL hF
  have := hO.1
  have hG := prob_gff (c * heightGap)
  have := S44.critLaw_prob
  obtain ⟨ζ, hζ, hac⟩ := marks_ac hL hF
  have := hζ.1
  refine ae_all_iff.2 fun j => ?_
  have hm : Measurable fun m : MarkSample => (((m.1, m.2.1), m.2.2 j) : S05.MarkedD) :=
    (measurable_fst.prodMk measurable_snd.fst).prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hgeo : Measurable fun e : S07.SignedRecord => e.geometry := by
    have h1 : Measurable fun e : S07.SignedRecord => (e.geometry, e.revealed) := comap_measurable _
    exact h1.fst
  have hg : Measurable fun w : MarkSample × Fld dWin => geo c w.1.2.1 (w.1.2.2 j) w.2 :=
    hgeo.comp (hS.1.comp (measurable_const.prodMk (measurable_fst.snd.fst.prodMk
      (((measurable_pi_apply j).comp measurable_fst.snd.snd).prodMk measurable_snd))))
  have hT : Measurable fun w : MarkSample × Fld dWin => ((((w.1.1, w.1.2.1), w.1.2.2 j), geo c w.1.2.1 (w.1.2.2 j) w.2) : S07.CutSample) :=
    (hm.comp measurable_fst).prodMk hg
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_measurable_superset_of_null (ae_iff.1 (hR ζ hζ))
  suffices hs : (P.prod (gffLaw dWin fun _ => c * heightGap)) ((fun w : MarkSample × Fld dWin =>
      ((((w.1.1, w.1.2.1), w.1.2.2 j), geo c w.1.2.1 (w.1.2.2 j) w.2) : S07.CutSample)) ⁻¹' N) = 0 from
    (measure_eq_zero_iff_ae_notMem.1 hs).mono fun w hw => by_contra fun k => hw (hN1 k)
  -- almost every marked disk does not see the null set
  have mk : Measurable fun d : S05.MarkedD => critLaw (Prod.mk d ⁻¹' N) := measurable_measure_prodMk_left hN2
  have mJ : Measurable (S05.J 2) := P101.measurable_J (Or.inr rfl)
  have h1 : ∀ᵐ d ∂ζ.bind (S05.J 2), critLaw (Prod.mk d ⁻¹' N) = 0 := by
    rw [ae_iff]
    refine P231.bind_null mJ (mk (measurableSet_singleton 0)).compl ?_
    rw [S44.cutMix, Measure.bind_apply hN2 S44.measurable_cutLaw.aemeasurable,
      lintegral_eq_zero_iff (show Measurable fun z => cutLaw z N from (Measure.measurable_coe hN2).comp S44.measurable_cutLaw)] at hN3
    filter_upwards [hN3] with z hz
    exact ae_iff.1 (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 hz) |>.mono fun d hd => measure_eq_zero_iff_ae_notMem.2 hd)
  have h2 : ∀ᵐ m ∂P, critLaw (Prod.mk (((m.1, m.2.1), m.2.2 j) : S05.MarkedD) ⁻¹' N) = 0 := ae_of_ae_map hm.aemeasurable ((hac j).ae_le h1)
  rw [Measure.measure_prod_null (hT hN2)]
  filter_upwards [h2, hO.2] with m hm0 hm1
  obtain ⟨g1, g2, g3⟩ := ordinary_marks hm1 j
  have hlaw : (gffLaw dWin (fun _ => c * heightGap)).map (fun J => geo c m.2.1 (m.2.2 j) J) = critLaw :=
    ((hS.2 (c * heightGap)).2 _ _ g1 g2 g3).2.1
  rw [← hlaw, Measure.map_apply (show Measurable fun J => geo c m.2.1 (m.2.2 j) J from hg.comp (measurable_prodMk_left (x := m))) (measurable_prodMk_left hN2)] at hm0
  exact hm0

/-- **`P1862.Gap6`: no infinite chain.** -/
theorem Gap6_of (hL : CriticalFK.S04.L4_4_limit) (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.U6_2a) (h3 : CriticalFK.S10.L6_5)
    (h4 : CriticalFK.S10.P5_7_line) (h5 : CriticalFK.S44.CritMap_exists) (h6 : CriticalFK.S07.P5_7a) (q1 : CriticalFK.S44.Q13_trunk)
    (q2 : CriticalFK.S44.Q13_loops) (q3 : CriticalFK.S44.Q13_meet) (q4 : CriticalFK.S44.Q13_dense) (q5 : CriticalFK.S44.Q17_clock)
    (q6 : CriticalFK.S44.CriticalReadout_measurable) (q7 : CriticalFK.S44.Q17_law) : CriticalFK.P1862.Gap6 := by
  intro P hF c
  have hfull := cuts_ae hL h6 (R := fun p => ∃ H g, P114.Same p.2 g ∧ P472.Full4 H p.1 g ∧
      S07.Polarity (S07.branchPath (S07.cutReadout 2 (p.1, g)))) (fun ρ hρ => by
    filter_upwards [P472.ae_full4 h5 q1 q2 q3 q4 q5 q6 q7 hρ, q5 ρ hρ] with p ⟨H, g, hs, E⟩ hc
    have e : S07.cutReadout 2 p = S07.cutReadout 2 (p.1, g) := P472.same_run hs
    have hP := hc.2.1
    rw [e] at hP
    exact ⟨H, g, hs, E, hP⟩) P hF c
  filter_upwards [fresh_ctx hL h1 h2 h3 h4 h5 h6 P hF c, hfull, Measure.quasiMeasurePreserving_fst.ae (ordinary hL hF).2] with w ⟨X, hU⟩ F hm
  exact no_chain X F (fun i j hij k => hij (hm.2.1 (congrArg pt k))) hU

end CriticalFK.P1905
#print axioms CriticalFK.P1905.Gap6_of
