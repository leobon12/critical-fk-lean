import CriticalFK.P228Interval
import CriticalFK.P228Circle
import CriticalFK.S44Bridge
import CriticalFK.S44Glue
import CriticalFK.P149CornerLaw
import CriticalFK.P100Signs
import CriticalFK.P112Pinch
import CriticalFK.S07GlueTransfer
import CriticalFK.S11StatementsBirths
import CriticalFK.S07StatementsContinuations

/-! U6.birthAttachments, geometry: almost every sample is good. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P228
open S07 S11

/-- The homeomorphism of L5.5d makes the contour map continuous. -/
theorem contour_of_model {b : CriticalBranch} (h : ∃ A : AuxiliaryModel (branchPath b),
    TangentConfiguration (branchPath b) A ∧ PrimeSideModel (branchPath b) A ∧
    MooreDecomposition (branchPath b) A ∧
    ∃ F : AuxiliaryQuotient (branchPath b) A ≃ₜ AuxiliarySphere,
      (∀ u, F (auxiliaryProjection (branchPath b) A (A.occurrence u)) =
        OnePoint.some (occurrenceImage b u)) ∧
      ExactContacts b ∧ CompletedSimpleTrunk b ∧ JumpGeometry b) : ContourContinuous b := by
  obtain ⟨A, -, hA, -, F, hF, -⟩ := h
  intro a
  rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
  have e : (OnePoint.some ∘ fun r : Icc (0 : ℝ) (contourEnd (branchPath b) a) =>
      occurrenceImage b (occ _ a r.1 r.2)) = fun r => F (auxiliaryProjection (branchPath b) A
        (A.sideMap a (primePoint (branchPath b) a r.1))) := by
    funext r
    have := hA.2.2.1 (occ _ a r.1 r.2)
    change A.sideMap a (primePoint (branchPath b) a r.1) = _ at this
    rw [this, hF]; rfl
  rw [e]
  refine F.continuous.comp ((show Continuous (auxiliaryProjection (branchPath b) A) from continuous_quotient_mk').comp ?_)
  refine (hA.2.1 a).comp_continuous (by unfold primePoint; fun_prop) fun r => ?_
  rw [mem_closedBall_zero_iff, primePoint, Complex.norm_exp_ofReal_mul_I]

/-- The marked parent of the critical cut. -/
theorem ae_parent (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ d ∂S05.J 2 z, Parent d z := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := P91.sampled_good (γ := 2) hs (((hL _ hs).2.1).mono fun d hd => hd.1)
  change ∀ᵐ d ∂(S04.sampledRootLaw 2 (z.1 + z.2)).map
    (fun p => (p, S04.boundaryLabel p.1.2.2 p.2 (z.1 / (z.1 + z.2)))), Parent d z
  have hm := P91.measurable_mark (z.1 / (z.1 + z.2))
  have hset : MeasurableSet {d : S05.MarkedD | Parent d z} := by
    have e : {d : S05.MarkedD | Parent d z} = {d | S04.CircleLength d.1.1.2.2 (z.1 + z.2)} ∩
        ({d | d.1.2 ∈ S04.boundaryCircle} ∩
          {d | d.2 = S04.boundaryLabel d.1.1.2.2 d.1.2 (z.1 / (z.1 + z.2))}) := by
      ext d
      exact ⟨fun h => ⟨h.length, h.source, h.target⟩,
        fun h => ⟨hz.1, hz.2, h.1, h.2.1, h.2.2⟩⟩
    rw [e]
    refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
    · exact (measurable_fst.fst.snd.snd : Measurable fun d : S05.MarkedD => d.1.1.2.2)
        (P91.measurableSet_circleLength _)
    · exact measurable_fst.snd P91.measurableSet_circle
    · exact measurableSet_eq_fun measurable_snd ((hm.snd).comp measurable_fst)
  rw [ae_map_iff hm.aemeasurable hset]
  exact h.mono fun q hq => ⟨hz.1, hz.2, hq.1, hq.2, rfl⟩

lemma Parent.marks {d : S05.MarkedD} {z : ℝ × ℝ} (P : Parent d z) : P112.Marks d := by
  refine ⟨P.source, P.target_mem, fun k => ?_⟩
  have ht := P.total
  have h0 : 0 < z.1 / (z.1 + z.2) := div_pos P.left ht
  have h1 := P91.turn_label ht P.length P.source
    ⟨h0.le, (div_lt_one ht).2 (by linarith [P.right])⟩
  rw [← P.target, ← k] at h1
  have h2 : S04.turn d.1.2 d.1.2 = 0 := by
    simp [S04.turn, div_self (P91.circle_ne P.source)]
  rw [h2, P91.cdf_zero] at h1
  exact h0.ne h1

/-- Almost every critical cut is a good sample. -/
theorem ae_start (h53 : P5_3) (hcurve : S44.Q16_curve) (h51 : L5_1)
    (hcrit : S44.CritMap_exists) (hL : S04.L4_4_limit) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) :
    ∀ᵐ p ∂cutLaw z, Start p z := by
  have hs : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have h := h53 (z.1 + z.2) (z.1 / (z.1 + z.2)) hs (div_pos hz.1 hs)
    ((div_lt_one hs).2 (by linarith [hz.2]))
  have ez : ((z.1 + z.2) * (z.1 / (z.1 + z.2)), (z.1 + z.2) * (1 - z.1 / (z.1 + z.2))) = z := by
    refine Prod.ext ?_ ?_ <;> simp only <;> field_simp
    ring
  simp only [ez] at h
  obtain ⟨hread, hlaw, hev⟩ := h
  have hprob : IsProbabilityMeasure (cutLaw z) := hlaw.1
  have hbp : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (cutLaw z) :=
    measurable_branchPath.comp_aemeasurable hread.1
  obtain ⟨hQ, hreg, -⟩ := h51.2 z hz
  have c1 : ∀ᵐ v ∂cornerLaw z, CornerRegular v ∧ v.2.val 0 = z ∧ DipsAtStart v := by
    filter_upwards [hreg, hQ.2.2.1, ae_dips h51 hz] with v a b c using ⟨a, b.1, c⟩
  rw [← hlaw.2.1] at c1
  have c2 := ae_of_ae_map hbp c1
  have hsf := S44.critLaw_prob
  have c3 : ∀ᵐ p ∂cutLaw z, P103.Tame p.2 ∧ p.2.full 0 = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (p := fun g => P103.Tame g ∧ g.full 0 = 0)
      ((S44.critLaw_gen hcrit).mono fun _ h => ⟨h.tame, h.full0⟩)
  have c4 : ∀ᵐ p ∂cutLaw z, Parent p.1 z :=
    Measure.quasiMeasurePreserving_fst.ae (ae_parent hL hz)
  have c5 : ∀ᵐ p ∂cutLaw z, ContourContinuous (cutReadout 2 p) := by
    have hc := hcurve (Measure.dirac z) (S44.splitLaw_dirac hz)
    rw [S44.cutMix_dirac] at hc
    filter_upwards [hc] with p hp a
    have h := continuousOn_iff_continuous_domRestrict.1 (hp.2.2.2 a).2
    exact h.congr fun r => by
      dsimp only [Set.domRestrict, S09.branchPoint]
      split_ifs with hr
      · rfl
      · exact (hr r.property).elim
  have c6 := ae_child hL hread.1 hlaw.2.2.2.1 (hev.mono fun p hp => hp.2.2.2.2.1)
  filter_upwards [hev, c2, c3, c4, c5, c6] with p a1 a2 a3 a4 a5 a6
  exact { marks := a4.marks, tame := a3.1, start := a3.2, regular := a2.1, exact_contacts := a1.1
          polarity := a1.2.1, simple := a1.2.2.1, jumps := a1.2.2.2.1, matched := a1.2.2.2.2.1
          contour := a5, child := fun n c hc => (a6 n c hc).length, parent := a4
          init := fun a => by simp only [sidePath]; rw [a2.2.1], dips := a2.2.2 }

/-- **U6.birthAttachments, geometry.** From P5.3 (readout, marked jump law, contacts,
polarity, simple trunk, child boundaries, matched jumps) and P5.7 (the branch in the field
has the law of the cut); continuity of the contour from Q16_curve; the raw law from L5.1 (proved by P149);
the generating trace from CritMap_exists; L4.4. -/
theorem U6_birthAttachments_geometry_of (h1 : CriticalFK.S07.P5_3) (h2 : CriticalFK.S07.P5_7)
    (h3 : CriticalFK.S44.Q16_curve)
    (h5 : CriticalFK.S44.CritMap_exists) (h6 : CriticalFK.S04.L4_4_limit) :
    CriticalFK.S11.U6_birthAttachments_geometry := by
  intro z hz c
  exact (h2.1 z hz c).ae_branchInField (R := fun b => ∀ k ch, b.exploration.offspring k = some ch →
      b.exploration.geometry.trunk ch.time = ch.root ∧
      (ch.positive = true → ∀ t < ch.time,
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (ch.positive = false → ∀ t > ch.time, (t : ℝ≥0∞) < b.exploration.lifetime →
        b.exploration.geometry.trunk t ∉ closure (ch.chart '' IGBlueprint.D)) ∧
      (0 < b.parent.boundary (originalTargets ch) →
        ∃ I, inheritedInterval b ch = some I ∧ InheritedIntervalSpec b ch I))
    ((ae_start h1 h3 P149.L5_1_of h5 h6 hz).mono fun p hp => geometry_of_start hp)

end CriticalFK.P228

#print axioms CriticalFK.P228.U6_birthAttachments_geometry_of
