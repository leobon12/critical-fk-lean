import CriticalFK.P227Sampled
import CriticalFK.P227Order
import CriticalFK.P227Density
import CriticalFK.P227AnchorPrefix

/-! P6.14 refinement clause: the records of the experiment are those of one disk
fan in the chart of the caller, and two lists over one base are equally dense. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P227
open S11

theorem closure_D : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 :=
  closure_ball _ one_ne_zero

theorem continuous_chart_embed (q : QuantumChart) : Continuous q.embed :=
  q.chart.continuous.comp continuous_closedRetraction

theorem callerMap {d : DepthReader} {b : ComparisonBase} {s n : ℕ}
    (hv : ValidQuantumChart d b s n) : CallerMap (b.quantum s n).sphereMap where
  cont := by
    rw [N78Ray.closure_disc]
    rintro _ ⟨z, _, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have he : 𝓝 (pt z) = map pt (𝓝 z) := (OnePoint.isOpenEmbedding_coe.map_nhds_eq z).symm
    unfold ContinuousAt
    rw [he, tendsto_map'_iff]
    exact (continuous_chart_embed _).tendsto z
  inj := by
    rw [N78Ray.closure_disc]
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    exact congrArg _ (hv.2.1 (closure_D ▸ hz) (closure_D ▸ hw) he)
  isOpen := by
    obtain ⟨R, -, hR⟩ := hv.1
    rw [hR.2.2.1.image_eq]; exact hR.2.1.1

theorem callerRegion_eq (w : ComparisonSample) (s n : ℕ) :
    callerRegion w s n = (w.1.quantum s n).sphereMap '' disc := by
  unfold callerRegion disc
  rw [image_image]; rfl

theorem inverse_embed {q : QuantumChart} (h : InjOn q.embed (closure IGBlueprint.D)) {y : ℂ}
    (hy : ‖y‖ = 1) : q.inverse (q.embed y) = y :=
  h.leftInvOn_invFunOn (closure_D ▸ mem_closedBall_zero_iff.2 hy.le)

theorem fanPortion_eq {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) (hE : ∀ j, Ends ((w.2 s n).1, (w.2 s n).2 j)) (j : ℕ) :
    fanPortion d w s n (targetPoint w s n j) =
      (fan0 (w.2 s n) (field0 d w.1 s n) j).map (w.1.quantum s n).sphereMap := by
  unfold fanPortion targetPoint
  dsimp only
  rw [inverse_embed hv.2.1 (hE j).2.1, branch_shift (hE j)]
  rfl

theorem callerChart_eq {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) (hE : ∀ j, Ends ((w.2 s n).1, (w.2 s n).2 j)) (j : ℕ) :
    callerChart w s n (targetPoint w s n j) =
      (w.1.quantum s n).sphereMap ∘ discChord (w.2 s n).1 ((w.2 s n).2 j) := by
  unfold callerChart targetPoint
  rw [inverse_embed hv.2.1 (hE j).2.1]
  exact congrArg _ (S10.chordChart_disc (hE j).1 (hE j).2.1)

/-- The exterior records of the experiment are those of the disk fan. -/
theorem exterior_link {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) (hE : ∀ j, Ends ((w.2 s n).1, (w.2 s n).2 j))
    (K : Set Sph) (V U : Window) (A : List DirectedPortion) :
    (targetReadout d w s n K V U A).exteriorPortions =
      exteriorRecords (w.1.quantum s n).sphereMap (w.2 s n).1 (w.2 s n).2
        (fan0 (w.2 s n) (field0 d w.1 s n)) K V A := by
  ext r
  refine exists_congr fun j => and_congr Iff.rfl ?_
  dsimp only
  rw [fanPortion_eq hv hE, callerChart_eq hv hE, callerRegion_eq]

theorem representative_link {d : DepthReader} {w : ComparisonSample} {s n : ℕ} {P : ℕ → Curve}
    (hP : ∀ j, fanPortion d w s n (targetPoint w s n j) = P j) {a : DirectedPortion}
    (h : ∃ j, UsesAnchor (P j) a) :
    anchorRepresentative d w s n a = targetPoint w s n (anchorIndex P a) := by
  have hf : P = fun j => fanPortion d w s n (targetPoint w s n j) := funext fun j => (hP j).symm
  subst hf
  unfold anchorRepresentative anchorIndex
  rw [dite_eq_left h, dite_eq_left h]

/-- The anchor prefixes of the experiment are those of the disk fan. -/
theorem prefix_link {d : DepthReader} {w : ComparisonSample} {s n : ℕ}
    (hv : ValidQuantumChart d w.1 s n) (hE : ∀ j, Ends ((w.2 s n).1, (w.2 s n).2 j))
    (K : Set Sph) (V U : Window) (A : List DirectedPortion) (i j : ℕ) :
    (targetReadout d w s n K V U A).anchorPrefix i j =
      match A[i]?, A[j]? with
      | some a, some b => anchorRecord (w.1.quantum s n).sphereMap (w.2 s n).1 (w.2 s n).2
          (fan0 (w.2 s n) (field0 d w.1 s n)) K V A a b
      | _, _ => [] := by
  have hP := fanPortion_eq hv hE
  unfold targetReadout
  dsimp only
  cases A[i]? with
  | none => rfl
  | some a =>
    cases A[j]? with
    | none => rfl
    | some b =>
      dsimp only
      unfold anchorRecord
      simp only [hP]
      by_cases hc : (∃ j, UsesAnchor ((fan0 (w.2 s n) (field0 d w.1 s n) j).map
          (w.1.quantum s n).sphereMap) a) ∧ ∃ j, UsesAnchor ((fan0 (w.2 s n)
          (field0 d w.1 s n) j).map (w.1.quantum s n).sphereMap) b
      · rw [ite_eq_left hc, ite_eq_left hc, representative_link hP hc.1,
          representative_link hP hc.2, hP, hP, callerChart_eq hv hE, callerRegion_eq]
      · rw [ite_eq_right hc, ite_eq_right hc]

/-- Two lists over one base: the old one is dense at the points of the new one. -/
theorem dense_of_mass {s n : ℕ} {D : Set (QuantumChart × ℂ)} {b : ComparisonBase} {o y : ℕ → ℂ}
    (ho : ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, o k ∈ O ∧ (b.quantum s n, o k) ∈ D) ↔ seedMass s n D O b ≠ 0))
    (hy : ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, y k ∈ O ∧ (b.quantum s n, y k) ∈ D) ↔ seedMass s n D O b ≠ 0))
    (j : ℕ) (hj : (b.quantum s n, y j) ∈ D) {O : Set ℂ} (hO : O ∈ 𝓝 (y j)) :
    ∃ k, o k ∈ O ∧ (b.quantum s n, o k) ∈ D := by
  obtain ⟨B, hB, hyB, hBO⟩ :=
    (TopologicalSpace.isBasis_countableBasis ℂ).mem_nhds_iff.1 hO
  obtain ⟨k, hk, hkD⟩ := (ho B hB).2 ((hy B hB).1 ⟨j, hyB, hj⟩)
  exact ⟨k, hBO hk, hkD⟩

/-- **P6.14, refinement clause**, from the critical disk (its boundary measure is
diffuse with full support) and the crosscuts of Lemma 6.5. -/
theorem P6_14_refinement_of (h44 : S04.L4_4_limit) (h65 : S10.L6_5_crosscuts) :
    S11.P6_14_refinement := by
  intro d _ K U p q P hP R _ hold hnew buffers
  have m1 : Measurable (Prod.fst : ComparisonSample × (ℕ → EndpointArray) → ComparisonSample) :=
    measurable_fst
  have m2 : ∀ j, Measurable fun w : ComparisonSample × (ℕ → EndpointArray) =>
      ((w.1.1, w.2 j) : ComparisonSample) := fun j =>
    measurable_fst.fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
  let D : ℕ → Set (QuantumChart × ℂ) := fun i => {x | x.1.embed x.2 ∉ onSphere (buffers i)}
  have hop : ∀ V : Window, MeasurableSet (onSphere V) := fun V =>
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ V.isOpen).measurableSet
  have hD : ∀ i, MeasurableSet (D i) := fun i => (measurable_chart_embed (hop _)).compl
  have hvalid : ∀ᵐ w ∂ R, ∀ s n, Present d w.1.1 s n → ValidQuantumChart d w.1.1 s n :=
    (ae_of_ae_map m1.aemeasurable (ae_base hold hP.2.2.2.1)).mono fun w hw => hw.2.2
  have hfan : ∀ᵐ w ∂ R, ∀ j s n, Present d w.1.1 s n → ‖(w.2 j s n).2 0‖ = 1 →
      FanProp (w.2 j s n) (field0 d w.1.1 s n) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_of_ae_map (m2 j).aemeasurable (sampled_fan h44 h65 hP (hnew j) s n)
  have o1 : ∀ᵐ w ∂ R, ∀ i s n, ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, (w.1.2 s n).2 k ∈ O ∧ (w.1.1.quantum s n, (w.1.2 s n).2 k) ∈ D i) ↔
        seedMass s n (D i) O w.1.1 ≠ 0) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_of_ae_map m1.aemeasurable (ae_targets hold s n (hD i))
  have o2 : ∀ᵐ w ∂ R, ∀ s n, ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, (w.1.2 s n).2 k ∈ O ∧ (w.1.1.quantum s n, (w.1.2 s n).2 k) ∈ univ) ↔
        seedMass s n univ O w.1.1 ≠ 0) :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_of_ae_map m1.aemeasurable (ae_targets hold s n MeasurableSet.univ)
  have n1 : ∀ᵐ w ∂ R, ∀ j i s n, ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, (w.2 j s n).2 k ∈ O ∧ (w.1.1.quantum s n, (w.2 j s n).2 k) ∈ D i) ↔
        seedMass s n (D i) O w.1.1 ≠ 0) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_of_ae_map (m2 j).aemeasurable (ae_targets (hnew j) s n (hD i))
  have n2 : ∀ᵐ w ∂ R, ∀ j s n, ∀ O ∈ TopologicalSpace.countableBasis ℂ,
      ((∃ k, (w.2 j s n).2 k ∈ O ∧ (w.1.1.quantum s n, (w.2 j s n).2 k) ∈ univ) ↔
        seedMass s n univ O w.1.1 ≠ 0) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun s => ae_all_iff.2 fun n =>
      ae_of_ae_map (m2 j).aemeasurable (ae_targets (hnew j) s n MeasurableSet.univ)
  filter_upwards [hvalid, hfan, o1, o2, n1, n2] with w hvalid hfan o1 o2 n1 n2
  intro j href i s n anchors hpres hanch
  obtain ⟨hsrc, hrange, hcirc⟩ := href s n
  have hv := hvalid s n hpres
  have hF := callerMap hv
  have hnorm : ∀ k, ‖(w.2 j s n).2 k‖ = 1 := fun k => by
    simpa [S04.boundaryCircle] using (hcirc _ ⟨k, rfl⟩).1
  have hfp := hfan j s n hpres (hnorm 0)
  have hdisk := hfp.disk
  have hEn : ∀ k, Ends ((w.2 j s n).1, (w.2 j s n).2 k) := hfp.1.ends
  have hEo : ∀ k, Ends ((w.1.2 s n).1, (w.1.2 s n).2 k) := fun k => by
    obtain ⟨l, hl⟩ := hrange ⟨k, rfl⟩
    rw [← hl, ← hsrc]; exact hEn l
  have hsub : ∀ k, ∃ l, (w.2 j s n).2 l = (w.1.2 s n).2 k ∧
      fan0 (w.2 j s n) (field0 d w.1.1 s n) l = fan0 (w.1.2 s n) (field0 d w.1.1 s n) k := by
    intro k
    obtain ⟨l, hl⟩ := hrange ⟨k, rfl⟩
    exact ⟨l, hl, by unfold fan0; rw [hl, hsrc]⟩
  have hreg := callerRegion_eq w.1 s n
  have hsource := targetReadout_source d w.1.1 w.1.2 (w.2 j) s n (pt '' K) (buffers i) U anchors
    hsrc.symm
  have hin : ∀ a ∈ anchors, markerPoint a ∈ (w.1.1.quantum s n).sphereMap '' disc ∧
      a.finish ∈ (w.1.1.quantum s n).sphereMap '' disc := fun a ha => by
    rw [← hreg]
    exact ⟨(hanch a ha).2.2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
      (hanch a ha).2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  refine ⟨hsource.1, hsource.2.1, ?_, ?_⟩
  · have e1 := exterior_link (w := w.1) hv hEo (pt '' K) (buffers i) U anchors
    have e2 := exterior_link (w := (w.1.1, w.2 j)) hv hEn (pt '' K) (buffers i) U anchors
    refine e1.trans (Eq.trans ?_ e2.symm)
    dsimp only
    rw [← hsrc]
    exact exteriorRecords_refine hF hdisk hsub (pt '' K) (buffers i) anchors
      (fun a ha => (hin a ha).1) fun k hk O hO =>
        dense_of_mass (o1 i s n) (n1 j i s n) k hk hO
  · funext i' j'
    have e1 := prefix_link (w := w.1) hv hEo (pt '' K) (buffers i) U anchors i' j'
    have e2 := prefix_link (w := (w.1.1, w.2 j)) hv hEn (pt '' K) (buffers i) U anchors i' j'
    refine e1.trans (Eq.trans ?_ e2.symm)
    dsimp only
    rw [← hsrc]
    cases ha : anchors[i']? with
    | none => rfl
    | some a =>
      cases hb : anchors[j']? with
      | none => rfl
      | some b =>
        exact anchorRecord_refine hF hdisk hsub (fun k O hO => by
          obtain ⟨l, hl, -⟩ := dense_of_mass (o2 s n) (n2 j s n) k (mem_univ _) hO
          exact ⟨l, hl⟩) (pt '' K) (buffers i) anchors
          (hin a (List.mem_of_getElem? ha)).2 (hin b (List.mem_of_getElem? hb)).2

end CriticalFK.P227
#print axioms CriticalFK.P227.P6_14_refinement_of
