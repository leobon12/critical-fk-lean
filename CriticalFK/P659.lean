import CriticalFK.P659Transport
import CriticalFK.P659Joint
import CriticalFK.P84Ring
import CriticalFK.P70

/-! P659: the freely mixed pair is two independent capped-disk fans beside a ring. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P659
open I01 S03 S48 ST1

theorem readSeed_measurable
    (f : ∀ k, ST1.F (ST4.size k) → Flag (ST4.size k) → SeedKey) :
    Measurable (fun x : PalmSample => x.2.1.2 (f x.1 x.2.1.1.1 x.2.2)) := by
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have h : Measurable (fun z : ST1.F (ST4.size k) × Seeds => z.2 (f k z.1 t)) := by
    apply measurable_from_prod_countable_right
    intro M
    exact measurable_pi_apply (f k M t)
  exact h.comp (((sample_class_measurable (ST4.size k)).comp measurable_fst).prodMk measurable_snd)

theorem readTapes_measurable (hr : U3_ring) : Measurable (readTapes hr) := by
  apply measurable_pi_iff.mpr
  intro s
  apply measurable_pi_iff.mpr
  intro q
  exact readSeed_measurable (fun k M t => keys hr k M t (some s,q))

theorem readTapes_seed_law (hr : U3_ring) (k : ℕ) (y : Sample (ST4.size k)) (t : Flag (ST4.size k)) :
    seedsLaw.map (fun u => (readBit ⟨k,(y,u),t⟩,readTapes hr ⟨k,(y,u),t⟩)) =
      fairBit.prod (Measure.pi fun _ : Bool => seedsLaw) := by
  have h := sign_groups_law (keys_good hr k y.1 t).1
  rw [(keys_good hr k y.1 t).2.1] at h
  exact h

theorem readTapes_coupling_ae (hr : U3_ring) (P : ℝ) :
    ∀ᵐ v ∂(pairLaw P).map (fun x => (x,readCode x,readTapes hr x)),
      FanMatch v.1 v.2.1 v.2.2 := by
  apply (graph_embedding (readCode_measurable.prodMk (readTapes_measurable hr))).ae_map_iff.mpr
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (palmWeight_measurable P)).mpr
  exact Filter.Eventually.of_forall fun x hx => readTapes_match hr x (weight_support hx).1

theorem readTapes_joint_law (hr : U3_ring) {P : ℝ} (hP : 0<P) :
    (pairLaw P).map (fun x => (readBit x,readCode x,readTapes hr x)) =
      fairBit.prod ((mixedCode P).prod (Measure.pi fun _ : Bool => seedsLaw)) := by
  have : IsProbabilityMeasure (mixedCode P) := mixedCode_probability hr hP
  have : IsProbabilityMeasure seedsLaw := seeds_probability
  have : IsProbabilityMeasure fairBit := fairBit_probability
  have hG := readBit_measurable.prodMk (readTapes_measurable hr)
  have hCG := readCode_measurable.prodMk hG
  have hJ := pairLaw_independent hr hP (fun x => (readBit x,readTapes hr x)) hG
    (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw)) (readTapes_seed_law hr)
  calc
    _ = ((pairLaw P).map (fun x => (readCode x,readBit x,readTapes hr x))).map
        (fun v => (v.2.1,v.1,v.2.2)) := by
      rw [Measure.map_map (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)) hCG]
      rfl
    _ = ((mixedCode P).prod (fairBit.prod (Measure.pi fun _ : Bool => seedsLaw))).map
        (fun v => (v.2.1,v.1,v.2.2)) := by rw [hJ]
    _ = _ := swap_first_two _ _ _

theorem MixedCut_of_ring (hr : CriticalFK.S03.U3_ring) : CriticalFK.S48.MixedCut := by
  intro P hP
  have : IsProbabilityMeasure (pairLaw P) := pairLaw_probability hr hP
  let F : PalmSample → PalmSample × P191.CutCode × (Bool → Seeds) :=
    fun x => (x,readCode x,readTapes hr x)
  have hU := readTapes_measurable hr
  have hF : Measurable F := measurable_id.prodMk (readCode_measurable.prodMk hU)
  let Q := (pairLaw P).map F
  refine ⟨Q,(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance,?_,?_,?_⟩
  · dsimp only [Q]
    rw [Measure.map_map measurable_fst hF]
    exact Measure.map_id
  · change Q.map (fun v => (readBit v.1,v.2))=_
    dsimp only [Q]
    have hR : Measurable (fun v : PalmSample × P191.CutCode × (Bool → Seeds) =>
        (readBit v.1,v.2)) := (readBit_measurable.comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hR hF]
    exact readTapes_joint_law hr hP
  · simpa only [Q,F,FanMatch] using readTapes_coupling_ae hr P

/-- **T8.** Exact laws and simultaneous agreement of the two finite fan trees. -/
theorem MixedCut_of : CriticalFK.S48.MixedCut :=
  MixedCut_of_ring (P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of)

#print axioms MixedCut_of
end CriticalFK.P659
