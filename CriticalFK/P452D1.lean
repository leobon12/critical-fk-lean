import CriticalFK.P452Chain
import CriticalFK.P280Exponent

/-! P452: **`Q10_D1`**, the lengths of the chain `S41.D1`. The pair of lengths of a bead has the density `n₃` (`S41.Q3_density`, proved in P280),
so the lengths of the beads are a Poisson sequence with the intensity of the free chain. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452

theorem Q10_D1_of : CriticalFK.S42.Q10_D1 := by
  have mℓ := P280.measurable_sideLens 2
  refine ⟨mℓ.aemeasurable, fun F hF => ?_⟩
  obtain ⟨d1, d2, -⟩ := P280.Q3_density_of S41.beadWeight (Or.inr rfl) 2 P280.near_two'
  rw [show S41.beadWeight 2 = 2 ^ 2 - 1 by norm_num [S41.beadWeight]] at d1 d2
  have h3 : S41.beadDensity 2 (2 ^ 2 - 1) = fun p => S41.n3 p.1 p.2 := by
    funext p; unfold S41.n3; rw [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num]
  rw [h3] at d1 d2
  have sf := P280.bead_sf
  have sf' : SigmaFinite ((volume.restrict S41.quadrant).withDensity fun p => S41.n3 p.1 p.2) :=
    SigmaFinite.withDensity_of_ne_top (d2.mono fun p hp => hp.2.1.ne)
  let f : ℝ × HField → ℝ × L := Prod.map id (S41.sideLens 2)
  have mf : Measurable f := measurable_id.prodMap mℓ
  have e : ((volume.restrict (Ioi (0 : ℝ))).prod (S41.beadLaw 2 (2 ^ 2 - 1))).map f =
      (volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict S41.quadrant).withDensity fun p => S41.n3 p.1 p.2) := by
    rw [← Measure.map_prod_map _ _ measurable_id mℓ, Measure.map_id, d1]
  have mF : Measurable fun r : S42.LChain => F (Chain.mk r) := hF.comp Chain.measurable_mk
  have mF' : Measurable fun r : RawChain HField => F (Chain.mk (r.map (S41.sideLens 2))) := mF.comp (RawChain.measurable_map mℓ)
  have key : ∀ u : ℝ, ∫⁻ r, F (Chain.mk ((S41.upTo u r).map (S41.sideLens 2))) ∂S41.chainLaw 2 1 = ∫⁻ r, F (Chain.mk (S41.upTo u r)) ∂poissonSeq
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict S41.quadrant).withDensity fun p => S41.n3 p.1 p.2)) := fun u => by
    have h := poisson_image _ _ mf e (F := fun r => F (Chain.mk (S41.upTo u r))) (mF.comp (measurable_upTo' u))
      fun r s hrs => congrArg F (mk_same (same_upTo u hrs))
    rw [← h]
    refine lintegral_congr fun r => ?_
    rw [← upTo_map]; rfl
  have l1 : ∫⁻ r, F (Chain.mk (r.map (S41.sideLens 2))) ∂S41.D1 =
      ∫⁻ u in Ioi 0, ∫⁻ r, F (Chain.mk ((S41.upTo u r).map (S41.sideLens 2))) ∂S41.chainLaw 2 1 := by
    unfold S41.D1 S41.chainUpTo
    rw [lintegral_map mF' measurable_upTo]
    exact lintegral_prod (fun p : ℝ × RawChain HField => F (Chain.mk ((S41.upTo p.1 p.2).map (S41.sideLens 2)))) (mF'.comp measurable_upTo).aemeasurable
  have l2 : ∫⁻ r, F (Chain.mk r) ∂S42.freeChain S41.n3 = ∫⁻ u in Ioi 0, ∫⁻ r, F (Chain.mk (S41.upTo u r)) ∂poissonSeq
      ((volume.restrict (Ioi (0 : ℝ))).prod ((volume.restrict S41.quadrant).withDensity fun p => S41.n3 p.1 p.2)) := by
    unfold S42.freeChain
    rw [lintegral_map mF measurable_upTo]
    exact lintegral_prod (fun p : ℝ × S42.LChain => F (Chain.mk (S41.upTo p.1 p.2))) (mF.comp measurable_upTo).aemeasurable
  rw [l1, l2]
  exact lintegral_congr key

end CriticalFK.P452
