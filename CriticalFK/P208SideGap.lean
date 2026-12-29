import CriticalFK.P208GapCollars
import CriticalFK.P208LocalNoise
import CriticalFK.P208CountDensity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10 P202 P209

/-- The local loop count in a parent side admits a measurable relative-lift
mark and local marked versions off every rational compact set. All identities
hold before observing the canonical layer of that side. -/
theorem side_gap_count_collars (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ⊤) [IsFiniteMeasure (jl p E)]
    (H : Window) {B : Set Wall} (hB : MeasurableSet B)
    (hin : ∀ W ∈ B, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hB))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hB J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s),
        ∃ G : Fld (sideWindow W s) × Wall → ℝ, ∃ hG : Measurable G,
          (∀ᵐ x ∂(lk p E W).compProd (realLiftCount q hB),
            G (restrictField (sideWindow W s) x.1, x.2) = realWallGap x.1 x.2) ∧
          ∀ F : Finset (ℕ × ℕ),
            ∃ L : Kernel (Fld (H ⊓ oc F)) (Wall × ℝ), IsSFiniteKernel L ∧
              ∀ᵐ T ∂gffLaw (sideWindow W s) (fun _ => W.datum s),
                ((markCount (finitePart (realLocalCount hHU K)) hG).restrict
                  (measurable_fst (measurableSet_inside (oc F)))) T =
                    L (restrictField (H ⊓ oc F) T) := by
  obtain ⟨K, hK, hc⟩ := side_loop_count_collars hb hl p q hE hfin H hB hin
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, ae_wall_field_of hb p hfin hK,
    ae_realLiftCount_good hb p q hfin hB,
    ae_all_iff.2 (fun s => side_law hb p hE hfin s)] with W hW hk hv hs
  intro s hHU
  have hk' : ∀ᵐ T ∂lk p E W,
      realLiftCount q hB T = finitePart (realLocalCount hHU K)
        (restrictField (sideWindow W s) T) := by
    filter_upwards [hk] with T hT
    apply finitePart_congr
    change ((loopIntensity q).restrict hB) (reduceField commonPeriod T) =
      K (reduceField commonPeriod (restrictField H (restrictField (sideWindow W s) T)))
    rw [← localField_reduce_restrict H (sideWindow W s) hHU T]
    exact hT
  have hlocal : ∀ F : Finset (ℕ × ℕ), ∃ L : Kernel (Fld (H ⊓ oc F)) Wall,
      IsSFiniteKernel L ∧ ∀ᵐ T ∂(lk p E W).map (restrictField (sideWindow W s)),
        ((finitePart (realLocalCount hHU K)).restrict (measurableSet_inside (oc F))) T =
          L (restrictField (H ⊓ oc F) T) := by
    intro F
    obtain ⟨L, he⟩ := (hW s hHU).2 F
    refine ⟨finitePart L, inferInstance, ?_⟩
    rw [(hs s).2]
    exact finitePart_local_restrict _ _ _ _ (hW s hHU).1 he
  obtain ⟨G, hG, hg, hloc⟩ := realWallGap_marked_collars hHU (lk p E W)
    (realLiftCount q hB) (finitePart (realLocalCount hHU K)) hk' hv.1
    (hv.2.mono fun x hx => ⟨hx.1, hin x.2 hx.2.1, hx.2.2⟩) hlocal
  refine ⟨G, hG, hg, ?_⟩
  simpa only [(hs s).2] using hloc

end CriticalFK.P208
