import CriticalFK.P208LoopCollars
import CriticalFK.P201Loops

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10 P202 P209

/-- The canonical full layer uses the proved existence theorem with full
coupling uniqueness. It does not use the obsolete loop-soup statement. -/
theorem canonical_fullLayer_map {U : Window} (hU : IsDirichletDomain U) (c : ℝ) :
    TwoValuedMap U c (2 * heightGap) (2 * heightGap) (tv U c) := by
  have hp := heightGap_pos'
  exact (P201.U6_1a_new.2.1 U hU c _ _ (by positivity) (by positivity)
    (by linarith)).1

theorem canonical_pair_coupling {U : Window} (hU : IsDirichletDomain U) (c : ℝ) :
    TwoValuedCoupling U c (2 * heightGap) (2 * heightGap) (pairLaw U c) :=
  (canonical_fullLayer_map hU c).2

/-- The count in a fixed inner window is constant in the Gaussian fibre
of the revealed parent carpet, after restricting to loops in that carpet.
The local versions are chosen before the parent side and layer are read. -/
theorem side_carpet_loop_count_constant (hb : S10.U6_1b) (hl : S10.L6_2)
    (p q : Bool) {E : Set Wall} (hE : MeasurableSet E)
    (hfin : cam p (Prod.snd ⁻¹' E) < ∞) [IsFiniteMeasure (jl p E)]
    (H : Window) {D : Set Wall} (hD : MeasurableSet D)
    (hin : ∀ W ∈ D, W.loop.trace ⊆ onSphere H)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity q).restrict hD))] :
    ∃ K : Kernel (LocalAuxiliaryField H) Wall,
      (∀ᵐ J ∂auxiliaryLaw, (loopIntensity q).restrict hD J = K (localField H J)) ∧
      ∀ᵐ W ∂(jl p E).fst, ∀ (s : Side) (hHU : H ≤ sideWindow W s)
        (a b : ℝ) (P : Measure (Fld (sideWindow W s) × Layer)) [IsProbabilityMeasure P],
        TwoValuedCoupling (sideWindow W s) (W.datum s) a b P →
        ∀ᵐ A ∂P.map Prod.snd, ∃ ν : Measure Wall, IsFiniteMeasure ν ∧
          ∀ᵐ T ∂fibre (sideWindow W s) P A,
            ((realLocalCount hHU K).restrict
              (measurableSet_carpetLoopEvent (sideWindow W s) A)) T = ν := by
  obtain ⟨K, hK, hc⟩ := side_loop_count_collars hb hl p q hE hfin H hD hin
  refine ⟨K, hK, ?_⟩
  filter_upwards [hc, side_law hb p hE hfin Side.left] with W hW hv
  intro s hHU a b P _ hP
  apply fibre_carpet_loop_count_constant (sideWindow_adm hv.1 s)
    (sideWindow_nonempty hv.1 s) hP (realLocalCount hHU K)
  · rw [hP.2.1]
    exact (hW s hHU).1
  · intro F
    obtain ⟨L, hL⟩ := (hW s hHU).2 F
    refine ⟨H ⊓ oc F, inf_le_left.trans hHU,
      (fb_oc F).symm.mono inf_le_right subset_closure, L, ?_⟩
    rwa [hP.2.1]

end CriticalFK.P208
