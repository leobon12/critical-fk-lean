import CriticalFK.P801RecoveryDefs
import CriticalFK.P205Level

/-! Normalize both spherical hierarchies in the same real representative.
These are samplewise statements; no measurability of that representative
or of the existential hierarchy witnesses is asserted or needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1014
open S10 P801

theorem isActualLevel_shift {h : PlaneField} {W : S10.Wall} {c : ℝ}
    (hW : W.Valid) (hc : IsActualLevel h W c) (j : ℤ) :
    IsActualLevel (shift h ((j : ℝ) * commonPeriod)) W
      (c + (j : ℝ) * commonPeriod) := by
  refine ⟨?_, fun s => ?_⟩
  · obtain ⟨i, hi⟩ := hc.1
    refine ⟨i + j, ?_⟩
    rw [hi, Int.cast_add]
    ring
  · have ht := P205.trace_shift (P205.sideChart_spec hW s).1 (hc.2 s)
      ((j : ℝ) * commonPeriod)
    convert ht using 1 <;> simp only [sideHeight] <;> ring

theorem actualLevel_shift {h : PlaneField} {W : S10.Wall}
    (hW : W.Valid) (hc : IsActualLevel h W (actualLevel h W)) (j : ℤ) :
    actualLevel (shift h ((j : ℝ) * commonPeriod)) W =
      actualLevel h W + (j : ℝ) * commonPeriod := by
  have ht := isActualLevel_shift hW hc j
  exact P205.level_unique (Classical.epsilon_spec ⟨_, ht⟩) ht

theorem realSideMean_shift {h : PlaneField} {W : S10.Wall}
    (hW : W.Valid) (hc : IsActualLevel h W (actualLevel h W)) (j : ℤ) (s : Side) :
    realSideMean (shift h ((j : ℝ) * commonPeriod)) W s =
      realSideMean h W s + (j : ℝ) * commonPeriod := by
  unfold realSideMean
  rw [actualLevel_shift hW hc]
  simp only [sideHeight]
  ring

def shiftHierarchy (D : JordanHierarchy) (d : ℝ) : JordanHierarchy where
  tree := D.tree
  height a := D.height a + d
  root_active := D.root_active
  jordan := D.jordan
  steps := by
    intro i s hs
    rcases D.steps i s hs with hl | hr
    · left; linarith
    · right; linarith
  finite_large := D.finite_large
  dense_children := D.dense_children
  shrink := D.shrink

theorem sideTree_shift {p : Bool} {h : PlaneField} {S : WallSystem}
    (hv : ValidSystem p S)
    (hl : ∀ W, Occurs S W → IsActualLevel h W (actualLevel h W))
    {W : S10.Wall} (hW : Occurs S W) {s : Side} {D : JordanHierarchy}
    (ht : SideTree h S W s D) (j : ℤ) :
    SideTree (shift h ((j : ℝ) * commonPeriod)) S W s
      (shiftHierarchy D ((j : ℝ) * commonPeriod)) := by
  refine ⟨ht.1, ?_, ?_, ht.2.2.2⟩
  · change D.height [] + (j : ℝ) * commonPeriod = _
    rw [ht.2.1, realSideMean_shift (hv.1 W hW).1 (hl W hW)]
  · intro a ha hactive
    obtain ⟨V, t, hV, hdom, hheight⟩ := ht.2.2.1 a ha hactive
    refine ⟨V, t, hV, hdom, ?_⟩
    change realSideMean _ V t = D.height a + (j : ℝ) * commonPeriod
    rw [realSideMean_shift (hv.1 V hV).1 (hl V hV), hheight]

theorem sphericalHierarchy_shift {p : Bool} {h : PlaneField} {S : WallSystem}
    (hv : ValidSystem p S) (hs : SphericalHierarchy h S) (j : ℤ) :
    SphericalHierarchy (shift h ((j : ℝ) * commonPeriod)) S := by
  refine ⟨?_, ?_⟩
  · intro W hW
    rw [actualLevel_shift (hv.1 W hW).1 (hs.1 W hW)]
    exact isActualLevel_shift (hv.1 W hW).1 (hs.1 W hW) j
  · intro W hW s
    obtain ⟨D, hD, hnull, hsign⟩ := hs.2 W hW s
    refine ⟨shiftHierarchy D ((j : ℝ) * commonPeriod),
      sideTree_shift hv hs.1 hW hD j, hnull, ?_⟩
    intro a ha σ hσ
    apply (hsign a ha σ hσ).mono
    rintro i ⟨hi, he⟩
    refine ⟨hi, ?_⟩
    change D.height (i :: a) + (j : ℝ) * commonPeriod =
      (D.height a + (j : ℝ) * commonPeriod) + σ * (2 * heightGap)
    linarith

/-- Changing the lift uses one integer for the entire hierarchy. -/
theorem sphericalHierarchy_of_realLift {p : Bool} {J : AuxiliaryField}
    {h k : PlaneField} {S : WallSystem} (hv : ValidSystem p S)
    (hh : IsRealLift J h) (hk : IsRealLift J k) (hs : SphericalHierarchy h S) :
    SphericalHierarchy k S := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.1 (hh.trans hk.symm)
  rw [hj]
  exact sphericalHierarchy_shift hv hs j

theorem preliminary_rep_hierarchy {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hg : FullSphereGibbs Q) :
    ∀ᵐ x ∂Q, SphericalHierarchy x.1.rep x.2 := by
  filter_upwards [hQ.2.2.1, hg.1] with x hv hx
  obtain ⟨h, hh, hs⟩ := hx
  exact sphericalHierarchy_of_realLift hv.1 hh
    (Lib.N21_2.reduce_rep commonPeriod_pos x.1) hs

/-- Identical physical sides have identical means in a common real lift.
The totalized actual-level selector is used only with its certificate. -/
theorem equal_side_mean {h : PlaneField} {S T : WallSystem}
    (hS : SphericalHierarchy h S) (hT : SphericalHierarchy h T)
    {W V : S10.Wall} (hW : Occurs S W) (hV : Occurs T V)
    {s t : Side} (he : W.side s = V.side t) :
    realSideMean h W s = realSideMean h V t := by
  have hchart : sideChart W s = sideChart V t := by
    simp only [sideChart, he]
  have hw := (hS.1 W hW).2 s
  rw [hchart] at hw
  exact P205.trace_unique hw ((hT.1 V hV).2 t)

/-- Both marginal hierarchies in the actual product use the same lift. -/
theorem product_rep_hierarchies {p : Bool} {Q R : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) (hR : PreliminaryCoupling p R)
    (hgQ : FullSphereGibbs Q) (hgR : FullSphereGibbs R)
    (K L : Kernel AuxiliaryField WallSystem)
    [IsMarkovKernel K] [IsMarkovKernel L]
    (hK : auxiliaryLaw.compProd K = Q) (hL : auxiliaryLaw.compProd L = R) :
    ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
      SphericalHierarchy x.1.rep x.2.1 ∧ SphericalHierarchy x.1.rep x.2.2 := by
  have hleft := preliminary_rep_hierarchy hQ hgQ
  have hright := preliminary_rep_hierarchy hR hgR
  rw [← hK] at hleft
  rw [← hL] at hright
  exact (P206.ae_conditional_product_left (η := L) hleft).and
    (P206.ae_conditional_product_right (κ := K) hright)

end CriticalFK.P1014
