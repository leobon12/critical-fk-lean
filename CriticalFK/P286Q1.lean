import CriticalFK.P286Main

/-! P286, 27: **Q1**, from `Q3_chain` alone. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow chainWeight disksLaw chainLaw rate chainBy weldInt Q3_chain disksUpTo)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve}

theorem full (Q : Q3_chain) (h : NearBelow γ) : ∃ G, Full γ G := by
  obtain ⟨G, h1, h2, h3, -, h4⟩ := ae_geo h
  exact ⟨G, ⟨⟨h, (cu_pos h).1, (cu_pos h).2, h1, h2, h4 (cu_pos h).1 (cu_pos h).2⟩, h3, Q⟩⟩

theorem upTo_disks (γ : ℝ) : disksUpTo γ = ((volume.restrict (Ioi (0 : ℝ))).prod (disksLaw γ)).map fun p => Sk04.upTo p.1 p.2 := by
  unfold S41.disksUpTo
  congr 1; funext p; exact s41_up p.1 p.2

/-- The sectors of almost every initial part are read by `SS`. -/
theorem Full.sect (H : Full γ G) : (fun r => (sector γ 0 r, sector γ 1 r)) =ᵐ[disksUpTo γ] SS γ G := by
  have := H.toSetup.walk.prob
  have mu : Measurable fun p : ℝ × RawChain (Dec hWin 1) => Sk04.upTo p.1 p.2 := meas_upTo₂
  have h1 : ∀ᵐ r ∂disksUpTo γ, Dom G r := by
    rw [upTo_disks]
    refine (ae_map_iff mu.aemeasurable (meas_dom H.meas)).2 ?_
    refine (Measure.ae_prod_iff_ae_ae (mu (meas_dom H.meas))).2 (.of_forall fun u => H.geo.mono fun r hr => ?_)
    exact hr.dom.part (part_upTo u r)
  exact h1.mono fun r hr => (ite_eq_left hr).symm

theorem Q1_of (Q : S41.Q3_chain) : S41.Q1 := fun γ h => by
  obtain ⟨G, H⟩ := full Q h
  have hs := H.sect
  have mS := meas_SS (γ := γ) H.meas H.geom
  have mu : Measurable fun p : ℝ × RawChain (Dec hWin 1) => Sk04.upTo p.1 p.2 := meas_upTo₂
  obtain ⟨a1, a2⟩ := H.A_mem
  obtain ⟨g1, g2⟩ := H.grn_mem
  refine ⟨⟨_, mS, hs⟩, (A₀ γ)⁻¹ * grn γ G, ENNReal.mul_pos (ENNReal.inv_ne_zero.2 a2) g1.ne', ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 a1) g2.lt_top, fun F hF => ?_⟩
  rw [← lint_Wd hF, mul_assoc, ← H.final hF, ← mul_assoc, ENNReal.inv_mul_cancel a1.ne' a2, one_mul]
  refine (lintegral_congr_ae (hs.mono fun r hr => congrArg F hr)).trans ?_
  unfold Nd
  have m1 : Measurable fun r => F (SS γ G r) := hF.comp mS
  have m2 : Measurable fun p : ℝ × RawChain (Dec hWin 1) => Up γ G p.1 p.2 := mS.comp mu
  rw [upTo_disks, lintegral_map m1 mu, lintegral_map hF m2]
  rfl

end CriticalFK.P286
