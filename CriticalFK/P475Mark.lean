import CriticalFK.P475NTree
import CriticalFK.P475JTree
import CriticalFK.P475Final

/-! P475: **`S44.R_marked`**, the laws at the nodes of the recursive coupling. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (branchPath cutReadout CriticalBranch MatchedJumps CornerPath Node RecursiveInput jumpSize recursiveInputLaw)
open S44 (levelLaw critLaw)

variable {s c : ℝ}

/-- The disk of the root has the prescribed length. -/
theorem root_len (hs : 0 < s) : ∀ᵐ d ∂S05.K 2 s, per d = s := by
  have h := P91.sampled_good hs (P101.disk_good P158.l44 (Or.inr rfl) hs)
  filter_upwards [h] with d hd
  unfold per
  rw [show ((d.1.2.2 : Measure ℂ) univ) = ENNReal.ofReal s from hd.1.2.1]
  exact ENNReal.toReal_ofReal hs.le

/-- **The disk of a node has the recorded length.** -/
theorem node_len (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hs : 0 < s) (a : List ℕ) :
    ∀ᵐ w ∂(recursiveInputLaw s c).restrict (nF c a), per (nX c a w).parent.disk = nL s c a w := by
  have hF := fin_K s
  induction a using List.reverseRecOn with
  | nil =>
    have := level_prob c
    refine ae_restrict_of_ae ?_
    exact (Measure.quasiMeasurePreserving_fst (μ := S05.K 2 s) (ν := (levelLaw c).prod S07.freshTreeUniforms)).ae (root_len hs)
  | append_singleton a k _ =>
    obtain ⟨-, p1, N⟩ := ntree I hc hL hs c a univ MeasurableSet.univ
    rw [preimage_univ, inter_univ] at p1 N
    have sub : nF c (a ++ [k]) ⊆ nF c a := fun w hw => (nF_snoc.1 hw).1
    have C1 := ncover I hs c (a ++ [k]) MeasurableSet.univ
    rw [preimage_univ, inter_univ] at C1
    obtain ⟨m, Y, -, -, -, -, hY⟩ := N.out
    have hle : (recursiveInputLaw s c).restrict (nF c (a ++ [k])) ≤ (recursiveInputLaw s c).restrict (nF c a) := Measure.restrict_mono sub le_rfl
    filter_upwards [ae_mono hle N.reg, ae_mono hle hY, ae_restrict_mem₀ C1.null] with w h1 h2 h3
    obtain ⟨ch, hch⟩ := Option.isSome_iff_exists.1 (nF_snoc.1 h3).2
    rw [nX_disk h3 hch, nL_snoc]
    obtain ⟨n, hi, hn⟩ := Option.bind_eq_some_iff.1 hch
    obtain ⟨j, hj, ch', hn', t1, t2⟩ := fit_iff.1 (cutIndex_iff.1 hi).1
    obtain rfl : ch = ch' := Option.some.inj (hn.symm.trans hn')
    obtain ⟨x, -, -, e⟩ := child_per (p := Y w) (n := n) (ch := ch) (by rw [← h2]; exact hn)
    rw [← e]
    obtain ⟨b, b1, -, b3, -⟩ := h1.1.1 n ch hn
    have hb : b = j.2 := by
      have h5 := b1.trans t2
      cases b <;> cases hj2 : j.2 <;> rw [hj2] at h5 <;> first | rfl | exact absurd h5 (by decide)
    rw [b3, hb, t1]
    unfold jumpSize; rw [hj]

/-- **`S44.R_marked`**, from the two equations for the texts of the definitions. -/
theorem marked_two (lengthReadout_two : LengthReadoutTwo) (outside : P463.Outside) (I : Inp) (hc : S44.Q17_clock) (hR : S44.R_coupling) : S44.R_marked := by
  intro s c hs a A mA hA
  have hQ := (hR s c hs).2.1
  set Q := S44.recursiveCoupling s c with hQ0
  obtain ⟨B, mB, rfl⟩ := mA
  have eB : (fun w : RecursiveInput × ST3.LoopCollection => fun k : Fin a.length => branchPath (S44.jumpBranch c w (a.take k.val))) ⁻¹' B =
      Prod.fst ⁻¹' (nW c a ⁻¹' B) := rfl
  rw [eB] at hA ⊢
  have hL := lengthReadout_two
  have hF := fin_K s
  have fR : IsFiniteMeasure (recursiveInputLaw s c) := Lw_fin (μ := S05.K 2 s) (c := c)
  obtain ⟨m1, p1, N⟩ := ntree I hc hL hs c a B mB
  have hf : MeasurePreserving (Prod.fst : RecursiveInput × ST3.LoopCollection → RecursiveInput) Q (recursiveInputLaw s c) := ⟨measurable_fst, hQ⟩
  have nW0 : NullMeasurableSet (nF c a ∩ nW c a ⁻¹' B) (recursiveInputLaw s c) := (ncover I hs c a mB).null
  have eA : Q.restrict (Prod.fst ⁻¹' (nW c a ⁻¹' B)) = Q.restrict (Prod.fst ⁻¹' (nF c a ∩ nW c a ⁻¹' B)) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [ae_imp_of_ae_restrict hA] with w hw
    exact propext ⟨fun h => ⟨hw h, h⟩, fun h => h.2⟩
  have hr : MeasurePreserving (Prod.fst : RecursiveInput × ST3.LoopCollection → RecursiveInput) (Q.restrict (Prod.fst ⁻¹' (nF c a ∩ nW c a ⁻¹' B)))
      ((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)) := by
    obtain ⟨T, -, mT, hT⟩ := nW0.exists_measurable_superset_ae_eq
    rw [← Measure.restrict_congr_set hT, ← Measure.restrict_congr_set (hf.quasiMeasurePreserving.preimage_ae_eq hT)]
    exact hf.restrict_preimage mT
  rw [eA]
  have hP : Nd _ _ (fun w : RecursiveInput × ST3.LoopCollection => S44.jumpBranch c w a) := N.pull hr
  have hle : (recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B) ≤ (recursiveInputLaw s c).restrict (nF c a) := Measure.restrict_mono inter_subset_left le_rfl
  have hl := hr.quasiMeasurePreserving.ae (ae_mono hle (node_len I hc hL hs a))
  refine ⟨hP.aem outside I p1, ?_, ?_, hP.full I hc hL p1, hP.past I hc hL p1⟩
  · filter_upwards [hl, hP.reg] with w h1 h2 using ⟨h1, h2.1⟩
  · rw [hP.path_law I hc hL p1]
    have mu := P156.measurable_uniform P149.L5_1_of
    have m2 : AEMeasurable (fun w : RecursiveInput × ST3.LoopCollection => S44.nodeLength s c w a) (Q.restrict (Prod.fst ⁻¹' (nF c a ∩ nW c a ⁻¹' B))) :=
      AEMeasurable.comp_quasiMeasurePreserving (g := nL s c a) m1 hr.quasiMeasurePreserving
    ext V mV
    have mu' : Measurable fun l => S07.uniformSplitLaw l V := (Measure.measurable_coe mV).comp mu
    have m4 : AEMeasurable (fun w : RecursiveInput × ST3.LoopCollection => S07.uniformSplitLaw (S44.nodeLength s c w a))
        (Q.restrict (Prod.fst ⁻¹' (nF c a ∩ nW c a ⁻¹' B))) := mu.comp_aemeasurable m2
    rw [Measure.bind_apply mV mu.aemeasurable, Measure.bind_apply mV m4, lintegral_map' mu'.aemeasurable m1]
    have m3 : AEMeasurable (fun w => S07.uniformSplitLaw (nL s c a w) V) ((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)) := mu'.comp_aemeasurable m1
    rw [← hr.map_eq] at m3 ⊢
    exact lintegral_map' m3 measurable_fst.aemeasurable

end CriticalFK.P475
