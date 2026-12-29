import CriticalFK.P932Plan
import CriticalFK.P1037Select
import CriticalFK.P766JAe
import CriticalFK.P157Marks
import CriticalFK.P229Match

/-! P998, part 2: the canonical roots of the selected cut disks, their measurability, and the
rectangle tests of their joint law with the length path. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P998
open S07

variable {ι : Type} {z : ℝ × ℝ} {c : ℝ} {pick : CornerPath → ι → ℝ≥0 × S07.Side} {A : Set CornerPath}

abbrev brc (c : ℝ) (w : P474.FieldInput) : CriticalBranch := S44.branchInField w.1 c w.2

/-- The canonical root of the disk cut at the selected jump. -/
def cutRoot (c : ℝ) (pick : CornerPath → ι → ℝ≥0 × S07.Side) (w : P474.FieldInput) (i : ι) : S05.D :=
  P107.root 2 ((jumpComponent (brc c w) (pick (P474.inputPath c w) i).1
    (pick (P474.inputPath c w) i).2).elim ((0, 0, 0), 0) (·.disk))

theorem full_field (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    FullMarkedLaw (signedInputLaw z c) (brc c) := by
  have e := (ht.2.2 z hz c).2
  exact P766.J.full_map (f := S44.signedSample c) (X := cutReadout 2) (ht.2.2 z hz c).1
    (by rw [e]; exact (P474.cuttingLaw h hz).1.1) (by rw [e]; exact (P474.cuttingLaw h hz).2.1.2.2.2.1)

theorem path_law (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    (signedInputLaw z c).map (P474.inputPath c) = cornerLaw z := by
  have e := (ht.2.2 z hz c).2
  have H := (P474.cuttingLaw h hz).2.1.2.1
  have m := (P474.cuttingLaw h hz).1.1
  rw [← e] at H m
  exact (AEMeasurable.map_map_of_aemeasurable (measurable_branchPath.comp_aemeasurable m)
    (ht.2.2 z hz c).1).symm.trans H

theorem aem_path (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ) :
    AEMeasurable (P474.inputPath c) (signedInputLaw z c) :=
  measurable_branchPath.comp_aemeasurable (P474.branch_aemeasurable ht h hz c)

theorem fork_path (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (hA : MeasurableSet A) :
    (P474.forkInput z c A).map (P474.inputPath c) = (cornerLaw z).restrict A := by
  rw [P474.forkInput, ← path_law ht h hz c]
  exact (Measure.restrict_map_of_aemeasurable (aem_path ht h hz c) hA).symm

theorem aem_root [Fintype ι] (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (hp : Measurable pick) : AEMeasurable (cutRoot c pick) (signedInputLaw z c) := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  have hj : Measurable fun b : CriticalBranch => pick (branchPath b) i :=
    (measurable_pi_iff.1 hp i).comp measurable_branchPath
  have hm := (P107.measurable_root 2).comp
    (P1037.disk_selected_meas (X := CriticalBranch) measurable_id hj (d := fun _ => ((0, 0, 0), 0)) measurable_const)
  exact hm.comp_aemeasurable (P474.branch_aemeasurable ht h hz c)

/-- The cut disk of a selected jump exists and is good. -/
theorem ae_cut (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (hA : MeasurableSet A) (hJ : ∀ v ∈ A, ∀ i, IsJump v (pick v i)) :
    ∀ᵐ w ∂P474.forkInput z c A, P474.inputPath c w ∈ A ∧ ∀ i, ∃ ch,
      jumpComponent (brc c w) (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2 = some ch ∧
        P107.Ok ch.disk := by
  have hM : ∀ᵐ w ∂signedInputLaw z c, MatchedJumps (brc c w) :=
    (P474.signed_good ht h hz c).mono fun w hw => hw.2.2.2.2.2.2.1
  have hO := P231.ae_child_test (P474.branch_aemeasurable ht h hz c) (full_field ht h hz c) hM
    P157.measurable_okTest P157.okTest_invariant P157.okTest_le
    fun l hl => P157.kernel_okTest P474.disk_limit hl
  have hN := (aem_path ht h hz c).nullMeasurable hA
  refine (ae_restrict_iff'₀ hN).2 ?_
  filter_upwards [hM, hO] with w hm ho hw
  refine ⟨hw, fun i => ?_⟩
  obtain ⟨ch, hc⟩ := P229.component_some hm (hJ _ hw i)
  obtain ⟨n, hn, -⟩ := P229.component_mem hc
  refine ⟨ch, hc, by_contra fun k => ?_⟩
  simpa [P157.okTest, k] using ho n ch hn

theorem cutRoot_some {w : P474.FieldInput} {i : ι} {ch : S05.PinchDisk S05.D}
    (hc : jumpComponent (brc c w) (pick (P474.inputPath c w) i).1 (pick (P474.inputPath c w) i).2 = some ch) :
    cutRoot c pick w i = P107.root 2 ch.disk := by
  unfold cutRoot; rw [hc]; rfl

/-- The law of the canonical root of a fresh disk with the perimeter of the selected jump. -/
def rootLaw (pick : CornerPath → ι → ℝ≥0 × S07.Side) (v : CornerPath) (i : ι) : Measure S05.D :=
  (S05.K 2 |sideJump v (pick v i).2 (pick v i).1|).map (P107.root 2)

theorem measurable_rootLaw (hp : Measurable pick) (i : ι) : Measurable fun v => rootLaw pick v i := by
  have hq : Measurable fun v => pick v i := measurable_pi_iff.1 hp i
  have h3 : ∀ a, Measurable fun v : CornerPath => sideJump v a (pick v i).1 := fun a =>
    (P156.measurable_sideJump a).comp (measurable_id.prodMk hq.fst)
  have h4 : (fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1) =
      fun v => if (pick v i).2 = .left then sideJump v .left (pick v i).1
        else sideJump v .right (pick v i).1 := by
    funext v
    rcases h5 : (pick v i).2 with _ | _ <;> simp
  have h6 : Measurable fun v : CornerPath => sideJump v (pick v i).2 (pick v i).1 := by
    rw [h4]
    exact Measurable.ite (hq.snd (measurableSet_singleton _)) (h3 _) (h3 _)
  exact (Measure.measurable_map _ (P107.measurable_root 2)).comp
    ((P101.measurable_K (Or.inr rfl)).comp h6.abs)

/-- **Rectangle tests of the joint law of the path and the canonical roots.** -/
theorem rect [Fintype ι] (ht : S44.Q13_transport) (h : S44.P5_3) (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (hp : Measurable pick) (hi : ∀ v, Function.Injective (pick v)) (hA : MeasurableSet A)
    (hJ : ∀ v ∈ A, ∀ i, IsJump v (pick v i)) (B : Set CornerPath) (hB : MeasurableSet B)
    (S : ι → Set S05.D) (hS : ∀ i, MeasurableSet (S i)) :
    P474.forkInput z c A (P474.inputPath c ⁻¹' B ∩ cutRoot c pick ⁻¹' univ.pi S) =
      ∫⁻ v in B, ∏ i, rootLaw pick v i (S i) ∂(cornerLaw z).restrict A := by
  let e := Fintype.equivFin ι
  let f : ι → S05.D → ℝ≥0∞ := fun i d => (S i).indicator 1 (P107.root 2 d)
  have hf : ∀ i, Measurable (f i) := fun i =>
    (measurable_one.indicator (hS i)).comp (P107.measurable_root 2)
  have hfi : ∀ i, S05.RootInvariant 2 (f i) := fun i d d' g a1 a2 a3 a4 a5 a6 a7 =>
    congrArg ((S i).indicator 1) (P107.root_inv 2 d d' g a1 a2 a3 a4 a5 a6 a7)
  have hf1 : ∀ i d, f i d ≤ 1 := fun i d => indicator_le_self' (fun _ _ => zero_le) _
  have hBA := hB.inter hA
  have mp := aem_path ht h hz c
  have mR := aem_root ht h hz c hp
  have H := full_field ht h hz c (Fintype.card ι) (fun v k => pick v (e.symm k))
    (Measurable.of_eval fun k => measurable_pi_iff.1 hp _)
    (fun v => (hi v).comp e.symm.injective) (fun k => f (e.symm k)) (fun k => hf _) (fun k => hfi _)
    (fun k => hf1 _) (B ∩ A) hBA fun v hv k => hJ v hv.2 _
  have hN : NullMeasurableSet (P474.inputPath c ⁻¹' B) ((signedInputLaw z c).restrict (P474.inputPath c ⁻¹' A)) :=
    mp.restrict.nullMeasurable hB
  have r1 : (signedInputLaw z c).restrict ((fun w => branchPath (brc c w)) ⁻¹' (B ∩ A)) =
      (P474.forkInput z c A).restrict (P474.inputPath c ⁻¹' B) := (Measure.restrict_restrict₀ hN).symm
  have hT : NullMeasurableSet (cutRoot c pick ⁻¹' univ.pi S)
      ((P474.forkInput z c A).restrict (P474.inputPath c ⁻¹' B)) :=
    (mR.restrict.restrict).nullMeasurable (MeasurableSet.univ_pi hS)
  rw [r1] at H
  have hL : ∫⁻ w in P474.inputPath c ⁻¹' B, ∏ k, branchJumpPayload (brc c w)
      (pick (branchPath (brc c w)) (e.symm k)) (f (e.symm k)) ∂P474.forkInput z c A =
      P474.forkInput z c A (P474.inputPath c ⁻¹' B ∩ cutRoot c pick ⁻¹' univ.pi S) := by
    rw [inter_comm, ← Measure.restrict_apply₀ hT, ← lintegral_indicator_one₀ hT]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_cut ht h hz c hA hJ)] with w hw
    rw [e.symm.prod_comp fun i => branchJumpPayload (brc c w) (pick (branchPath (brc c w)) i) (f i)]
    have e1 : ∀ i, branchJumpPayload (brc c w) (pick (branchPath (brc c w)) i) (f i) =
        (S i).indicator 1 (cutRoot c pick w i) := by
      intro i
      obtain ⟨ch, hc, -⟩ := hw.2 i
      have hc' : S05.cutAt (brc c w).exploration (pick (branchPath (brc c w)) i).1
          (toBool (pick (branchPath (brc c w)) i).2) = some ch := hc
      rw [cutRoot_some hc]
      simp only [branchJumpPayload, S05.jumpPayload, hc', f]
    simp only [e1]
    by_cases hm : cutRoot c pick w ∈ univ.pi S
    · rw [indicator_of_mem (show w ∈ cutRoot c pick ⁻¹' univ.pi S from hm)]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (hm i trivial) _
    · rw [indicator_of_notMem (show w ∉ cutRoot c pick ⁻¹' univ.pi S from hm)]
      obtain ⟨i, hi⟩ : ∃ i, cutRoot c pick w i ∉ S i := by simpa [mem_univ_pi] using hm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  have hg : Measurable fun v => ∏ i, rootLaw pick v i (S i) :=
    Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (hS i)).comp (measurable_rootLaw hp i)
  have mp' : AEMeasurable (P474.inputPath c) (P474.forkInput z c A) := mp.restrict
  rw [← hL, H, ← fork_path ht h hz c hA, Measure.restrict_map_of_aemeasurable mp' hB,
    lintegral_map' hg.aemeasurable mp'.restrict]
  refine lintegral_congr fun w => ?_
  rw [e.symm.prod_comp fun i => branchJumpKernel (brc c w) (pick (branchPath (brc c w)) i) (f i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [rootLaw, Measure.map_apply (P107.measurable_root 2) (hS i),
    ← lintegral_indicator_one ((P107.measurable_root 2) (hS i))]
  rfl

end CriticalFK.P998
#print axioms CriticalFK.P998.rect
