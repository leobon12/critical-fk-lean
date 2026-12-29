import CriticalFK.P475NCover
import CriticalFK.P475Kids
import CriticalFK.P475Rect

/-! P475: **the numeric tree**: on every event of the ancestors' length paths the branch at a jump address is like a critical cut whose size has the law
of the recorded length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (branchPath cutReadout CriticalBranch CornerPath Node RecursiveInput cutIndex freshTreeUniforms jumpSize recursiveInputLaw)
open S44 (levelLaw critLaw)

/-- The recorded length. -/
def nL (s c : ℝ) (a : List ℕ) (w : RecursiveInput) : ℝ := S44.nodeLength s c (w, default) a

theorem nL_snoc (s c : ℝ) (a : List ℕ) (k : ℕ) (w : RecursiveInput) : nL s c (a ++ [k]) w = jumpSize (branchPath (nX c a w)) k := by
  unfold nL S44.nodeLength nX
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]

theorem sim_int {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {D : Ω → S05.D} {l : Ω → ℝ} (mD : AEMeasurable D ν) (ml : AEMeasurable l ν)
    {F : S05.D → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ d, F d ∂ν.map D = ∫⁻ ω, F (D ω) ∂ν ∧ ∫⁻ d, F d ∂(ν.map l).bind (S05.K 2) = ∫⁻ ω, ∫⁻ d, F d ∂S05.K 2 (l ω) ∂ν := by
  have mk0 : Measurable fun l : ℝ => ∫⁻ d, F d ∂S05.K 2 l := (Measure.measurable_lintegral mF).comp meas_K
  exact ⟨lintegral_map' mF.aemeasurable mD, by rw [Measure.lintegral_bind meas_K.aemeasurable mF.aemeasurable, lintegral_map' mk0.aemeasurable ml]⟩

section Step
variable {c : ℝ} {a : List ℕ} {k : ℕ} {w : RecursiveInput}

theorem nF_take (h : w ∈ nF c a) (i : ℕ) : w ∈ nF c (a.take i) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨_, (jnode_take a v hv).2 i⟩

theorem nF_snoc : w ∈ nF c (a ++ [k]) ↔ w ∈ nF c a ∧ (S11.jumpChild (nX c a w) k).isSome := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨v0, n, -, h1, h2⟩ := jnode_split.1 hv
    refine ⟨Option.isSome_iff_exists.2 ⟨v0, h1⟩, ?_⟩
    rw [nX_some h1]
    obtain ⟨ch, hc, -⟩ := index_child h2
    rw [hc]; rfl
  · rintro ⟨h1, h2⟩
    obtain ⟨v0, h1⟩ := Option.isSome_iff_exists.1 h1
    rw [nX_some h1] at h2
    obtain ⟨ch, hc⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨n, hi, -⟩ := Option.bind_eq_some_iff.1 hc
    exact Option.isSome_iff_exists.2 ⟨v0 ++ [n], jnode_split.2 ⟨v0, n, rfl, h1, hi⟩⟩

/-- The disk of a node is the disk of the cut. -/
theorem nX_disk (h : w ∈ nF c (a ++ [k])) {ch : PinchDisk S05.D} (hc : S11.jumpChild (nX c a w) k = some ch) :
    (nX c (a ++ [k]) w).parent.disk = ch.disk := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨v0, n, rfl, h1, h2⟩ := jnode_split.1 hv
  obtain ⟨st, hst⟩ := jnode_some c a w v0 h1
  rw [nX_some h1] at hc
  obtain ⟨ch', hc', hn⟩ := index_child h2
  obtain rfl : ch = ch' := Option.some.inj (hc.symm.trans hc')
  rw [nbr_some c hst] at hn
  have h3 : nd byNum c w (v0 ++ [n]) = some (S44.childLaunch st ch (w.2.2 (v0 ++ [n]))) := by
    rw [nd_snoc, hst, Option.bind_some, show byNum st.branch n = some ch from hn]; rfl
  rw [nX_some hv, nbr_some c h3]; rfl

/-- The past of a child: the past of the node and the path of the node. -/
def join (a : List ℕ) (k : ℕ) (q : (Fin a.length → CornerPath) × CornerPath) (i : Fin (a ++ [k]).length) : CornerPath :=
  if h : i.val < a.length then q.1 ⟨i.val, h⟩ else q.2

theorem meas_join (a : List ℕ) (k : ℕ) : Measurable (join a k) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold join
  by_cases h : i.val < a.length
  · simp only [h, dite_true]; exact (measurable_pi_apply _).comp measurable_fst
  · simp only [h, dite_false]; exact measurable_snd

theorem nW_join (w : RecursiveInput) : nW c (a ++ [k]) w = join a k (nW c a w, branchPath (nX c a w)) := by
  funext i
  unfold join
  by_cases h : i.val < a.length
  · rw [dite_eq_left h]
    show branchPath (nX c ((a ++ [k]).take i.val) w) = branchPath (nX c (a.take i.val) w)
    rw [List.take_append_of_le_length h.le]
  · rw [dite_eq_right h]
    have e : i.val = a.length := by have := i.2; simp at this; omega
    show branchPath (nX c ((a ++ [k]).take i.val) w) = _
    rw [e, List.take_left']; rfl

end Step

/-- **The branches of the numeric tree.** -/
theorem ntree (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) {s : ℝ} (hs : 0 < s) (c : ℝ) (a : List ℕ) :
    ∀ B : Set (Fin a.length → CornerPath), MeasurableSet B →
      AEMeasurable (nL s c a) ((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)) ∧
      (∀ᵐ l ∂((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)).map (nL s c a), 0 < l) ∧
      Nd (((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)).map (nL s c a)) ((recursiveInputLaw s c).restrict (nF c a ∩ nW c a ⁻¹' B)) (nX c a) := by
  have hF := fin_K s
  have h0 : ∀ᵐ l ∂Measure.dirac s, 0 < l := (ae_dirac_iff measurableSet_Ioi).2 hs
  have fR : IsFiniteMeasure (recursiveInputLaw s c) := Lw_fin (μ := S05.K 2 s) (c := c)
  induction a using List.reverseRecOn with
  | nil =>
    intro B mB
    have eL : nL s c [] = fun _ => s := rfl
    refine ⟨by rw [eL]; exact aemeasurable_const, ?_, (ncover I hs c [] mB).nd I hc hL ?_⟩
    · rw [eL, Measure.map_const]
      exact Measure.ae_smul_measure h0 _
    · have e2 : (fun w => (nX c [] w).parent.disk) = (Prod.fst : RecursiveInput → S05.D) := rfl
      have e3 : (Lw (S05.K 2 s) c).map Prod.fst = S05.K 2 s := by
        have := level_prob c
        exact (measurePreserving_fst (μ := S05.K 2 s) (ν := (levelLaw c).prod freshTreeUniforms)).map_eq
      show Sim (((recursiveInputLaw s c).restrict _).map (nL s c [])) (((recursiveInputLaw s c).restrict _).map _)
      by_cases hB : (fun i => i.elim0) ∈ B
      · have e : nF c [] ∩ nW c [] ⁻¹' B = univ := eq_univ_of_forall fun w => ⟨rfl, by
          show nW c [] w ∈ B
          rw [show nW c [] w = fun i => i.elim0 from funext fun i => i.elim0]; exact hB⟩
        have pK := P101.K_prob P158.l44 (Or.inr rfl) hs
        have hu : recursiveInputLaw s c univ = 1 := by
          have := level_prob c
          show (S05.K 2 s).prod ((levelLaw c).prod freshTreeUniforms) univ = 1
          exact measure_univ
        rw [e, Measure.restrict_univ, eL, Measure.map_const, hu, one_smul, e2, show (recursiveInputLaw s c).map Prod.fst = S05.K 2 s from e3]
        have := sim_mix h0
        rwa [Measure.dirac_bind meas_K] at this
      · have e : nF c [] ∩ nW c [] ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun w hw => hB (by
          have h2 : nW c [] w ∈ B := hw.2
          rwa [show nW c [] w = fun i => i.elim0 from funext fun i => i.elim0] at h2)
        rw [e, Measure.restrict_empty, Measure.map_zero, Measure.map_zero]
        exact ⟨by simp, fun F _ => by simp⟩
  | append_singleton a k ih =>
    intro B mB
    set Qr := recursiveInputLaw s c with hR
    set F' := nF c (a ++ [k]) with hF'
    have C := ncover I hs c (a ++ [k]) mB
    have C1 := ncover I hs c (a ++ [k]) MeasurableSet.univ
    rw [preimage_univ, inter_univ] at C1
    have eL : nL s c (a ++ [k]) = fun w => jumpSize (branchPath (nX c a w)) k := funext fun w => nL_snoc s c a k w
    have sub : F' ⊆ nF c a := fun w hw => (nF_snoc.1 hw).1
    -- measurability on the event of the child
    have mP : AEMeasurable (fun w => branchPath (nX c a w)) (Qr.restrict F') := by
      have h := (ncover I hs c a MeasurableSet.univ).path I
      rw [preimage_univ, inter_univ] at h
      exact h.mono_measure (Measure.restrict_mono sub le_rfl)
    have mW : AEMeasurable (nW c a) (Qr.restrict F') := by
      refine aemeasurable_pi_iff.2 fun i => ?_
      have h := (ncover I hs c (a.take i.val) MeasurableSet.univ).path I
      rw [preimage_univ, inter_univ] at h
      exact h.mono_measure (Measure.restrict_mono (fun w hw => nF_take (sub hw) i.val) le_rfl)
    have mL : AEMeasurable (nL s c (a ++ [k])) (Qr.restrict F') := by rw [eL]; exact (P156.measurable_jumpSize k).comp_aemeasurable mP
    have mD : AEMeasurable (fun w => (nX c (a ++ [k]) w).parent.disk) (Qr.restrict F') := C1.disk
    -- rectangles
    have rect : ∀ (B0 : Set (Fin a.length → CornerPath)) (B1 : Set CornerPath), MeasurableSet B0 → MeasurableSet B1 →
        Sim ((Qr.restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1))).map (nL s c (a ++ [k])))
          ((Qr.restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1))).map fun w => (nX c (a ++ [k]) w).parent.disk) ∧
        ∀ᵐ l ∂(Qr.restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1))).map (nL s c (a ++ [k])), 0 < l := by
      intro B0 B1 m0 m1
      obtain ⟨-, p1, N⟩ := ih B0 m0
      have hsub : F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1) ⊆ nF c a ∩ nW c a ⁻¹' B0 := fun w hw => ⟨sub hw.1, hw.2.1⟩
      have e : (Qr.restrict (nF c a ∩ nW c a ⁻¹' B0)).restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1)) =
          Qr.restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1)) := Measure.restrict_restrict_of_subset hsub
      have hin : ∀ᵐ w ∂Qr.restrict (nF c a ∩ nW c a ⁻¹' B0), w ∈ nF c a ∩ nW c a ⁻¹' B0 := ae_restrict_mem₀ (ncover I hs c a m0).null
      have st := N.step (X' := nX c (a ++ [k])) (N.full I hc hL p1) (N.path I p1) k m1
        (F' := F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1))
        (hin.mono fun w hw => ⟨fun h => ⟨(nF_snoc.1 h.1).2, h.2.2⟩, fun h => ⟨nF_snoc.2 ⟨hw.1, h.1⟩, hw.2, h.2⟩⟩)
        (ae_of_all _ fun w hw ch hch => nX_disk hw.1 hch) (by
          rw [e]; exact mD.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      rw [e, ← eL] at st
      exact st
    have hE : nW c (a ++ [k]) ⁻¹' B = (fun w => (nW c a w, branchPath (nX c a w))) ⁻¹' (join a k ⁻¹' B) := by
      ext w; show nW c (a ++ [k]) w ∈ B ↔ join a k _ ∈ B; rw [nW_join]
    have hle : Qr.restrict (F' ∩ nW c (a ++ [k]) ⁻¹' B) ≤ Qr.restrict F' := Measure.restrict_mono inter_subset_left le_rfl
    have r1 := rect univ univ MeasurableSet.univ MeasurableSet.univ
    simp only [preimage_univ, inter_univ] at r1
    have f1 : ∀ᵐ w ∂Qr.restrict F', (nX c (a ++ [k]) w).parent.disk.1 = S04.diskState 2 (nX c (a ++ [k]) w).parent.disk.1.1 := ae_of_ae_map mD r1.1.form
    have f2 : ∀ᵐ w ∂Qr.restrict F', 0 < nL s c (a ++ [k]) w := ae_of_ae_map mL r1.2
    refine ⟨mL.mono_measure hle, (ae_map_iff (mL.mono_measure hle) measurableSet_Ioi).2 (ae_mono hle f2), C.nd I hc hL ⟨?_, fun F tF => ?_⟩⟩
    · exact (ae_map_iff (mD.mono_measure hle) measurableSet_form).2 (ae_mono hle f1)
    · obtain ⟨i1, i2⟩ := sim_int (mD.mono_measure hle) (mL.mono_measure hle) tF.meas
      refine i1.trans (Eq.trans ?_ i2.symm)
      have nul : ∀ {T : Set RecursiveInput}, NullMeasurableSet T (Qr.restrict F') → Qr.restrict (F' ∩ T) = (Qr.restrict F').restrict T := fun hT => by
        rw [Measure.restrict_restrict₀ hT, inter_comm]
      have mV : AEMeasurable (fun w => (nW c a w, branchPath (nX c a w))) (Qr.restrict F') := mW.prodMk mP
      rw [hE, nul (mV.nullMeasurableSet_preimage (meas_join a k mB))]
      refine rect_all mW mP (g1 := fun w => F (nX c (a ++ [k]) w).parent.disk) (g2 := fun w => ∫⁻ d, F d ∂S05.K 2 (nL s c (a ++ [k]) w))
        (fun w => tF.le _) (fun w => ?_) (fun B0 B1 m0 m1 => ?_) (meas_join a k mB)
      · refine (lintegral_mono tF.le).trans ?_
        rw [lintegral_one]; exact P101.K_le (Or.inr rfl) _
      · have hle2 : Qr.restrict (F' ∩ (nW c a ⁻¹' B0 ∩ (fun w => branchPath (nX c a w)) ⁻¹' B1)) ≤ Qr.restrict F' := Measure.restrict_mono inter_subset_left le_rfl
        obtain ⟨j1, j2⟩ := sim_int (mD.mono_measure hle2) (mL.mono_measure hle2) tF.meas
        have := (rect B0 B1 m0 m1).1.int F tF
        rw [j1, j2, nul ((mW.nullMeasurableSet_preimage m0).inter (mP.nullMeasurableSet_preimage m1))] at this
        exact this

end CriticalFK.P475
