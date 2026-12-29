import CriticalFK.P156Tree
import CriticalFK.P156Uniform
import CriticalFK.S07StatementsContinuations
import CriticalFK.S07StatementsTilingCanonical
import CriticalFK.S07RepairP156

/-! **Lemma 5.8b**: the bound over the generations, and the assembly. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open S07

variable {c s p : ℝ} {Q : Measure (RecursiveInput × ST3.LoopCollection)}

/-- The events of labels are null measurable, and the nodes exist on them. -/
lemma tree_nodes (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    NullMeasurableSet (Ng c a) Q ∧ ∀ᵐ w ∂Q.restrict (Ng c a), (jumpNode c w a).isSome := by
  induction a using List.reverseRecOn with
  | nil => rw [Ng_nil]; exact ⟨.univ, .of_forall fun w => rfl⟩
  | append_singleton a k ih =>
    obtain ⟨h1, h2, -⟩ := hT a _ (Ng_past c a) ih.2
    have hB : NullMeasurableSet {w | negativeJump (pth c a w) k} (Q.restrict (Ng c a)) :=
      (measurable_branchPath.comp_aemeasurable h1).nullMeasurable (measurableSet_negative k)
    rw [Ng_snoc]
    refine ⟨(nullMeasurableSet_restrict ih.1).1 hB, ?_⟩
    rw [← Measure.restrict_restrict₀ hB]
    refine (ae_restrict_iff'₀ hB).2 ?_
    filter_upwards [ih.2, h2] with w hw hM hneg
    obtain ⟨j, hj, -⟩ := hneg
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨n, ch, hn, -⟩ := cut_some hM.2 hj
    rw [jumpNode_snoc, hv, Option.bind_some, ← jumpBranch_some hv, hn]; rfl

lemma tree_law (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    AEMeasurable (fun w => jumpBranch c w a) (Q.restrict (Ng c a)) ∧
    (∀ᵐ w ∂Q.restrict (Ng c a),
      ((jumpBranch c w a).parent.disk.1.2.2 univ).toReal = nodeLength s c w a ∧
      MatchedJumps (jumpBranch c w a)) ∧
    (Q.restrict (Ng c a)).map (fun w => branchPath (jumpBranch c w a)) =
      (Q.restrict (Ng c a)).bind (fun w => uniformSplitLaw (nodeLength s c w a)) :=
  let h := hT a _ (Ng_past c a) (tree_nodes hT a).2
  ⟨h.1, h.2.1, h.2.2.1⟩

lemma good_ae (hT : TreeMarkedLaw s Q c) : ∀ᵐ w ∂Q, Good s c w := by
  refine ae_all_iff.2 fun a => ?_
  have h := (tree_nodes hT a).2.and (tree_law hT a).2.1
  exact (ae_restrict_iff'₀ (tree_nodes hT a).1).1 h

lemma aem_path (hT : TreeMarkedLaw s Q c) (a : List ℕ) : AEMeasurable (pth c a) (Q.restrict (Ng c a)) :=
  measurable_branchPath.comp_aemeasurable (tree_law hT a).1

lemma aem_length (hT : TreeMarkedLaw s Q c) (a : List ℕ) :
    AEMeasurable (fun w => nodeLength s c w a) (Q.restrict (Ng c a)) := by
  induction a using List.reverseRecOn with
  | nil => exact aemeasurable_const
  | append_singleton a k _ =>
    simp only [nodeLength_snoc]
    refine ((measurable_jumpSize k).comp_aemeasurable (aem_path hT a)).mono_measure ?_
    rw [Ng_snoc]
    exact Measure.restrict_mono inter_subset_right le_rfl

lemma length_pos (hs : 0 < s) (a : List ℕ) {w : RecursiveInput × ST3.LoopCollection}
    (hw : w ∈ Ng c a) : 0 < nodeLength s c w a := by
  induction a using List.reverseRecOn with
  | nil => exact hs
  | append_singleton a k _ =>
    rw [Ng_snoc] at hw
    have := (negative_lj _ _).1 hw.1
    rw [nodeLength_snoc, jumpSize_lj]; exact abs_pos.2 this.ne

/-- Mean power of the length of one label list. -/
def Tm (s c p : ℝ) (Q : Measure (RecursiveInput × ST3.LoopCollection)) (a : List ℕ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (nodeLength s c w a ^ p) ∂Q.restrict (Ng c a)

/-- One generation. -/
theorem children_le (h1 : L5_1) (hT : TreeMarkedLaw s Q c) (hs : 0 < s) (hp : 0 < p) (a : List ℕ) :
    ∑' k, Tm s c p Q (a ++ [k]) ≤ negativeMean p * Tm s c p Q a := by
  have hX := aem_path hT a
  have mφ : ∀ k : ℕ, Measurable fun v : CornerPath =>
      if negativeJump v k then ENNReal.ofReal (jumpSize v k ^ p) else 0 := fun k =>
    Measurable.ite (measurableSet_negative k) ((measurable_jumpSize k).pow_const p).ennreal_ofReal
      measurable_const
  have e1 : ∀ k, Tm s c p Q (a ++ [k]) = ∫⁻ w, (if negativeJump (pth c a w) k then
      ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ng c a) := by
    intro k
    have hB : NullMeasurableSet {w | negativeJump (pth c a w) k} (Q.restrict (Ng c a)) :=
      hX.nullMeasurable (measurableSet_negative k)
    unfold Tm
    rw [Ng_snoc, ← Measure.restrict_restrict₀ hB, ← lintegral_indicator₀ hB]
    refine lintegral_congr fun w => ?_
    rw [indicator_apply]; simp only [nodeLength_snoc]; rfl
  simp only [e1]
  have e0 : ∑' k, ∫⁻ w, (if negativeJump (pth c a w) k then
      ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ng c a) =
      ∫⁻ w, ∑' k, (if negativeJump (pth c a w) k then
        ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ng c a) :=
    (lintegral_tsum fun k => (mφ k).comp_aemeasurable hX).symm
  rw [e0]
  have e2 : ∀ v : CornerPath, ∑' k, (if negativeJump v k then ENNReal.ofReal (jumpSize v k ^ p) else 0) =
      offspringPower false p v := fun v => by simp [offspringPower]
  simp only [e2]
  rw [← lintegral_map' (measurable_offspring false p).aemeasurable hX]
  change ∫⁻ v, _ ∂(Q.restrict (Ng c a)).map (fun w => branchPath (jumpBranch c w a)) ≤ _
  rw [(tree_law hT a).2.2]
  refine (Measure.lintegral_bind ((measurable_uniform h1).comp_aemeasurable (aem_length hT a))
    (measurable_offspring false p).aemeasurable).trans_le ?_
  simp only [Function.comp_apply]
  have e3 : ∀ᵐ w ∂Q.restrict (Ng c a), ∫⁻ v, offspringPower false p v ∂uniformSplitLaw (nodeLength s c w a) =
      negativeMean p * ENNReal.ofReal (nodeLength s c w a ^ p) := by
    filter_upwards [ae_restrict_mem₀ (tree_nodes hT a).1] with w hw
    exact uniform_scale h1 hp false (length_pos hs a hw)
  rw [lintegral_congr_ae e3, lintegral_const_mul'' _
    ((aem_length hT a).pow_const p).ennreal_ofReal]
  exact le_rfl

/-- All label lists of one length. -/
theorem generation_total (h1 : L5_1) (hT : TreeMarkedLaw s Q c) [IsProbabilityMeasure Q] (hs : 0 < s)
    (hp : 0 < p) (n : ℕ) : ∑' a : {a : List ℕ // a.length = n}, Tm s c p Q a.1 ≤
      negativeMean p ^ n * ENNReal.ofReal (s ^ p) := by
  induction n with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : {a : List ℕ // a.length = 0}) fun a ha =>
      absurd (Subtype.ext (List.length_eq_zero_iff.1 a.2)) ha]
    simp [Tm, Ng_nil, nodeLength]
  | succ n ih =>
    have hne : ∀ a : {a : List ℕ // a.length = n + 1}, a.1 ≠ [] := fun a h => by
      have := a.2; rw [h] at this; simp at this
    set f : {a : List ℕ // a.length = n + 1} → {a : List ℕ // a.length = n} × ℕ := fun a =>
      (⟨a.1.dropLast, by rw [List.length_dropLast, a.2]; rfl⟩, a.1.getLast (hne a)) with hf
    have hinj : Function.Injective f := fun a b h => by
      have h1 := congrArg (fun q => q.1.1) h
      have h2 := congrArg Prod.snd h
      simp only [hf] at h1 h2
      refine Subtype.ext ?_
      rw [← List.dropLast_append_getLast (hne a), ← List.dropLast_append_getLast (hne b), h1, h2]
    calc ∑' a : {a : List ℕ // a.length = n + 1}, Tm s c p Q a.1
        = ∑' a, (fun q : {a : List ℕ // a.length = n} × ℕ => Tm s c p Q (q.1.1 ++ [q.2])) (f a) := by
          refine tsum_congr fun a => ?_
          simp only [hf, List.dropLast_append_getLast]
      _ ≤ ∑' q : {a : List ℕ // a.length = n} × ℕ, Tm s c p Q (q.1.1 ++ [q.2]) :=
          ENNReal.tsum_comp_le_tsum_of_injective hinj
            (fun q : {a : List ℕ // a.length = n} × ℕ => Tm s c p Q (q.1.1 ++ [q.2]))
      _ = ∑' a : {a : List ℕ // a.length = n}, ∑' k, Tm s c p Q (a.1 ++ [k]) :=
          ENNReal.tsum_prod (f := fun (a : {a : List ℕ // a.length = n}) k => Tm s c p Q (a.1 ++ [k]))
      _ ≤ ∑' a : {a : List ℕ // a.length = n}, negativeMean p * Tm s c p Q a.1 :=
          ENNReal.tsum_le_tsum fun a => children_le h1 hT hs hp a.1
      _ = negativeMean p * ∑' a : {a : List ℕ // a.length = n}, Tm s c p Q a.1 := ENNReal.tsum_mul_left
      _ ≤ negativeMean p * (negativeMean p ^ n * ENNReal.ofReal (s ^ p)) := by gcongr
      _ = _ := by ring

/-- The bound over the generations. -/
theorem generation_bound (h1 : L5_1) (hT : TreeMarkedLaw s Q c) [IsProbabilityMeasure Q] (hs : 0 < s)
    (hp : 0 < p) (n : ℕ) : ∫⁻ w, generationPower (recursiveTiling c w) p n ∂Q ≤
      negativeMean p ^ n * ENNReal.ofReal (s ^ p) := by
  calc _ ≤ ∫⁻ w, ∑' a : {a : List ℕ // a.length = n},
        (Ng c a.1).indicator (fun w => ENNReal.ofReal (nodeLength s c w a.1 ^ p)) w ∂Q :=
        lintegral_mono_ae ((good_ae hT).mono fun w hw => generation_le hw p n)
    _ = ∑' a : {a : List ℕ // a.length = n}, Tm s c p Q a.1 := by
        refine (lintegral_tsum fun a : {a : List ℕ // a.length = n} =>
          (aemeasurable_indicator_iff₀ (tree_nodes hT a.1).1).2
            ((aem_length hT a.1).pow_const p).ennreal_ofReal).trans ?_
        exact tsum_congr fun a => lintegral_indicator₀ (tree_nodes hT a.1).1 _
    _ ≤ _ := generation_total h1 hT hs hp n

/-- Lemma 5.8b, from the plain name of Proposition 5.7. -/
theorem L5_8b_canonical_of' (h1 : CriticalFK.S07.L5_1) (h2 : CriticalFK.S07.P5_7) :
    CriticalFK.S07.L5_8b_canonical := by
  intro p hp1 hp2 hd
  obtain ⟨a1, a2, a3, a4, a5⟩ := moment_bounds h1 hp1 hp2 hd
  refine ⟨a1, a2, a3, a4, a5, fun s c hs n => ?_⟩
  obtain ⟨hC, hT⟩ := h2.2.1 s c hs
  have := hC.1
  exact generation_bound h1 hT hs (by linarith) n

theorem L5_8b_canonical_of (h1 : CriticalFK.S07.L5_1) (h2 : CriticalFK.S07.P5_7_repaired) :
    CriticalFK.S07.L5_8b_canonical := L5_8b_canonical_of' h1 h2

end CriticalFK.P156

#print axioms CriticalFK.P156.L5_8b_canonical_of
