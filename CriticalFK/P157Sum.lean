import CriticalFK.P156Main
import CriticalFK.P157Tree

/-! P157: mean powers of the lengths for all lists of jump labels. From place `m` on all labels
are labels of downward jumps. As P156Main, which has `m = 0`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P157
open S07 P156

variable {c s p : ℝ} {Q : Measure Smp} {m : ℕ}

/-- An allowed label at place `i`. -/
def Al (m i : ℕ) (v : CornerPath) (k : ℕ) : Prop := negativeJump v k ∨ (i < m ∧ positiveJump v k)

lemma measurableSet_al (m i k : ℕ) : MeasurableSet {v : CornerPath | Al m i v k} := by
  have h1 := measurableSet_negative k
  have h2 : MeasurableSet {v : CornerPath | positiveJump v k} := by
    simp only [positive_lj]; exact measurableSet_lt measurable_const (measurable_lj k)
  by_cases h : i < m
  · simp only [Al, h, true_and]; exact h1.union h2
  · simp only [Al, h, false_and, or_false]; exact h1

def Ev (c : ℝ) (m : ℕ) (a : List ℕ) : Set Smp := {w | ∀ i, (h : i < a.length) → Al m i (pth c (a.take i) w) a[i]}

lemma Ev_nil (c : ℝ) (m : ℕ) : Ev c m [] = univ := eq_univ_of_forall fun _ i h => absurd h (by simp)

lemma Ev_snoc (c : ℝ) (m : ℕ) (a : List ℕ) (k : ℕ) :
    Ev c m (a ++ [k]) = {w | Al m a.length (pth c a w) k} ∩ Ev c m a := by
  ext w
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · have := h a.length (by simp)
      simpa using this
    · have := h i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_or_ge i a.length with h | h
    · rw [List.take_append_of_le_length h.le, List.getElem_append_left h]; exact h2 i h
    · have : i = a.length := by simp at hi; omega
      subst this
      simpa using h1

lemma Ev_mono (c : ℝ) {m n : ℕ} (h : m ≤ n) (a : List ℕ) : Ev c m a ⊆ Ev c n a :=
  fun _ hw i hi => (hw i hi).imp id fun k => ⟨k.1.trans_le h, k.2⟩

/-- Beyond the end of the list the place `m` does not matter. -/
lemma Ev_all (c : ℝ) (m : ℕ) (a : List ℕ) (h : a.length ≤ m) : Ev c m a = Ev c a.length a := by
  refine Subset.antisymm (fun w hw i hi => (hw i hi).imp id fun k => ⟨hi, k.2⟩) (Ev_mono c h a)

lemma Ev_past (c : ℝ) (m : ℕ) (a : List ℕ) : MeasurableSet[ancestorJumpPast c a] (Ev c m a) := by
  refine ⟨{y | ∀ i, (h : i < a.length) → Al m i (y ⟨i, h⟩) a[i]}, ?_, rfl⟩
  simp only [ofPred_forall]
  refine .iInter fun i => .iInter fun h => ?_
  change MeasurableSet ((fun y : Fin a.length → CornerPath => y ⟨i, h⟩) ⁻¹' {v | Al m i v a[i]})
  exact measurable_pi_apply _ (measurableSet_al m i a[i])

lemma al_jump {i k : ℕ} {v : CornerPath} (h : Al m i v k) : ∃ j, jumpEnumeration v k = some j := by
  rcases h with ⟨j, hj, -⟩ | ⟨-, j, hj, -⟩ <;> exact ⟨j, hj⟩

lemma ev_nodes (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) :
    NullMeasurableSet (Ev c m a) Q ∧ ∀ᵐ w ∂Q.restrict (Ev c m a), (jumpNode c w a).isSome := by
  induction a using List.reverseRecOn with
  | nil => rw [Ev_nil]; exact ⟨.univ, .of_forall fun w => rfl⟩
  | append_singleton a k ih =>
    obtain ⟨h1, h2, -⟩ := hT a _ (Ev_past c m a) ih.2
    have hB : NullMeasurableSet {w | Al m a.length (pth c a w) k} (Q.restrict (Ev c m a)) :=
      (measurable_branchPath.comp_aemeasurable h1).nullMeasurable (measurableSet_al m _ k)
    rw [Ev_snoc]
    refine ⟨(nullMeasurableSet_restrict ih.1).1 hB, ?_⟩
    rw [← Measure.restrict_restrict₀ hB]
    refine (ae_restrict_iff'₀ hB).2 ?_
    filter_upwards [ih.2, h2] with w hw hM hneg
    obtain ⟨j, hj⟩ := al_jump hneg
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hw
    obtain ⟨n, ch, hn, -⟩ := cut_some hM.2 hj
    rw [jumpNode_snoc, hv, Option.bind_some, ← jumpBranch_some hv, hn]; rfl

lemma ev_law (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) :
    AEMeasurable (fun w => jumpBranch c w a) (Q.restrict (Ev c m a)) ∧
    (∀ᵐ w ∂Q.restrict (Ev c m a),
      ((jumpBranch c w a).parent.disk.1.2.2 univ).toReal = nodeLength s c w a ∧
      MatchedJumps (jumpBranch c w a)) ∧
    (Q.restrict (Ev c m a)).map (fun w => branchPath (jumpBranch c w a)) =
      (Q.restrict (Ev c m a)).bind (fun w => uniformSplitLaw (nodeLength s c w a)) ∧
    FullMarkedLaw (Q.restrict (Ev c m a)) (fun w => jumpBranch c w a) :=
  let h := hT a _ (Ev_past c m a) (ev_nodes hT m a).2
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

lemma ev_aem_path (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) : AEMeasurable (pth c a) (Q.restrict (Ev c m a)) :=
  measurable_branchPath.comp_aemeasurable (ev_law hT m a).1

lemma ev_aem_length (hT : TreeMarkedLaw s Q c) (m : ℕ) (a : List ℕ) :
    AEMeasurable (fun w => nodeLength s c w a) (Q.restrict (Ev c m a)) := by
  induction a using List.reverseRecOn with
  | nil => exact aemeasurable_const
  | append_singleton a k _ =>
    simp only [nodeLength_snoc]
    refine ((measurable_jumpSize k).comp_aemeasurable (ev_aem_path hT m a)).mono_measure ?_
    rw [Ev_snoc]
    exact Measure.restrict_mono inter_subset_right le_rfl

lemma ev_length_pos (hs : 0 < s) (a : List ℕ) {w : Smp} (hw : w ∈ Ev c m a) : 0 < nodeLength s c w a := by
  induction a using List.reverseRecOn with
  | nil => exact hs
  | append_singleton a k _ =>
    rw [Ev_snoc] at hw
    rw [nodeLength_snoc, jumpSize_lj]
    rcases hw.1 with h | ⟨-, h⟩
    · exact abs_pos.2 ((negative_lj _ _).1 h).ne
    · exact abs_pos.2 ((positive_lj _ _).1 h).ne'

/-- Mean power of the length of one label list. -/
def Mp (s c p : ℝ) (Q : Measure Smp) (m : ℕ) (a : List ℕ) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (nodeLength s c w a ^ p) ∂Q.restrict (Ev c m a)

def fac (p : ℝ) (m i : ℕ) : ℝ≥0∞ := negativeMean p + if i < m then positiveMean p else 0

/-- One generation. -/
theorem mp_children (h1 : L5_1) (hT : TreeMarkedLaw s Q c) (hs : 0 < s) (hp : 0 < p) (m : ℕ) (a : List ℕ) :
    ∑' k, Mp s c p Q m (a ++ [k]) ≤ fac p m a.length * Mp s c p Q m a := by
  have hX := ev_aem_path hT m a
  set ψ : CornerPath → ℝ≥0∞ := fun v => offspringPower false p v + if a.length < m then offspringPower true p v else 0 with hψ
  have mψ : Measurable ψ := by
    refine (measurable_offspring false p).add ?_
    split_ifs
    · exact measurable_offspring true p
    · exact measurable_const
  have mφ : ∀ k : ℕ, Measurable fun v : CornerPath =>
      if Al m a.length v k then ENNReal.ofReal (jumpSize v k ^ p) else 0 := fun k =>
    Measurable.ite (measurableSet_al m _ k) ((measurable_jumpSize k).pow_const p).ennreal_ofReal measurable_const
  have e1 : ∀ k, Mp s c p Q m (a ++ [k]) = ∫⁻ w, (if Al m a.length (pth c a w) k then
      ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ev c m a) := by
    intro k
    have hB : NullMeasurableSet {w | Al m a.length (pth c a w) k} (Q.restrict (Ev c m a)) :=
      hX.nullMeasurable (measurableSet_al m _ k)
    unfold Mp
    rw [Ev_snoc, ← Measure.restrict_restrict₀ hB, ← lintegral_indicator₀ hB]
    refine lintegral_congr fun w => ?_
    rw [indicator_apply]; simp only [nodeLength_snoc]; rfl
  simp only [e1]
  have e0 : ∑' k, ∫⁻ w, (if Al m a.length (pth c a w) k then
      ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ev c m a) =
      ∫⁻ w, ∑' k, (if Al m a.length (pth c a w) k then
        ENNReal.ofReal (jumpSize (pth c a w) k ^ p) else 0) ∂Q.restrict (Ev c m a) :=
    (lintegral_tsum fun k => (mφ k).comp_aemeasurable hX).symm
  rw [e0]
  have e2 : ∀ v : CornerPath, ∑' k, (if Al m a.length v k then ENNReal.ofReal (jumpSize v k ^ p) else 0) ≤ ψ v := by
    intro v
    have q1 : offspringPower false p v = ∑' k, if negativeJump v k then ENNReal.ofReal (jumpSize v k ^ p) else 0 := by
      simp [offspringPower]
    have q2 : offspringPower true p v = ∑' k, if positiveJump v k then ENNReal.ofReal (jumpSize v k ^ p) else 0 := by
      simp [offspringPower]
    simp only [hψ, q1, q2]
    by_cases h : a.length < m
    · rw [ite_eq_left h, ← ENNReal.tsum_add]
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases k1 : negativeJump v k
      · rw [ite_eq_left k1]; split_ifs <;> simp
      · by_cases k2 : positiveJump v k
        · rw [ite_eq_left k2]; split_ifs <;> simp
        · rw [ite_eq_right (by rintro (h | h); exacts [k1 h, k2 h.2])]; exact zero_le
    · rw [ite_eq_right h, add_zero]
      refine ENNReal.tsum_le_tsum fun k => ?_
      simp only [Al, h, false_and, or_false]; exact le_rfl
  refine (lintegral_mono fun w => e2 (pth c a w)).trans ?_
  rw [← lintegral_map' mψ.aemeasurable hX]
  change ∫⁻ v, _ ∂(Q.restrict (Ev c m a)).map (fun w => branchPath (jumpBranch c w a)) ≤ _
  rw [(ev_law hT m a).2.2.1]
  refine (Measure.lintegral_bind ((measurable_uniform h1).comp_aemeasurable (ev_aem_length hT m a))
    mψ.aemeasurable).trans_le ?_
  simp only [Function.comp_apply]
  have e3 : ∀ᵐ w ∂Q.restrict (Ev c m a), ∫⁻ v, ψ v ∂uniformSplitLaw (nodeLength s c w a) =
      fac p m a.length * ENNReal.ofReal (nodeLength s c w a ^ p) := by
    filter_upwards [ae_restrict_mem₀ (ev_nodes hT m a).1] with w hw
    have hl := ev_length_pos hs a hw
    simp only [hψ, fac]
    rw [lintegral_add_left (measurable_offspring false p), uniform_scale h1 hp false hl, add_mul]
    congr 1
    by_cases h : a.length < m
    · simp only [ite_eq_left h]; exact uniform_scale h1 hp true hl
    · simp [ite_eq_right h]
  rw [lintegral_congr_ae e3, lintegral_const_mul'' _
    ((ev_aem_length hT m a).pow_const p).ennreal_ofReal]
  exact le_rfl

end CriticalFK.P157
