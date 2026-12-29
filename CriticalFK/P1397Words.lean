import CriticalFK.P577Plan
import CriticalFK.P1262Word
import CriticalFK.P1263Product
import CriticalFK.P509Words

/-! P1397: the two primitive main blocks at a fixed base are read from the raw word; blocks of
well separated levels are independent, and one pair of blocks has the law of the reference. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
namespace CriticalFK.P1397
open I01 S08 P577

section Product
variable {ι X : Type*} [Fintype ι] [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
  (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

/-- The function `F` depends only on the coordinates in `I`. -/
def DependsOnly {β : Type*} (F : (ι → X) → β) (I : Finset ι) : Prop :=
  ∀ v w, (∀ i ∈ I, v i = w i) → F v = F w

theorem lintegral_mul_disjoint {F G : (ι → X) → ℝ≥0∞} {I J : Finset ι} (hF : DependsOnly F I)
    (hG : DependsOnly G J) (hIJ : Disjoint I J) :
    ∫⁻ w, F w * G w ∂Measure.pi μ = (∫⁻ w, F w ∂Measure.pi μ) * ∫⁻ w, G w ∂Measure.pi μ := by
  classical
  rcases isEmpty_or_nonempty (ι → X) with h | ⟨⟨x₀⟩⟩
  · simp
  have h0 : iIndepFun (fun i (v : ι → X) => v i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ x => x) fun i => aemeasurable_id
  have h := h0.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  let ext : ∀ I : Finset ι, (I → X) → ι → X := fun I u i => if h : i ∈ I then u ⟨i, h⟩ else x₀ i
  have e : ∀ {H : (ι → X) → ℝ≥0∞} {I : Finset ι}, DependsOnly H I →
      H = (H ∘ ext I) ∘ fun w (i : I) => w i := by
    intro H I hH
    funext w
    exact hH _ _ fun i hi => by simp [ext, hi]
  have h2 := h.comp (measurable_of_countable (F ∘ ext I)) (measurable_of_countable (G ∘ ext J))
  rw [← e hF, ← e hG] at h2
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (measurable_of_countable F).aemeasurable (measurable_of_countable G).aemeasurable h2

theorem lintegral_prod_disjoint {κ : Type*} [DecidableEq κ] [DecidableEq ι] (S : Finset κ)
    (F : κ → (ι → X) → ℝ≥0∞) (I : κ → Finset ι) (hF : ∀ l ∈ S, DependsOnly (F l) (I l))
    (hI : ∀ l ∈ S, ∀ l' ∈ S, l ≠ l' → Disjoint (I l) (I l')) :
    ∫⁻ w, ∏ l ∈ S, F l w ∂Measure.pi μ = ∏ l ∈ S, ∫⁻ w, F l w ∂Measure.pi μ := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [← ih (fun l hl => hF l (Finset.mem_insert_of_mem hl))
      (fun l hl l' hl' => hI l (Finset.mem_insert_of_mem hl) l' (Finset.mem_insert_of_mem hl'))]
    refine lintegral_mul_disjoint μ (J := S.biUnion I) (hF a (Finset.mem_insert_self a S)) ?_ ?_
    · intro v w h
      exact Finset.prod_congr rfl fun l hl => hF l (Finset.mem_insert_of_mem hl) v w
        fun i hi => h i (Finset.mem_biUnion.2 ⟨l, hl, hi⟩)
    · rw [Finset.disjoint_biUnion_right]
      intro l hl
      exact hI a (Finset.mem_insert_self a S) l (Finset.mem_insert_of_mem hl)
        (by rintro rfl; exact ha hl)

end Product

abbrev rawWord (n : ℕ) : Measure (Fin n → RawMove) := rawWordLaw S03.cStar S03.f S03.gTilde n

instance rawWord_prob (n : ℕ) : IsProbabilityMeasure (rawWord n) := by
  unfold rawWord rawWordLaw; infer_instance

/-- `n` letters from position `lo`; positions outside the word give the zero move. -/
def blockFn {b : ℕ} (w : Fin b → RawMove) (lo n : ℕ) : Fin n → RawMove :=
  fun j => if h : lo + j.val < b then w ⟨lo + j.val, h⟩ else (.left, 0)

theorem block_law {b lo n : ℕ} (h : lo + n ≤ b) :
    (rawWord b).map (fun w => blockFn w lo n) = rawWord n := by
  have hσ : Function.Injective (fun j : Fin n => (⟨lo + j.val, by omega⟩ : Fin b)) :=
    fun i j hij => Fin.ext (by simpa using hij)
  refine Eq.trans ?_ (P1262.word_reindex hσ)
  refine congrArg (fun F => Measure.map F (rawWord b)) ?_
  funext w j
  simp only [blockFn]
  rw [dite_eq_left (by omega)]

theorem two_blocks {b lo n lo' n' : ℕ} (h : lo + n ≤ lo') (h' : lo' + n' ≤ b) :
    (rawWord b).map (fun w => (blockFn w lo n, blockFn w lo' n')) =
      (rawWord n).prod (rawWord n') := by
  refine Measure.ext_of_singleton fun ⟨u, v⟩ => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ← singleton_prod_singleton, Measure.prod_prod,
    ← block_law (b := b) (lo := lo) (n := n) (by omega), ← block_law h',
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hr : ∀ (lo n : ℕ) (u : Fin n → RawMove), P1263.Reads
      ((fun w : Fin b → RawMove => blockFn w lo n) ⁻¹' {u})
      (Finset.univ.filter fun i : Fin b => lo ≤ i.val ∧ i.val < lo + n) := by
    intro lo n u v w hvw
    have : blockFn v lo n = blockFn w lo n := by
      funext j
      simp only [blockFn]
      split_ifs with hj
      · exact hvw _ (by simp)
      · rfl
    simp only [mem_preimage, this]
  have := P1263.pi_inter (fun _ : Fin b => rawMoveLaw S03.cStar S03.f S03.gTilde)
    (hr lo n u) (hr lo' n' v) (by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      omega)
  refine Eq.trans ?_ this
  congr 1

/-- The stage-0 reading of the raw word at base `t`. -/
def mainRead {b : ℕ} (e : PassageCase) (r : ℝ) (t : ℤ) (w : Fin b → RawMove) : MainWords :=
  ((-(outerCut e r false : ℤ),
      List.ofFn (blockFn w (t.toNat - outerCut e r false) (outerCut e r false - innerCut e r))),
    ((innerCut e r : ℤ),
      List.ofFn (blockFn w (t.toNat + innerCut e r) (outerCut e r true - innerCut e r))), e.tags)

/-- The letters which `mainRead` reads. -/
def mainIndices (b : ℕ) (e : PassageCase) (r : ℝ) (t : ℤ) : Finset (Fin b) :=
  Finset.univ.filter fun i =>
    (t.toNat - outerCut e r false ≤ i.val ∧ i.val < t.toNat - innerCut e r) ∨
    (t.toNat + innerCut e r ≤ i.val ∧ i.val < t.toNat + outerCut e r true)

theorem mainRead_depends {b : ℕ} (e : PassageCase) (r : ℝ) (t : ℤ)
    (ht : outerCut e r false ≤ t.toNat) :
    DependsOnly (mainRead (b := b) e r t) (mainIndices b e r t) := by
  intro v w h
  have h1 : blockFn v (t.toNat - outerCut e r false) (outerCut e r false - innerCut e r) =
      blockFn w (t.toNat - outerCut e r false) (outerCut e r false - innerCut e r) := by
    funext j
    simp only [blockFn]
    split_ifs with hj
    · refine h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩)
      have := j.isLt
      simp only; omega
    · rfl
  have h2 : blockFn v (t.toNat + innerCut e r) (outerCut e r true - innerCut e r) =
      blockFn w (t.toNat + innerCut e r) (outerCut e r true - innerCut e r) := by
    funext j
    simp only [blockFn]
    split_ifs with hj
    · refine h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩)
      have := j.isLt
      simp only; omega
    · rfl
  simp only [mainRead, h1, h2]

/-- Forgetting marks and fillings gives the raw move law. -/
theorem forget_law : (S20.retainedMoveLaw plainMove).map (fun m => forgetStep m.step) =
    rawMoveLaw S03.cStar S03.f S03.gTilde := by
  rw [S20.retainedMoveLaw, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton a),
    P161.rawMove_singleton, S20.markedContentLaw, Measure.sum_apply _ .of_discrete]
  refine Eq.trans (tsum_congr fun s => ?_) (P509.marks_sum a)
  rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) .of_discrete, smul_eq_mul]
  have hs : S20.markedMass s = S19.rawAtom s := by
    rfl
  by_cases h : forgetStep s = a
  · have : (fun D : S03.Disk s.child => (s, (⟨s.child, D⟩ : S20.DiskPayload))) ⁻¹'
        (((fun m : S20.RetainedMove S20.DiskPayload => forgetStep m.step) ∘ plainMove) ⁻¹' {a}) =
          univ := eq_univ_of_forall fun D => h
    rw [this, measure_univ, mul_one, ite_eq_left h, hs]
  · have : (fun D : S03.Disk s.child => (s, (⟨s.child, D⟩ : S20.DiskPayload))) ⁻¹'
        (((fun m : S20.RetainedMove S20.DiskPayload => forgetStep m.step) ∘ plainMove) ⁻¹' {a}) =
          ∅ := eq_empty_of_forall_notMem fun D hD => h hD
    rw [this, measure_empty, mul_zero, ite_eq_right h]

theorem block_forget (first : ℤ) (n : ℕ) :
    (S20.blockLaw (S20.retainedMoveLaw plainMove) first n).map primitiveBlock =
      (rawWord n).map (fun u => (first, List.ofFn u)) := by
  have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance
  have h : rawWord n = (Measure.pi fun _ : Fin n => S20.retainedMoveLaw plainMove).map
      (fun w j => forgetStep (w j).step) := by
    rw [rawWord, rawWordLaw, ← forget_law]
    exact (Measure.pi_map_pi (f := fun _ m => forgetStep (S20.RetainedMove.step m))
      fun _ => (measurable_of_countable _).aemeasurable).symm
  rw [h, S20.blockLaw, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  refine congrArg (fun F => Measure.map F _) ?_
  funext w
  simp [primitiveBlock, List.map_ofFn, Function.comp_def]

/-- The stage-0 marginal of the elementary reference. -/
theorem reference_words (e : PassageCase) (r P : ℝ) :
    (referenceRecord e r P).map mainWords =
      ((rawWord (outerCut e r false - innerCut e r)).prod
        (rawWord (outerCut e r true - innerCut e r))).map fun u =>
          ((-(outerCut e r false : ℤ), List.ofFn u.1), ((innerCut e r : ℤ), List.ofFn u.2), e.tags) := by
  have hb : ∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j) := by
    intro j
    have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        P397.markedContent_probability
    have h : ∀ a n, IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) a n) :=
      fun a n => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).2 (by infer_instance)
    fin_cases j <;> exact h _ _
  have ho : ∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j) := by
    intro j
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · exact P395.uniformOn_prob ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    · infer_instance
  have hs : IsProbabilityMeasure (referenceFactors e r P).seam := by
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ))
      have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (seamNear e P)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        (by infer_instance)
    · infer_instance
  have htag : (referenceFactors e r P).tags = Measure.dirac e.tags := rfl
  set f := referenceFactors e r P with hf
  have h1 : (((Measure.pi f.block).prod (Measure.pi f.offset)).prod (f.seam.prod f.tags)).map
      (Prod.map Prod.fst Prod.snd) = (Measure.pi f.block).prod (Measure.dirac e.tags) := by
    rw [htag, ← Measure.map_prod_map _ _ measurable_fst measurable_snd, Measure.map_fst_prod,
      Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  have h2 : (Measure.pi f.block).map (fun w => (w 0, w 1)) = (f.block 0).prod (f.block 1) := by
    have h0 : iIndepFun (fun i (v : Fin 3 → S20.RawBlock S20.DiskPayload) => v i)
        (Measure.pi f.block) := iIndepFun_pi (X := fun _ x => x) fun i => aemeasurable_id
    have h3 := (h0.indepFun (show (0 : Fin 3) ≠ 1 by decide)).map_prod_eq_prod_map_map
      (measurable_pi_apply _).aemeasurable (measurable_pi_apply _).aemeasurable
    rw [h3, (measurePreserving_eval f.block 0).map_eq, (measurePreserving_eval f.block 1).map_eq]
  have e1 : referenceRecord e r P =
      (((Measure.pi f.block).prod (Measure.pi f.offset)).prod (f.seam.prod f.tags)).map
        fun z => S20.assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2 := rfl
  have b0 := block_forget (-(outerCut e r false : ℤ)) (outerCut e r false - innerCut e r)
  have b1 := block_forget (innerCut e r : ℤ) (outerCut e r true - innerCut e r)
  have p0 : IsProbabilityMeasure (f.block 0) := hb 0
  have p1 : IsProbabilityMeasure (f.block 1) := hb 1
  change (f.block 0).map primitiveBlock = _ at b0
  change (f.block 1).map primitiveBlock = _ at b1
  let G : ((ℤ × List RawMove) × (ℤ × List RawMove)) → MainWords := fun u => (u.1, u.2, e.tags)
  calc _ = ((((Measure.pi f.block).prod (Measure.pi f.offset)).prod (f.seam.prod f.tags)).map
        (Prod.map Prod.fst Prod.snd)).map
          (fun z => (primitiveBlock (z.1 0), primitiveBlock (z.1 1), z.2)) := by
        rw [e1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        rfl
    _ = ((((Measure.pi f.block).map (fun w => (w 0, w 1))).map
          (Prod.map primitiveBlock primitiveBlock))).map G := by
        rw [h1, Measure.prod_dirac,
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        rfl
    _ = _ := by
        rw [h2, ← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
          b0, b1, Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_of_countable _),
          Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
        rfl

/-- At every base with room on both sides the reading has the reference law. -/
theorem mainRead_law {b : ℕ} (e : PassageCase) (r P : ℝ) (t : ℤ)
    (h : outerCut e r false ≤ t.toNat) (h' : t.toNat + outerCut e r true ≤ b)
    (hi : innerCut e r ≤ outerCut e r true) :
    (rawWord b).map (mainRead e r t) = (referenceRecord e r P).map mainWords := by
  have h2 := two_blocks (b := b) (lo := t.toNat - outerCut e r false)
    (n := outerCut e r false - innerCut e r) (lo' := t.toNat + innerCut e r)
    (n' := outerCut e r true - innerCut e r) (by omega) (by omega)
  rw [reference_words, ← h2,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end CriticalFK.P1397
