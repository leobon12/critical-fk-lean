import CriticalFK.P1401Fresh

/-! P1401: in the reference law the helper block is raw given its primitive word, whatever else
is retained; the same for the padded mixture over the levels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P577

/-- One raw block. -/
theorem block_law (f : ℤ) (n : ℕ) (c : PrimitiveBlock) (b : Fill) :
    S20.blockLaw (S20.retainedMoveLaw plainMove) f n {B | primitiveBlock B = c ∧ some B = b} =
      S20.blockLaw (S20.retainedMoveLaw plainMove) f n {B | primitiveBlock B = c} *
        fillLaw (some c) {b} := by
  have i0 := P397.markedContent_probability
  have i1 : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 i0
  let π := Measure.pi fun _ : Fin n => S20.markedContentLaw
  let F : (Fin n → Content) → S20.RawBlock S20.DiskPayload := fun w =>
    ⟨f,(List.ofFn w).map plainMove⟩
  have hb : S20.blockLaw (S20.retainedMoveLaw plainMove) f n = π.map F := by
    unfold S20.blockLaw S20.retainedMoveLaw
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin n => S20.markedContentLaw)
      (f := fun _ => plainMove) fun _ => (measurable_of_countable _).aemeasurable
    rw [← h1, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    funext w
    simp only [Function.comp_apply, F, List.map_ofFn]
    rfl
  have ha : ∀ s : Set (S20.RawBlock S20.DiskPayload), π.map F s = π (F ⁻¹' s) := fun s =>
    Measure.map_apply (measurable_of_countable _) .of_discrete
  rw [hb, ha, ha]
  obtain ⟨f',v⟩ := c
  have hF : ∀ w, primitiveBlock (F w) = (f',v) ↔ f = f' ∧ prim (List.ofFn w) = v := by
    intro w
    simp only [F, primitiveBlock, block_moves, Prod.mk.injEq]
  by_cases hf : f = f'
  · subst hf
    refine fresh_class π (F ⁻¹' {B | primitiveBlock B = (f,v)}) f v (fun w => List.ofFn w)
      (fun w => some (F w)) (fun w _ => rfl) (fun B => ?_) b
    have e1 : {w | w ∈ F ⁻¹' {B | primitiveBlock B = (f,v)} ∧ List.ofFn w = B} =
        {w : Fin n → Content | List.ofFn w ∈ {L | prim L = v ∧ L = B}} := by
      ext w; simp only [mem_ofPred_eq, mem_preimage, hF, true_and]
    have e2 : F ⁻¹' {B | primitiveBlock B = (f,v)} =
        {w : Fin n → Content | List.ofFn w ∈ {L | prim L = v}} := by
      ext w; simp only [mem_ofPred_eq, mem_preimage, hF, true_and]
    rw [e1, e2, pi_weight, pi_weight]
    by_cases hv : v.length = n
    · have e3 : {L : List Content | L.length = n ∧ L ∈ {L | prim L = v}} = {L | prim L = v} := by
        ext L
        exact ⟨fun h => h.2, fun h => ⟨by rw [← prim_length, show prim L = v from h, hv],h⟩⟩
      rw [e3]
      change _ = raws v * _
      by_cases hB : prim B = v
      · rw [← given_mul v B hB]
        unfold weight
        rw [tsum_eq_single B, ind, ite_eq_left ⟨by rw [← prim_length, hB, hv],hB,rfl⟩]
        intro L hL
        rw [ind, ite_eq_right fun h => hL h.2.2]
      · have : given v B = 0 := by unfold given; rw [ite_eq_right hB]
        rw [this, mul_zero]
        refine ENNReal.tsum_eq_zero.2 fun L => ?_
        rw [ind, ite_eq_right]
        rintro ⟨-,h1,rfl⟩; exact hB h1
    · have hz : ∀ p : List Content → Prop, (∀ L, p L → prim L = v) →
          weight {L | L.length = n ∧ L ∈ {L | p L}} = 0 := fun p hp => by
        refine ENNReal.tsum_eq_zero.2 fun L => ?_
        rw [ind, ite_eq_right]
        rintro ⟨h1,h2⟩; exact hv (by rw [← hp L h2, prim_length, h1])
      rw [hz (fun L => prim L = v ∧ L = B) fun L h => h.1, hz (fun L => prim L = v) fun L h => h, zero_mul]
  · have e1 : F ⁻¹' {B | primitiveBlock B = (f',v)} = ∅ := by
      ext w; simp only [mem_preimage, mem_ofPred_eq, hF, hf, false_and, mem_empty_iff_false]
    have e2 : F ⁻¹' {B | primitiveBlock B = (f',v) ∧ some B = b} = ∅ := by
      rw [← subset_empty_iff, ← e1]; exact fun w hw => hw.1
    rw [e1, e2, measure_empty, zero_mul]

theorem factors_probability (e : PassageCase) (r P : ℝ) :
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j)) ∧
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j)) ∧
    IsProbabilityMeasure (referenceFactors e r P).seam ∧
    IsProbabilityMeasure (referenceFactors e r P).tags := by
  refine ⟨fun j => ?_,fun j => ?_,?_,?_⟩
  · have : IsProbabilityMeasure (S20.retainedMoveLaw plainMove) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        P397.markedContent_probability
    have h : ∀ a n, IsProbabilityMeasure (S20.blockLaw (S20.retainedMoveLaw plainMove) a n) :=
      fun a n => (Measure.isProbabilityMeasure_map_iff
        (measurable_of_countable _).aemeasurable).2 (by infer_instance)
    fin_cases j <;> exact h _ _
  · change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · exact P395.uniformOn_prob ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    · infer_instance
  · change IsProbabilityMeasure (if _ then _ else _)
    split_ifs
    · have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (-(seamFar e P : ℤ))
      have := chunkLaw_probability (seamFar e P - seamNear e P + 1) (seamNear e P)
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2
        (by infer_instance)
    · infer_instance
  · change IsProbabilityMeasure (Measure.dirac e.tags); infer_instance

/-- Given everything at stage 3, the reference helper is raw. -/
theorem reference_law (e : PassageCase) (r P : ℝ) (w : HelperWords) (b : Fill) :
    referenceRecord e r P {R | helperWords R = w ∧ R.helper = b} =
      referenceRecord e r P {R | helperWords R = w} * rawFill (some w) {b} := by
  obtain ⟨hB,hO,hS,hT⟩ := factors_probability e r P
  set f := referenceFactors e r P with hf
  let μ := ((Measure.pi f.block).prod (Measure.pi f.offset)).prod (f.seam.prod f.tags)
  let G := fun z : ((Fin 3 → S20.RawBlock S20.DiskPayload) × (Fin 6 → ℤ)) ×
    (Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags) =>
    S20.assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2
  have hR : referenceRecord e r P = μ.map G := rfl
  have ha : ∀ s : Set PassageRecord, μ.map G s = μ (G ⁻¹' s) := fun s =>
    Measure.map_apply (measurable_of_countable _) .of_discrete
  have hbl : ∀ (A : Set (S20.RawBlock S20.DiskPayload)), f.block 2 A =
      S20.blockLaw (S20.retainedMoveLaw plainMove) (helperInner e r)
        (helperOuterCut e r - helperInner e r) A := fun A => rfl
  change _ = _ * fillLaw w.2.1 {b}
  rw [hR, ha, ha]
  by_cases hh : e.hasHelper = true
  · have hhf : f.hasHelper = true := hh
    have hhelp : ∀ z, (G z).helper = some (z.1.1 2) := fun z => by
      simp [G, S20.assembleRecord, hhf]
    cases hw : w.2.1 with
    | none =>
      have hz : ∀ z, helperWords (G z) ≠ w := fun z h => by
        have h1 : (G z).helper.map primitiveBlock = w.2.1 := congrArg (fun w => w.2.1) h
        rw [hhelp, hw] at h1; cases h1
      have e1 : G ⁻¹' {R | helperWords R = w} = ∅ := by
        ext z; exact iff_of_false (hz z) (notMem_empty _)
      have e2 : G ⁻¹' {R | helperWords R = w ∧ R.helper = b} = ∅ := by
        ext z; exact iff_of_false (fun h => hz z h.1) (notMem_empty _)
      rw [e1, e2, measure_empty, zero_mul]
    | some c =>
      -- the event is a rectangle in the block of the helper
      let Bl : Set (S20.RawBlock S20.DiskPayload) → Fin 3 → Set (S20.RawBlock S20.DiskPayload) :=
        fun A => ![{w.1.1},{w.1.2.1},A]
      let Rest : Set ((Fin 6 → ℤ) × (Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags)) :=
        {q | (fun i j => q.1 ⟨2 * i.val + j.val, by omega⟩ : Fin 2 → Fin 2 → ℤ) = w.1.2.2.1 ∧
          q.2.1 = w.1.2.2.2.1 ∧ f.directIntervals = w.1.2.2.2.2.1 ∧ q.2.2 = w.1.2.2.2.2.2 ∧
          (fun i => q.1 ⟨4 + i.val, by omega⟩ : Fin 2 → ℤ) = w.2.2}
      have hev : ∀ A : Set (S20.RawBlock S20.DiskPayload),
          G ⁻¹' {R | helperWords R = w ∧ ∃ B ∈ A, R.helper = some B} =
            {z | z.1.1 ∈ Set.pi univ (Bl (A ∩ {B | primitiveBlock B = c})) ∧ (z.1.2,z.2) ∈ Rest} := by
        intro A
        ext z
        simp only [mem_preimage, mem_ofPred_eq, hhelp, Option.some.injEq, exists_eq_right',
          mem_univ_pi, Fin.forall_fin_succ, Bl, Rest]
        have h1 : helperWords (G z) = w ↔ (z.1.1 0 = w.1.1 ∧ z.1.1 1 = w.1.2.1 ∧
            primitiveBlock (z.1.1 2) = c) ∧
            (fun i j => z.1.2 ⟨2 * i.val + j.val, by omega⟩ : Fin 2 → Fin 2 → ℤ) = w.1.2.2.1 ∧
          z.2.1 = w.1.2.2.2.1 ∧ f.directIntervals = w.1.2.2.2.2.1 ∧ z.2.2 = w.1.2.2.2.2.2 ∧
          (fun i => z.1.2 ⟨4 + i.val, by omega⟩ : Fin 2 → ℤ) = w.2.2 := by
          obtain ⟨⟨w1,w2,w3,w4,w5,w6⟩,w7,w8⟩ := w
          simp only at hw
          subst hw
          unfold helperWords mainContents
          rw [hhelp]
          simp only [G, S20.assembleRecord, Prod.mk.injEq, Option.map_some, Option.some.injEq]
          tauto
        rw [h1]
        have h2 : (2 : Fin 3) = Fin.succ (Fin.succ 0) := rfl
        have h3 : (1 : Fin 3) = Fin.succ 0 := rfl
        simp only [h2, h3, Matrix.cons_val_zero, Matrix.cons_val_succ, mem_singleton_iff, mem_inter_iff,
          mem_ofPred_eq, IsEmpty.forall_iff, and_true]
        tauto
      let ν := (Measure.pi f.offset).prod (f.seam.prod f.tags)
      have hmeas : ∀ A : Set (S20.RawBlock S20.DiskPayload),
          μ {z | z.1.1 ∈ Set.pi univ (Bl A) ∧ (z.1.2,z.2) ∈ Rest} =
            f.block 0 {w.1.1} * f.block 1 {w.1.2.1} * ν Rest * f.block 2 A := by
        intro A
        have h1 : μ.map MeasurableEquiv.prodAssoc = (Measure.pi f.block).prod ν :=
          Measure.prodAssoc_prod
        have h2 : {z : ((Fin 3 → S20.RawBlock S20.DiskPayload) × (Fin 6 → ℤ)) ×
            (Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags) |
            z.1.1 ∈ Set.pi univ (Bl A) ∧ (z.1.2,z.2) ∈ Rest} =
            MeasurableEquiv.prodAssoc ⁻¹' ((Set.pi univ (Bl A)) ×ˢ Rest) := rfl
        rw [h2, ← MeasurableEquiv.map_apply, h1, Measure.prod_prod, Measure.pi_pi]
        have h3 : ∏ i, f.block i (Bl A i) =
            f.block 0 {w.1.1} * f.block 1 {w.1.2.1} * f.block 2 A := by
          rw [Fin.prod_univ_three]; rfl
        rw [h3]; ring
      have e1 : {R : PassageRecord | helperWords R = w} ∩ {R | R.helper.isSome} =
          {R | helperWords R = w ∧ ∃ B ∈ (univ : Set (S20.RawBlock S20.DiskPayload)),
            R.helper = some B} := by
        ext R; simp [Option.isSome_iff_exists]
      have e1' : G ⁻¹' {R | helperWords R = w} = G ⁻¹' {R | helperWords R = w ∧
          ∃ B ∈ (univ : Set (S20.RawBlock S20.DiskPayload)), R.helper = some B} := by
        rw [← e1]; ext z; simp [hhelp]
      have e2 : G ⁻¹' {R | helperWords R = w ∧ R.helper = b} = G ⁻¹' {R | helperWords R = w ∧
          ∃ B ∈ {B | some B = b}, R.helper = some B} := by
        ext z; simp only [mem_preimage, mem_ofPred_eq, hhelp, Option.some.injEq, exists_eq_right']
      rw [e1', e2, hev, hev, hmeas, hmeas, hbl, hbl]
      have e3 : {B | some B = b} ∩ {B | primitiveBlock B = c} =
          {B | primitiveBlock B = c ∧ some B = b} := by ext B; exact and_comm
      rw [e3, block_law, univ_inter]
      ring
  · have hhf : f.hasHelper = false := (Bool.not_eq_true _).mp hh
    have hhelp : ∀ z, (G z).helper = none := fun z => by
      simp [G, S20.assembleRecord, hhf]
    cases hw : w.2.1 with
    | none =>
      exact dummy_class μ (G ⁻¹' {R | helperWords R = w}) (fun z => (G z).helper)
        (fun z _ => hhelp z) b
    | some c =>
      have hz : ∀ z, helperWords (G z) ≠ w := fun z h => by
        have h1 : (G z).helper.map primitiveBlock = w.2.1 := congrArg (fun w => w.2.1) h
        rw [hhelp, hw] at h1; cases h1
      have e1 : G ⁻¹' {R | helperWords R = w} = ∅ := by
        ext z; exact iff_of_false (hz z) (notMem_empty _)
      have e2 : G ⁻¹' {R | helperWords R = w ∧ R.helper = b} = ∅ := by
        ext z; exact iff_of_false (fun h => hz z h.1) (notMem_empty _)
      rw [e1, e2, measure_empty, zero_mul]

/-! ### Padding -/

abbrev Head := Option (ℤ × HelperWords)
instance : MeasurableSpace Head := ⊤
instance : DiscreteMeasurableSpace Head := ⟨fun _ => trivial⟩

def headOf : PaddedRecord → Head := Option.map fun z => (z.1, helperWords z.2)
def fillOf : PaddedRecord → Fill := fun z => z.bind fun z => z.2.helper
def headFill : Kernel Head Fill :=
  rawFill.comap (Option.map Prod.snd) (measurable_of_countable _)
instance : IsMarkovKernel headFill := by unfold headFill; infer_instance

theorem reference_cond (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) (e : PassageCase)
    (n : ℕ) : Cond (P c s e n) headOf fillOf headFill := by
  have := P_probability c s e n
  rw [cond_iff]
  intro a b
  cases a with
  | none =>
    refine dummy_class (P c s e n) {z | headOf z = none} fillOf (fun z hz => ?_) b
    have : z = none := Option.map_eq_none_iff.1 hz
    rw [this]; rfl
  | some q =>
    obtain ⟨i,w⟩ := q
    have e1 : {z | headOf z = some (i,w)} = some '' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w} := by
      ext z
      cases z with
      | none => simp [headOf]
      | some z => obtain ⟨j,R⟩ := z; simp [headOf]
    have e2 : {z | headOf z = some (i,w) ∧ fillOf z = b} =
        some '' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w ∧ z.2.helper = b} := by
      ext z
      cases z with
      | none => simp [headOf]
      | some z =>
        obtain ⟨j,R⟩ := z
        simp only [mem_ofPred_eq, headOf, fillOf, Option.map_some, Option.bind_some, Option.some.injEq,
          Prod.mk.injEq, (Option.some_injective _).mem_set_image, and_assoc]
    rw [e1, e2]
    unfold P
    rw [pad_some, pad_some, Measure.smul_apply, Measure.smul_apply, averageLaw_apply, averageLaw_apply]
    have h1 : ∀ j, referenceRecord e (levelTime c (s n) j) (levelPerimeter c (s n) j)
        (Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w ∧ z.2.helper = b}) =
        referenceRecord e (levelTime c (s n) j) (levelPerimeter c (s n) j)
          (Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w}) *
            rawFill (some w) {b} := by
      intro j
      by_cases hj : j = i
      · have f1 : Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w ∧ z.2.helper = b} =
            {R | helperWords R = w ∧ R.helper = b} := by ext R; simp [hj]
        have f2 : Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w} =
            {R | helperWords R = w} := by ext R; simp [hj]
        rw [f1, f2, reference_law]
      · have f1 : Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w ∧ z.2.helper = b} =
            ∅ := by ext R; simp [hj]
        have f2 : Prod.mk j ⁻¹' {z : LocatedRecord | z.1 = i ∧ helperWords z.2 = w} = ∅ := by
          ext R; simp [hj]
        rw [f1, f2, measure_empty, zero_mul]
    simp only [h1, ← Finset.sum_mul, smul_eq_mul, div_eq_mul_inv]
    change _ = _ * rawFill (some w) {b}
    ring

end CriticalFK.P1401
