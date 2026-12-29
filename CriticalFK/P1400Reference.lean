import CriticalFK.P1397Words
import CriticalFK.P1398Ref
import CriticalFK.P1400Moment

/-! P1400: in the elementary reference the helper word and its two offsets are independent
of the main contents; a lower bound of their law by the raw word and the box. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace CriticalFK.P1400
open I01 S08 P574 P577

/-- Functions of disjoint sets of coordinates of a finite product. -/
theorem pi_mul {ι X : Type*} [Fintype ι] [Countable X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    {F G : (ι → X) → ℝ≥0∞} {I J : Finset ι} (hF : ∀ v w, (∀ i ∈ I, v i = w i) → F v = F w)
    (hG : ∀ v w, (∀ i ∈ J, v i = w i) → G v = G w) (hIJ : Disjoint I J) :
    ∫⁻ w, F w * G w ∂Measure.pi μ = (∫⁻ w, F w ∂Measure.pi μ) * ∫⁻ w, G w ∂Measure.pi μ := by
  rcases isEmpty_or_nonempty (ι → X) with h | ⟨⟨x₀⟩⟩
  · simp
  have h0 : iIndepFun (fun i (v : ι → X) => v i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ x => x) fun i => aemeasurable_id
  have h := h0.indepFun_finset I J hIJ fun i => measurable_pi_apply i
  let ext : ∀ I : Finset ι, (I → X) → ι → X := fun I u i => if h : i ∈ I then u ⟨i, h⟩ else x₀ i
  have e : ∀ {H : (ι → X) → ℝ≥0∞} {I : Finset ι}, (∀ v w, (∀ i ∈ I, v i = w i) → H v = H w) →
      H = (H ∘ ext I) ∘ fun w (i : I) => w i := by
    intro H I hH
    funext w
    exact hH _ _ fun i hi => by simp [ext, hi]
  have h2 := h.comp (measurable_of_countable (F ∘ ext I)) (measurable_of_countable (G ∘ ext J))
  rw [← e hF, ← e hG] at h2
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (measurable_of_countable F).aemeasurable (measurable_of_countable G).aemeasurable h2

variable (e : PassageCase) (r P : ℝ)

lemma factors_prob : (∀ j, IsProbabilityMeasure ((referenceFactors e r P).block j)) ∧
    (∀ j, IsProbabilityMeasure ((referenceFactors e r P).offset j)) ∧
    IsProbabilityMeasure (referenceFactors e r P).seam ∧
    IsProbabilityMeasure (referenceFactors e r P).tags := by
  obtain ⟨h1,h2,h3,h4⟩ := P1398.factors_probability e r P
  exact ⟨h1,h2,h3,by rw [h4]; infer_instance⟩

lemma lintegral_reference (F : PassageRecord → ℝ≥0∞) :
    ∫⁻ R, F R ∂referenceRecord e r P = ∫⁻ w, ∫⁻ x, ∫⁻ z, F (S20.assembleRecord
      (referenceFactors e r P) w x z.1 z.2) ∂((referenceFactors e r P).seam.prod
        (referenceFactors e r P).tags) ∂Measure.pi (referenceFactors e r P).offset
          ∂Measure.pi (referenceFactors e r P).block := by
  obtain ⟨h1,h2,h3,h4⟩ := factors_prob e r P
  unfold referenceRecord
  dsimp only
  rw [lintegral_map (measurable_of_countable _) (measurable_of_countable _),
    lintegral_prod _ (measurable_of_countable _).aemeasurable,
    lintegral_prod _ (measurable_of_countable _).aemeasurable]

/-- Main contents and helper entries are independent in the reference. -/
theorem reference_mul (F : MainContents → ℝ≥0∞) (G : HelperPart → ℝ≥0∞) :
    ∫⁻ R, F (mainContents R) * G (helperPart R) ∂referenceRecord e r P =
      (∫⁻ R, F (mainContents R) ∂referenceRecord e r P) *
        ∫⁻ R, G (helperPart R) ∂referenceRecord e r P := by
  obtain ⟨h1,h2,h3,h4⟩ := factors_prob e r P
  simp only [lintegral_reference]
  set f := referenceFactors e r P
  have hG : ∀ w x (z : Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags), helperPart (S20.assembleRecord f w x z.1 z.2) =
      helperPart (S20.assembleRecord f w x none e.tags) := fun _ _ _ => rfl
  simp only [hG, lintegral_const, measure_univ, mul_one]
  have hz : ∀ w x, ∫⁻ z, F (mainContents (S20.assembleRecord f w x z.1 z.2)) *
      G (helperPart (S20.assembleRecord f w x none e.tags)) ∂(f.seam.prod f.tags) =
      (∫⁻ z, F (mainContents (S20.assembleRecord f w x z.1 z.2)) ∂(f.seam.prod f.tags)) *
        G (helperPart (S20.assembleRecord f w x none e.tags)) := fun w x =>
    lintegral_mul_const _ (measurable_of_countable _)
  simp only [hz]
  have hx : ∀ w, ∫⁻ x, (∫⁻ z, F (mainContents (S20.assembleRecord f w x z.1 z.2))
      ∂(f.seam.prod f.tags)) * G (helperPart (S20.assembleRecord f w x none e.tags))
        ∂Measure.pi f.offset = (∫⁻ x, ∫⁻ z, F (mainContents (S20.assembleRecord f w x z.1 z.2))
      ∂(f.seam.prod f.tags) ∂Measure.pi f.offset) *
        ∫⁻ x, G (helperPart (S20.assembleRecord f w x none e.tags)) ∂Measure.pi f.offset := by
    intro w
    refine pi_mul f.offset (I := {0,1,2,3}) (J := {4,5}) ?_ ?_ (by decide)
    · intro x y hxy
      have : ∀ z : Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags,
          mainContents (S20.assembleRecord f w x z.1 z.2) =
            mainContents (S20.assembleRecord f w y z.1 z.2) := by
        intro z
        have : (fun i j : Fin 2 => x ⟨2 * i.val + j.val, by omega⟩) =
            fun i j : Fin 2 => y ⟨2 * i.val + j.val, by omega⟩ := by
          funext i j
          refine hxy _ ?_
          fin_cases i <;> fin_cases j <;> simp
        simp only [mainContents, S20.assembleRecord, this]
      simp only [this]
    · intro x y hxy
      have : (fun i : Fin 2 => x ⟨4 + i.val, by omega⟩) = fun i : Fin 2 => y ⟨4 + i.val, by omega⟩ := by
        funext i
        refine hxy _ ?_
        fin_cases i <;> simp
      simp only [helperPart, S20.assembleRecord, this]
  simp only [hx]
  refine pi_mul f.block (I := {0,1}) (J := {2}) ?_ ?_ (by decide)
  · intro w w' h
    have h0 : w 0 = w' 0 := h 0 (by simp)
    have h1 : w 1 = w' 1 := h 1 (by simp)
    simp only [mainContents, S20.assembleRecord, h0, h1]
  · intro w w' h
    have h0 : w 2 = w' 2 := h 2 (by simp)
    simp only [helperPart, S20.assembleRecord, h0]

/-! ### The helper entries -/

lemma primitive_law (first : ℤ) (n : ℕ) (H : PrimitiveBlock → ℝ≥0∞) :
    ∫⁻ B, H (primitiveBlock B) ∂S20.blockLaw (S20.retainedMoveLaw plainMove) first n =
      ∫⁻ y, H (first, blockAt 0 n y) ∂raw := by
  have h2 : raw.map (fun (x : ℕ → RawMove) (i : Fin n) => x i.val) = P1397.rawWord n := by
    rw [iid_comp rho Fin.val_injective]
    exact Measure.infinitePi_eq_pi _
  have h3 : ∀ y : ℕ → RawMove, H (first, blockAt 0 n y) =
      (fun v : Fin n → RawMove => H (first, List.ofFn v)) fun i => y i.val := fun y => by
    simp [blockAt]
  simp only [h3]
  rw [← lintegral_map (f := fun v : Fin n → RawMove => H (first, List.ofFn v))
      (measurable_of_countable _) (by fun_prop), h2,
    ← lintegral_map (f := H) (measurable_of_countable _) (measurable_of_countable _),
    P1397.block_forget, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]

lemma offsets_mass (hh : e.hasHelper = true) {z : Fin 2 → ℤ} (hz : inBox e P z) :
    (Measure.pi (referenceFactors e r P).offset).map
      (fun x (i : Fin 2) => x ⟨4 + i.val, by omega⟩) {z} = ((P1398.boxCard e P : ℝ≥0∞)^2)⁻¹ := by
  have hp := (factors_prob e r P).2.1
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hs : (fun (x : Fin 6 → ℤ) (i : Fin 2) => x ⟨4 + i.val, by omega⟩) ⁻¹' {z} =
      Set.pi univ (![univ,univ,univ,univ,{z 0},{z 1}] : Fin 6 → Set ℤ) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_imp_iff,
      Fin.forall_fin_succ, funext_iff]
    simp
  have hu : ∀ k : Fin 6, (referenceFactors e r P).offset k =
      S20.uniformOn (Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)) := fun k => by
    change (if k.val < 4 ∨ e.hasHelper = true then _ else _) = _
    rw [ite_eq_left (Or.inr hh)]
  have hm : ∀ b, z b ∈ Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P) := fun b =>
    Finset.mem_Icc.2 (abs_le.1 (hz b))
  rw [hs, Measure.pi_pi, Fin.prod_univ_six]
  change (referenceFactors e r P).offset 0 univ * (referenceFactors e r P).offset 1 univ *
    (referenceFactors e r P).offset 2 univ * (referenceFactors e r P).offset 3 univ *
    (referenceFactors e r P).offset 4 {z 0} * (referenceFactors e r P).offset 5 {z 1} = _
  rw [measure_univ, measure_univ, measure_univ, measure_univ, hu, hu,
    P1398.uniform_singleton (hm 0), P1398.uniform_singleton (hm 1), ENNReal.inv_pow]
  change _ = (((Finset.Icc (-(recordBound e P : ℤ)) (recordBound e P)).card : ℝ≥0∞)⁻¹)^2
  ring

/-- The raw block with a uniform position in the box, against the reference. -/
theorem reference_mean (hh : e.hasHelper = true) (H : HelperPart → ℝ≥0∞) :
    ∑' z : Fin 2 → ℤ, ∫⁻ y, (if inBox e P z then
      H ⟨some (helperInner e r, blockAt 0 (helperOuterCut e r - helperInner e r) y), z⟩ else 0) ∂raw
      ≤ (P1398.boxCard e P : ℝ≥0∞)^2 * ∫⁻ R, H (helperPart R) ∂referenceRecord e r P := by
  obtain ⟨h1,h2,h3,h4⟩ := factors_prob e r P
  set f := referenceFactors e r P with hf
  let J : (Fin 2 → ℤ) → ℝ≥0∞ := fun z =>
    ∫⁻ y, H ⟨some (helperInner e r, blockAt 0 (helperOuterCut e r - helperInner e r) y), z⟩ ∂raw
  let m := (Measure.pi f.offset).map (fun x (i : Fin 2) => x ⟨4 + i.val, by omega⟩)
  have hJ : ∫⁻ R, H (helperPart R) ∂referenceRecord e r P = ∑' z, J z * m {z} := by
    rw [lintegral_reference]
    have hG : ∀ w x (z : Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags), helperPart (S20.assembleRecord f w x z.1 z.2) =
        ⟨some (primitiveBlock (w 2)), fun i => x ⟨4 + i.val, by omega⟩⟩ := by
      intro w x z
      have hf' : f.hasHelper = true := hh
      simp only [helperPart, S20.assembleRecord, hf', ite_true, Option.map_some]
    rw [← hf]
    simp only [hG, lintegral_const, measure_univ, mul_one]
    rw [lintegral_lintegral_swap (measurable_of_countable _).aemeasurable]
    have hw : ∀ z : Fin 2 → ℤ, ∫⁻ w, H ⟨some (primitiveBlock (w 2)), z⟩ ∂Measure.pi f.block = J z := by
      intro z
      have he := (measurePreserving_eval f.block 2).lintegral_comp
        (f := fun B => H ⟨some (primitiveBlock B), z⟩) (measurable_of_countable _)
      exact he.trans (primitive_law _ _ fun b => H ⟨some b, z⟩)
    simp only [hw]
    rw [← lintegral_countable', lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rw [hJ, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : inBox e P z
  · have h0 : ((P1398.boxCard e P : ℝ≥0∞)^2) ≠ 0 := by
      rw [P1398.boxCard_eq]; positivity
    simp only [hz, ite_true]
    rw [show m {z} = _ from offsets_mass e r P hh hz, mul_comm (J z), ← mul_assoc,
      ENNReal.mul_inv_cancel h0 (by finiteness), one_mul]
  · simp [hz]

/-- Without a helper the new entries are constant. -/
theorem reference_none (hh : e.hasHelper = false) (H : HelperPart → ℝ≥0∞) :
    ∫⁻ R, H (helperPart R) ∂referenceRecord e r P = H ⟨none, 0⟩ := by
  obtain ⟨h1,h2,h3,h4⟩ := factors_prob e r P
  set f := referenceFactors e r P with hf
  have ho : ∀ i : Fin 2, f.offset ⟨4 + i.val, by omega⟩ = Measure.dirac 0 := fun i => by
    change (if 4 + i.val < 4 ∨ e.hasHelper = true then _ else _) = _
    rw [ite_eq_right]
    rw [hh]; simp
  have hx : ∀ᵐ x ∂Measure.pi f.offset, (fun i : Fin 2 => x ⟨4 + i.val, by omega⟩) = 0 := by
    have : ∀ i : Fin 2, ∀ᵐ x ∂Measure.pi f.offset, x ⟨4 + i.val, by omega⟩ = 0 := fun i => by
      refine (measurePreserving_eval f.offset ⟨4 + i.val, by omega⟩).quasiMeasurePreserving.ae
        (p := fun y => y = 0) ?_
      rw [ho i]
      exact (ae_dirac_iff (p := fun t : ℤ => t = 0) (measurableSet_singleton 0)).2 rfl
    filter_upwards [this 0, this 1] with x h5 h6
    funext i; fin_cases i <;> assumption
  rw [lintegral_reference, ← hf]
  have hf' : f.hasHelper = false := hh
  have hin : ∀ w, ∫⁻ x, ∫⁻ z, H (helperPart (S20.assembleRecord f w x z.1 z.2)) ∂(f.seam.prod f.tags)
      ∂Measure.pi f.offset = H ⟨none,0⟩ := by
    intro w
    rw [lintegral_congr_ae (g := fun _ => H ⟨none,0⟩)]
    · simp
    · filter_upwards [hx] with x hx
      have : ∀ z : Option (S20.SeamChunk × S20.SeamChunk) × S20.RecordTags,
          helperPart (S20.assembleRecord f w x z.1 z.2) = ⟨none,0⟩ := fun z => by
        simp only [helperPart, S20.assembleRecord, hf', Bool.false_eq_true, ite_false,
          Option.map_none, hx]
      simp [this]
  simp [hin]

end CriticalFK.P1400
