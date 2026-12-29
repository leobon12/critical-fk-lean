import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Constructions.Pi

/-! Sequences of independent letters: cutting after `d` letters. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264

variable {α : Type*} [MeasurableSpace α]

/-- The word `u` followed by the sequence `v`. -/
def glue (d : ℕ) (x : (Fin d → α) × (ℕ → α)) : ℕ → α :=
  fun i => if h : i < d then x.1 ⟨i, h⟩ else x.2 (i - d)

omit [MeasurableSpace α] in
lemma glue_left {d i : ℕ} (x : (Fin d → α) × (ℕ → α)) (h : i < d) : glue d x i = x.1 ⟨i, h⟩ := by
  simp [glue, h]

omit [MeasurableSpace α] in
lemma glue_right {d : ℕ} (x : (Fin d → α) × (ℕ → α)) (i : ℕ) : glue d x (d + i) = x.2 i := by
  simp [glue]

lemma measurable_glue (d : ℕ) : Measurable (glue (α := α) d) := by
  refine measurable_pi_iff.2 fun i => ?_
  unfold glue
  split_ifs with h <;> fun_prop

abbrev seqLaw (ν : Measure α) [IsProbabilityMeasure ν] : Measure (ℕ → α) :=
  Measure.infinitePi fun _ : ℕ => ν

variable (ν : Measure α) [IsProbabilityMeasure ν]

theorem glue_map (d : ℕ) :
    ((Measure.pi fun _ : Fin d => ν).prod (seqLaw ν)).map (glue d) = seqLaw ν := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range (d + N) := by
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    exact ⟨N, hN.trans (Finset.range_mono (by omega))⟩
  let r : ℕ → Set α := fun i => if i ∈ s then t i else univ
  have hr : ∀ i, MeasurableSet (r i) := fun i => by
    simp only [r]; split_ifs
    · exact ht i
    · exact .univ
  have e1 : glue d ⁻¹' (Set.pi (s : Set ℕ) t) =
      (univ.pi fun i : Fin d => r i) ×ˢ (Set.pi (Finset.range N : Set ℕ) fun i => r (d + i)) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_prod, mem_univ, true_implies, Finset.coe_range, mem_Iio,
      Finset.mem_coe]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i _ => ?_⟩ <;> simp only [r] <;> split_ifs with hi
      · have := h _ hi; rwa [glue_left x i.2] at this
      · trivial
      · have := h _ hi; rwa [glue_right] at this
      · trivial
    · rintro ⟨h1, h2⟩ i hi
      rcases lt_or_ge i d with h | h
      · rw [glue_left x h]
        have := h1 ⟨i, h⟩
        simpa [r, hi] using this
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
        have hj := Finset.mem_range.1 (hN hi)
        rw [glue_right]
        have := h2 j (by omega)
        simpa [r, hi] using this
  rw [Measure.map_apply (measurable_glue d) (.pi s.countable_toSet fun i _ => ht i), e1,
    Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ (fun i _ => hr _),
    Fin.prod_univ_eq_prod_range (fun i => ν (r i)) d, ← Finset.prod_range_add (fun i => ν (r i)),
    ← Finset.prod_subset hN (fun i _ hi => by simp [r, hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [r, hi]

lemma measurable_word (n : ℕ) : Measurable fun (w : ℕ → α) (i : Fin n) => w i :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem word_marginal (n : ℕ) :
    (seqLaw ν).map (fun w (i : Fin n) => w i) = Measure.pi fun _ : Fin n => ν := by
  conv_lhs => rw [← glue_map ν n]
  rw [Measure.map_map (measurable_word n) (measurable_glue n)]
  have : (fun (w : ℕ → α) (i : Fin n) => w i) ∘ glue n = Prod.fst := by
    funext x i; exact glue_left x i.2
  rw [this, Measure.map_fst_prod, measure_univ, one_smul]

/-- The sequence after `s` letters. -/
def shift (s : ℕ) (w : ℕ → α) : ℕ → α := fun i => w (s + i)

lemma measurable_shift (s : ℕ) : Measurable (shift (α := α) s) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

omit [MeasurableSpace α] in
lemma shift_glue (d : ℕ) (x : (Fin d → α) × (ℕ → α)) : shift d (glue d x) = x.2 := by
  funext i; exact glue_right x i

theorem shift_law (s : ℕ) : (seqLaw ν).map (shift s) = seqLaw ν := by
  conv_lhs => rw [← glue_map ν s]
  rw [Measure.map_map (measurable_shift s) (measurable_glue s)]
  have : shift s ∘ glue (α := α) s = Prod.snd := by funext x; exact shift_glue s x
  rw [this, Measure.map_snd_prod, measure_univ, one_smul]

/-- The first `d` letters are independent of the rest. -/
theorem split_mass (d : ℕ) {E : Set (Fin d → α)} (hE : MeasurableSet E) {A : Set (ℕ → α)}
    (hA : MeasurableSet A) :
    seqLaw ν {w | (fun i : Fin d => w i) ∈ E ∧ shift d w ∈ A} =
      (Measure.pi fun _ : Fin d => ν) E * seqLaw ν A := by
  have hm : MeasurableSet {w : ℕ → α | (fun i : Fin d => w i) ∈ E ∧ shift d w ∈ A} :=
    (measurable_word d hE).inter (measurable_shift d hA)
  conv_lhs => rw [← glue_map ν d]
  rw [Measure.map_apply (measurable_glue d) hm, ← Measure.prod_prod]
  congr 1
  ext x
  have : (fun i : Fin d => glue d x i) = x.1 := by funext i; exact glue_left x i.2
  simp only [mem_preimage, mem_ofPred_eq, shift_glue, mem_prod]
  rw [this]

lemma rev_law (n : ℕ) :
    (Measure.pi fun _ : Fin n => ν).map (fun w i => w (Fin.rev i)) = Measure.pi fun _ : Fin n => ν := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin n => ν) Fin.revPerm
  have h1 := h.map_eq
  convert h1 using 2
  funext w i
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => α) Fin.revPerm w (Fin.rev i)
  simp at this
  exact this.symm

end CriticalFK.P264
