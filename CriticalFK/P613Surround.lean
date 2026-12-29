import CriticalFK.P613Point
import CriticalFK.P613Order
import CriticalFK.P613Rank
import CriticalFK.P613Count

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P613
open ST3 S49

abbrev Surrounding (Γ : LoopCollection) :=
  {i : Occurrence Γ // S08.surroundsZero (occurrenceLoop i)}

def precedes {Γ : LoopCollection} (i j : Surrounding Γ) : Prop :=
  (occurrenceLoop j.val).trace ⊆ loopInterior (occurrenceLoop i.val)

theorem surrounding_infinite {W : Window} {c : ℝ} {h : Fld W}
    (hb : Bornology.IsBounded (points W)) (h0 : (0 : ℂ) ∈ points W)
    (hc : ∀ s, S43.ActiveNode W c h s → (0 : ℂ) ∈ points (S43.nodeState W c h s).1 →
      ∃ i, S43.ActiveNode W c h (i :: s) ∧ (0 : ℂ) ∈ points (S43.nodeState W c h (i :: s)).1)
    {Γ : LoopCollection} (hr : S43.IsNestedReadout W c h Γ) :
    Infinite (Surrounding Γ) := by
  obtain ⟨e, he⟩ := hr
  have hex : ∀ n : ℕ, ∃ s : List ℕ,
      S43.ActiveNode W c h s ∧ (0 : ℂ) ∈ points (S43.nodeState W c h s).1 ∧ s.length = n := by
    intro n
    induction n with
    | zero => exact ⟨[], trivial, h0, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs, hz, hl⟩ := ih
      obtain ⟨i, hi, hz'⟩ := hc s hs hz
      exact ⟨i :: s, hi, hz', by simp [hl]⟩
  let s (n : ℕ) : {s : List ℕ // s ≠ [] ∧ S43.ActiveNode W c h s} :=
    ⟨(hex (n + 1)).choose, (by
      intro hz
      have hl := (hex (n + 1)).choose_spec.2.2
      rw [hz] at hl
      simp at hl), (hex (n + 1)).choose_spec.1⟩
  have hs (n : ℕ) : S08.surroundsZero (occurrenceLoop (e (s n))) := by
    apply window_subset_inner (hb.subset (node_subset_root W c h (s n).val)) (he (s n)).2
    exact ⟨0, (hex (n + 1)).choose_spec.2.1, rfl⟩
  let f : ℕ → Surrounding Γ := fun n => ⟨e (s n), hs n⟩
  apply Infinite.of_injective f
  intro n m hnm
  have heq := congrArg (fun t => t.val.length) (e.injective (congrArg Subtype.val hnm))
  have hn : (s n).val.length = n + 1 := (hex (n + 1)).choose_spec.2.2
  have hm : (s m).val.length = m + 1 := (hex (m + 1)).choose_spec.2.2
  rw [hn, hm] at heq
  omega

theorem precedes_irrefl {Γ : LoopCollection} (i : Surrounding Γ) : ¬ precedes i i := by
  intro h
  obtain ⟨z, hz⟩ := P170.trace_nonempty (occurrenceLoop i.val)
  exact h hz (Or.inl hz)

theorem precedes_trans {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint)
    (hp : ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace)
    {i j k : Surrounding Γ} (hij : precedes i j) (hjk : precedes j k) : precedes i k :=
  hjk.trans (inner_subset_of_trace_inside (hs.1 j.val) (hp j.val) hij)

theorem precedes_total {Γ : LoopCollection} (hs : Γ.IsSimpleDisjoint)
    (hp : ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace)
    (i j : Surrounding Γ) (hne : i ≠ j) : precedes i j ∨ precedes j i := by
  have hd := hs.2 i.val j.val (fun he => hne (Subtype.ext he))
  rcases P170.nested_or_disjoint hd with h | h | h
  · exact Or.inr (trace_inside_of_inner_subset (hs.1 _) (hp _) hd h)
  · exact Or.inl (trace_inside_of_inner_subset (hs.1 _) (hp _) hd.symm h)
  · exact (disjoint_left.1 h i.property j.property).elim

theorem finite_precedes {Γ : LoopCollection} {K : Set ℂ} (hK : IsCompact K)
    (hs : Γ.IsSimpleDisjoint)
    (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K)
    (i : Surrounding Γ) : {j | precedes j i}.Finite := by
  have hf := finite_ancestors hK hs.1 hb i.property
    (fun hp => OnePoint.infty_notMem_image_coe (hb i.val hp))
  have hh := hf.preimage (Subtype.val_injective : Function.Injective
    (Subtype.val : Surrounding Γ → Occurrence Γ)).injOn
  convert hh using 1
  ext j
  simp only [mem_setOf_eq, mem_preimage, j.property, true_and, precedes]

theorem depth_eq_rank {Γ : LoopCollection} {K : Set ℂ} (hK : IsCompact K)
    (hs : Γ.IsSimpleDisjoint)
    (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K)
    (i : Surrounding Γ) :
    depth Γ (occurrenceLoop i.val) = ({j | precedes j i}.ncard : ℕ∞) := by
  let A : Set (Occurrence Γ) := {j | S08.surroundsZero (occurrenceLoop j) ∧
    (occurrenceLoop i.val).trace ⊆ loopInterior (occurrenceLoop j)}
  have hf : A.Finite := finite_ancestors hK hs.1 hb i.property
    (fun hp => OnePoint.infty_notMem_image_coe (hb i.val hp))
  have he : {j : Surrounding Γ | precedes j i} = {j : Surrounding Γ | j.val ∈ A} := by
    ext j
    simp only [mem_setOf_eq, A, j.property, true_and, precedes]
  rw [he, Set.ncard_subtype]
  have hi : A ∩ {j | S08.surroundsZero (occurrenceLoop j)} = A :=
    inter_eq_left.mpr fun _ h => h.1
  change A.encard = ((A ∩ {j | S08.surroundsZero (occurrenceLoop j)}).ncard : ℕ∞)
  rw [hi, hf.cast_ncard_eq]

theorem unique_depth {Γ : LoopCollection} [Infinite (Surrounding Γ)]
    {K : Set ℂ} (hK : IsCompact K) (hs : Γ.IsSimpleDisjoint)
    (hb : ∀ i : Occurrence Γ, (occurrenceLoop i).trace ⊆ pt '' K) (n : ℕ) :
    ∃! i : Surrounding Γ, depth Γ (occurrenceLoop i.val) = n := by
  have hp : ∀ i : Occurrence Γ, pole ∉ (occurrenceLoop i).trace :=
    fun i h => OnePoint.infty_notMem_image_coe (hb i h)
  have hr := rank_bijective (precedes (Γ := Γ)) precedes_irrefl
    (precedes_trans hs hp) (precedes_total hs hp) (finite_precedes hK hs hb)
  obtain ⟨i, hi⟩ := hr.2 n
  refine ⟨i, ?_, fun j hj => ?_⟩
  · change depth Γ (occurrenceLoop i.val) = n
    rw [depth_eq_rank hK hs hb]
    exact congrArg (fun k : ℕ => (k : ℕ∞)) hi
  · apply hr.1
    rw [hi]
    change depth Γ (occurrenceLoop j.val) = n at hj
    rw [depth_eq_rank hK hs hb] at hj
    exact ENat.coe_inj.1 hj

theorem counting_depth_dirac {Γ : LoopCollection} (n : ℕ)
    (hu : ∃! i : Surrounding Γ, depth Γ (occurrenceLoop i.val) = n) :
    ∃! L, counting (aroundAt n) Γ = Measure.dirac L := by
  obtain ⟨i, hi, hu⟩ := hu
  have he : counting (aroundAt n) Γ = Measure.dirac (occurrenceLoop i.val) := by
    apply Measure.ext
    intro A hA
    rw [counting_apply (measurableSet_aroundAt n) Γ hA, Measure.dirac_apply' _ hA]
    rw [tsum_eq_single i.val]
    · simp [aroundAt, S49.around, i.property, hi, Set.indicator_apply]
    · intro j hji
      by_cases hj : (Γ, occurrenceLoop j) ∈ aroundAt n
      · have hej := congrArg Subtype.val (hu ⟨j, hj.1⟩ hj.2)
        exact (hji hej).elim
      · simp [hj]
  refine ⟨occurrenceLoop i.val, he, fun L hL => ?_⟩
  exact MeasureTheory.injective_dirac (hL.symm.trans he)

#print axioms unique_depth
#print axioms counting_depth_dirac
end CriticalFK.P613
