import CriticalFK.S48DefsFinite

/-! P488: a tape is glued from its root sequence and the tapes of the pieces; a measurable choice in a countable set. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical unitInterval
namespace CriticalFK.P488

abbrev Root := ℕ → I
def rootLaw : Measure Root := Measure.infinitePi fun _ => volume
instance : IsProbabilityMeasure rootLaw := by unfold rootLaw; infer_instance
instance : IsProbabilityMeasure S48.tapeLaw := by unfold S48.tapeLaw; infer_instance

def glue (z : Root × (ℕ → S48.Tape)) : S48.Tape
  | [] => z.1
  | i :: v => z.2 i v

lemma measurable_glue : Measurable glue := by
  refine Measurable.of_eval fun a => ?_
  cases a with
  | nil => exact measurable_fst
  | cons i v => exact (measurable_pi_apply v).comp ((measurable_pi_apply i).comp measurable_snd)

lemma glue_split (τ : S48.Tape) : glue (τ [], fun i => S48.childTape τ i) = τ := by
  funext a; cases a <;> rfl

theorem glue_law : (rootLaw.prod (Measure.infinitePi fun _ : ℕ => S48.tapeLaw)).map glue = S48.tapeLaw := by
  -- the tapes of the pieces as one family
  let cons : ℕ × List ℕ → List ℕ := fun p => p.1 :: p.2
  have hcons : Function.Injective cons := by
    rintro ⟨i, v⟩ ⟨j, w⟩ h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h; rfl
  let F : Root × (ℕ × List ℕ → Root) → S48.Tape := fun z a => match a with | [] => z.1 | i :: v => z.2 (i, v)
  have hF : Measurable F := by
    refine Measurable.of_eval fun a => ?_
    cases a with
    | nil => exact measurable_fst
    | cons i v => exact (measurable_pi_apply (i, v)).comp measurable_snd
  have h3 : (Measure.infinitePi fun _ : ℕ × List ℕ => rootLaw).map (MeasurableEquiv.curry ℕ (List ℕ) Root) =
      Measure.infinitePi fun _ : ℕ => S48.tapeLaw := Measure.infinitePi_map_curry fun _ _ => rootLaw
  have e1 : (rootLaw.prod (Measure.infinitePi fun _ : ℕ => S48.tapeLaw)).map glue =
      (rootLaw.prod (Measure.infinitePi fun _ : ℕ × List ℕ => rootLaw)).map F := by
    have hp := Measure.map_prod_map rootLaw (Measure.infinitePi fun _ : ℕ × List ℕ => rootLaw) measurable_id
      (MeasurableEquiv.measurable (MeasurableEquiv.curry ℕ (List ℕ) Root))
    rw [Measure.map_id, h3] at hp
    rw [hp, Measure.map_map measurable_glue (measurable_id.prodMap (MeasurableEquiv.measurable _))]
    congr 1
  rw [e1]
  change _ = Measure.infinitePi fun _ : List ℕ => rootLaw
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hF (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i)]
  let t' : Set Root := if [] ∈ s then t [] else univ
  let s' : Finset (ℕ × List ℕ) := s.preimage cons hcons.injOn
  have h2 : F ⁻¹' (s : Set (List ℕ)).pi t = t' ×ˢ (s' : Set (ℕ × List ℕ)).pi fun p => t (cons p) := by
    ext ⟨r, c⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, s', Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_, fun p hp => h (cons p) hp⟩
      simp only [t']
      split_ifs with hs
      · exact h [] hs
      · trivial
    · rintro ⟨h, h'⟩ (_ | ⟨i, v⟩) hk
      · simp only [t', hk, ite_true] at h; exact h
      · exact h' (i, v) hk
  have h4 := Finset.prod_preimage cons s hcons.injOn (fun a => if a = [] then 1 else rootLaw (t a)) (by
    intro a _ ha
    cases a with
    | nil => simp
    | cons i v => exact absurd ⟨(i, v), rfl⟩ ha)
  rw [h2, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ => ht _]
  have h5 : ∏ p ∈ s', rootLaw (t (cons p)) = ∏ a ∈ s, if a = [] then 1 else rootLaw (t a) := by
    rw [← h4]; exact Finset.prod_congr rfl fun p _ => by simp [cons]
  rw [h5]
  by_cases hs : [] ∈ s
  · rw [← Finset.mul_prod_erase s _ hs, ← Finset.mul_prod_erase s (fun a => rootLaw (t a)) hs]
    simp only [t', hs, ite_true, one_mul]
    congr 1
    exact Finset.prod_congr rfl fun a ha => by simp [Finset.ne_of_mem_erase ha]
  · simp only [t', hs, ite_false, measure_univ, one_mul]
    exact Finset.prod_congr rfl fun a ha => by
      have : a ≠ [] := fun h => hs (h ▸ ha)
      simp [this]

/-- A measurable choice of an index in a countable set. -/
theorem exists_pick {X D : Type} [MeasurableSpace X] [MeasurableSpace D] [DiscreteMeasurableSpace D] [Countable D]
    [Nonempty D] {E : D → Set X} (hE : ∀ d, MeasurableSet (E d)) :
    ∃ ψ : X → D, Measurable ψ ∧ ∀ x d, x ∈ E d → x ∈ E (ψ x) := by
  obtain ⟨e, he⟩ := exists_surjective_nat D
  have hex : ∀ x, ∃ n, x ∈ E (e n) ∨ ∀ m, x ∉ E (e m) := fun x => by
    by_cases h : ∃ n, x ∈ E (e n)
    · exact h.imp fun n hn => .inl hn
    · exact ⟨0, .inr fun m hm => h ⟨m, hm⟩⟩
  refine ⟨fun x => e (Nat.find (hex x)), (Measurable.of_discrete (f := e)).comp (measurable_find _ fun n => ?_), fun x d hx => ?_⟩
  · have : {x | x ∈ E (e n) ∨ ∀ m, x ∉ E (e m)} = E (e n) ∪ ⋂ m, (E (e m))ᶜ := by ext; simp
    rw [this]
    exact (hE _).union (.iInter fun m => (hE _).compl)
  · obtain ⟨n, rfl⟩ := he d
    exact (Nat.find_spec (hex x)).resolve_right fun h => h n hx

end CriticalFK.P488
#print axioms CriticalFK.P488.glue_law
