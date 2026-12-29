import CriticalFK.P1302Defs

/-! P1302: the private tapes of the retained disks are fresh given one raw key. The seeds inside
of the retained disks are replaced by a second tape; the shadow of the key does not see them. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01 P562

instance seedLaw_prob : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
instance seedsLaw_prob : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance

/-- Two independent families are one family over the sum of the index types. -/
theorem infinitePi_sum (A B : Type) :
    (Measure.infinitePi fun _ : A ⊕ B => seedLaw).map
      (fun w => ((fun a => w (.inl a)), fun b => w (.inr b))) =
      (Measure.infinitePi fun _ : A => seedLaw).prod (Measure.infinitePi fun _ : B => seedLaw) := by
  have hm : Measurable fun w : A ⊕ B → ℝ => ((fun a => w (.inl a)), fun b => w (.inr b)) := by
    fun_prop
  have hb : Measurable fun z : (A → ℝ) × (B → ℝ) => (Sum.elim z.1 z.2 : A ⊕ B → ℝ) := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have h : (Measure.infinitePi fun _ : A ⊕ B => seedLaw) =
      ((Measure.infinitePi fun _ : A => seedLaw).prod
        (Measure.infinitePi fun _ : B => seedLaw)).map fun z => Sum.elim z.1 z.2 := by
    symm
    apply Measure.eq_infinitePi
    intro s t ht
    rw [Measure.map_apply hb (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
    have he : (fun z : (A → ℝ) × (B → ℝ) => (Sum.elim z.1 z.2 : A ⊕ B → ℝ)) ⁻¹' (s : Set _).pi t =
        ((s.toLeft : Set A).pi fun a => t (.inl a)) ×ˢ
          ((s.toRight : Set B).pi fun b => t (.inr b)) := by
      ext z
      simp [Set.mem_pi]
    rw [he, Measure.prod_prod, Measure.infinitePi_pi _ (fun a _ => ht _),
      Measure.infinitePi_pi _ (fun b _ => ht _)]
    conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := s)]
    rw [Finset.prod_disjSum]
  rw [h, Measure.map_map hm hb]
  exact Measure.map_id

/-- The tape u with the seeds in the range of f taken from v. -/
def mix {A : Type} (f : A → SeedKey) (u v : Seeds) : Seeds := fun s => if s ∈ range f then v s else u s

theorem mix_measurable {A : Type} (f : A → SeedKey) :
    Measurable fun z : Seeds × Seeds => mix f z.1 z.2 := by
  refine measurable_pi_iff.2 fun s => ?_
  unfold mix
  by_cases h : s ∈ range f <;> simp only [h, ite_true, ite_false] <;> fun_prop

/-- The mixed tape is a tape, independent of the seeds which were replaced. -/
theorem mix_law {A : Type} (f : A → SeedKey) (hf : Function.Injective f) :
    (seedsLaw.prod seedsLaw).map (fun z => (mix f z.1 z.2, fun a => z.1 (f a))) =
      seedsLaw.prod (Measure.infinitePi fun _ : A => seedLaw) := by
  let g : SeedKey ⊕ A → SeedKey ⊕ SeedKey :=
    Sum.elim (fun s => if s ∈ range f then .inr s else .inl s) (fun a => .inl (f a))
  have hg : Function.Injective g := by
    rintro (s | a) (t | b) h
    · simp only [g, Sum.elim_inl] at h
      split_ifs at h <;> first | (cases h; done) | (cases h; rfl)
    · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h with hs
      cases h
      exact absurd (mem_range_self b) hs
    · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      split_ifs at h with hs
      cases h
      exact absurd (mem_range_self a) hs
    · simp only [g, Sum.elim_inr] at h
      rw [hf (Sum.inl.inj h)]
  have h1 := Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SeedKey ⊕ SeedKey => seedLaw) hg
  have h2 := infinitePi_sum SeedKey A
  have h3 := infinitePi_sum SeedKey SeedKey
  rw [seedsLaw, ← h3, ← h2, ← h1, Measure.map_map _ (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  · refine congrArg (Measure.map · _) ?_
    funext w
    refine Prod.ext (funext fun s => ?_) rfl
    simp only [Function.comp_apply, mix, g, Sum.elim_inl]
    split_ifs <;> rfl
  · exact (mix_measurable f).prodMk (by fun_prop)

end CriticalFK.P1302
