import Mathlib.Probability.Independence.InfinitePi

/-! Events of an iid array which read disjoint finite blocks of coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P574

/-- The event reads only the coordinates in `I`. -/
def Dep {ι X : Type*} (I : Set ι) (A : Set (ι → X)) : Prop :=
  ∀ x y : ι → X, (∀ i ∈ I, x i = y i) → (x ∈ A ↔ y ∈ A)

section dep
variable {ι X : Type*}
lemma Dep.mono {I J : Set ι} {A : Set (ι → X)} (h : Dep I A) (hIJ : I ⊆ J) : Dep J A :=
  fun x y hxy => h x y fun i hi => hxy i (hIJ hi)
lemma Dep.compl {I : Set ι} {A : Set (ι → X)} (h : Dep I A) : Dep I Aᶜ :=
  fun x y hxy => not_congr (h x y hxy)
lemma Dep.inter {I : Set ι} {A B : Set (ι → X)} (h : Dep I A) (h' : Dep I B) : Dep I (A ∩ B) :=
  fun x y hxy => and_congr (h x y hxy) (h' x y hxy)
lemma Dep.biInter {κ : Type*} {S : Set κ} {I : Set ι} {A : κ → Set (ι → X)}
    (h : ∀ k ∈ S, Dep I (A k)) : Dep I (⋂ k ∈ S, A k) := fun x y hxy => by
  simp only [mem_iInter]
  exact forall₂_congr fun k hk => h k hk x y hxy
end dep

variable {ι X : Type*} [MeasurableSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]

def iid (ι : Type*) : Measure (ι → X) := Measure.infinitePi fun _ : ι => ρ
instance : IsProbabilityMeasure (iid ρ ι) := by unfold iid; infer_instance

lemma exists_restrict {ι X : Type*} [MeasurableSpace X] [Nonempty X] {I : Finset ι} {A : Set (ι → X)} (hA : MeasurableSet A)
    (h : Dep (I : Set ι) A) :
    ∃ B : Set (I → X), MeasurableSet B ∧ A = (fun x (i : I) => x i) ⁻¹' B := by
  have x0 : X := Classical.arbitrary X
  let e : (I → X) → (ι → X) := fun y i => if hi : i ∈ I then y ⟨i,hi⟩ else x0
  have he : Measurable e := measurable_pi_iff.mpr fun i => by
    by_cases hi : i ∈ I
    · simpa only [e, hi, dite_true] using measurable_pi_apply (⟨i,hi⟩ : I)
    · simpa only [e, hi, dite_false] using measurable_const
  refine ⟨e ⁻¹' A, he hA, ?_⟩
  ext x
  refine h _ _ fun i hi => ?_
  have hi' : i ∈ I := hi
  simp [e, hi']

lemma block_mul {I J : Finset ι} (hIJ : Disjoint I J) {A B : Set (ι → X)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAI : Dep (I : Set ι) A) (hBJ : Dep (J : Set ι) B) :
    iid ρ ι (A ∩ B) = iid ρ ι A * iid ρ ι B := by
  have := nonempty_of_isProbabilityMeasure ρ
  obtain ⟨A',hA',rfl⟩ := exists_restrict hA hAI
  obtain ⟨B',hB',rfl⟩ := exists_restrict hB hBJ
  have hi : iIndepFun (fun (i : ι) (x : ι → X) => x i) (iid ρ ι) :=
    iIndepFun_infinitePi (P := fun _ : ι => ρ) (X := fun _ x => x) (fun _ => measurable_id)
  exact (hi.indepFun_finset I J hIJ fun i => measurable_pi_apply i).measure_inter_preimage_eq_mul
    _ _ hA' hB'

lemma block_prod {κ : Type*} (S : Finset κ) (I : κ → Finset ι) (A : κ → Set (ι → X))
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (I a) (I b))
    (hm : ∀ a ∈ S, MeasurableSet (A a)) (hA : ∀ a ∈ S, Dep (I a : Set ι) (A a)) :
    iid ρ ι (⋂ a ∈ S, A a) = ∏ a ∈ S, iid ρ ι (A a) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih (fun b hb c hc => hd b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))
        (fun b hb => hm b (Finset.mem_insert_of_mem hb))
        (fun b hb => hA b (Finset.mem_insert_of_mem hb))]
    have hdis : Disjoint (I a) (S.biUnion I) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb => hd a (Finset.mem_insert_self _ _) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    refine block_mul ρ hdis (hm a (Finset.mem_insert_self _ _))
      (Finset.measurableSet_biInter S fun b hb => hm b (Finset.mem_insert_of_mem hb))
      (hA a (Finset.mem_insert_self _ _)) (Dep.biInter fun b hb => ?_)
    exact (hA b (Finset.mem_insert_of_mem hb)).mono
      (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem I hb))

/-- Reading an iid array along an injection gives an iid array. -/
lemma iid_comp {κ : Type*} {f : κ → ι} (hf : Function.Injective f) :
    (iid ρ ι).map (fun x k => x (f k)) = iid ρ κ :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ι => ρ) hf

end CriticalFK.P574
