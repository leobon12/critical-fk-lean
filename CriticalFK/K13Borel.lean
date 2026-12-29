import CriticalFK.K13Unique
import CriticalFK.P599Family
import CriticalFK.P1602Frame

/-! K13, test (A): the tree is a BOREL function of the exploration. `borel_reading` is Lusin separation in the form "a Borel relation with unique
values is contained in the graph of a Borel function". It gives one function for any countable family of surfaces (`determines_countable`,
no gap), and one function for all surfaces from one more statement (`RealizesBorel`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.K13

theorem borel_reading {A B C : Type} [MeasurableSpace A] [StandardBorelSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C] {S : Set (A × B)} (hS : MeasurableSet S) {f : A → C} (hf : Measurable f)
    (hu : ∀ a a' b, (a,b) ∈ S → (a',b) ∈ S → f a = f a') : ∃ F : B → C, Measurable F ∧ ∀ a b, (a,b) ∈ S → f a = F b := by
  let := upgradeStandardBorel B
  obtain ⟨e,he,hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated C
  have hs : ∀ n (β : Bool), AnalyticSet (Prod.snd '' (S ∩ {r : A × B | e (f r.1) n = β})) := fun n β =>
    MeasurableSet.analyticSet_image (hS.inter ((((measurable_pi_apply n).comp he).comp (hf.comp measurable_fst)) (measurableSet_singleton β)))
      measurable_snd
  have hd : ∀ n, Disjoint (Prod.snd '' (S ∩ {r : A × B | e (f r.1) n = true})) (Prod.snd '' (S ∩ {r : A × B | e (f r.1) n = false})) := by
    intro n
    rw [Set.disjoint_left]
    rintro _ ⟨⟨a,b⟩,⟨h1,h2⟩,rfl⟩ ⟨⟨a',b'⟩,⟨h3,h4⟩,h5⟩
    simp only at h5
    subst h5
    have h6 : e (f a) n = true := h2
    have h7 : e (f a') n = false := h4
    rw [hu a a' b' h1 h3, h7] at h6
    cases h6
  choose U hU using fun n => (hs n true).measurablySeparable (hs n false) (hd n)
  let G : B → ℕ → Bool := fun b n => decide (b ∈ U n)
  have hG : Measurable G := measurable_pi_iff.2 fun n => measurable_to_bool (by
    convert (hU n).2.2 using 1; ext b; simp [G])
  obtain ⟨g,hg,hg'⟩ := (he.measurableEmbedding hi).exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  refine ⟨g ∘ G,hg.comp hG,fun a b h => ?_⟩
  have h1 : G b = e (f a) := by
    funext n
    cases h2 : e (f a) n with
    | true => exact decide_eq_true ((hU n).1 ⟨(a,b),⟨h,h2⟩,rfl⟩)
    | false => exact decide_eq_false fun h3 => Set.disjoint_left.1 (hU n).2.1 ⟨(a,b),⟨h,h2⟩,rfl⟩ h3
  rw [Function.comp_apply, h1]
  exact (congrFun hg' (f a)).symm

instance input_standard : StandardBorelSpace Input := P599.surfaceInput_standard
instance slice_standard : StandardBorelSpace Slice := P598.slice_standard
instance slice_nonempty : Nonempty Slice := P598.slice_nonempty
instance data_standard : StandardBorelSpace Data := inferInstance

theorem treePart_measurable : Measurable treePart := (P1602.viewOf_measurable .marks).snd

/-- One Borel function reads the tree in these surfaces. -/
def ReadsTree (F : Data → S12.PrimaryInput × (S12.Address → ℕ → Bool)) (Λ : Measure Input) (q : Kernel Input Data) : Prop :=
  ∀ᵐ r ∂(Λ ⊗ₘ q), treePart r.1 = F r.2

/-- Every set of explorations which contains almost every pair of each surface contains a Borel set with the same property. -/
theorem borel_inside {A : Type} [MeasurableSpace A] {μ : ℕ → Measure A} {P : A → Prop} (h : ∀ i, ∀ᵐ r ∂(μ i), P r) :
    ∃ S : Set A, MeasurableSet S ∧ (∀ r ∈ S, P r) ∧ ∀ i, ∀ᵐ r ∂(μ i), r ∈ S := by
  have h' : ∀ i, ∃ t, {r | P r}ᶜ ⊆ t ∧ MeasurableSet t ∧ μ i t = 0 := fun i => exists_measurable_superset_of_null (h i)
  choose t h1 h2 h3 using h'
  refine ⟨⋃ i, (t i)ᶜ,MeasurableSet.iUnion fun i => (h2 i).compl,fun r hr => ?_,fun i => ?_⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.1 hr
    by_contra hn
    exact hi (h1 i hn)
  · have : ∀ᵐ r ∂(μ i), r ∉ t i := measure_eq_zero_iff_ae_notMem.1 (h3 i)
    filter_upwards [this] with r hr using mem_iUnion.2 ⟨i,hr⟩

/-- **Test (A) for countably many surfaces**: one Borel function of the exploration data is the tree in all of them. No gap. -/
theorem determines_countable (Λ : ℕ → Measure Input) (q : ℕ → Kernel Input Data) (h : ∀ i, IsExploration (q i) (Λ i)) :
    ∃ F, Measurable F ∧ ∀ i, ReadsTree F (Λ i) (q i) := by
  obtain ⟨S,hS,h1,h2⟩ := borel_inside (P := fun r : Input × Data => Realizes r.1 r.2) (μ := fun i => Λ i ⊗ₘ q i) fun i => (h i).shown
  obtain ⟨F,hF,hF'⟩ := borel_reading hS treePart_measurable fun v w D a b => realizes_unique (h1 _ a) (h1 _ b)
  exact ⟨F,hF,fun i => (h2 i).mono fun r hr => hF' r.1 r.2 hr⟩

/-- **Test (A)**, one Borel function for ALL surfaces. -/
def Determines : Prop :=
  ∃ F, Measurable F ∧ ∀ (Λ : Measure Input) (q : Kernel Input Data), IsExploration q Λ → ReadsTree F Λ q

/-- The relation "D is the exploration which v shows" contains a Borel set which is full for every exploration. -/
def RealizesBorel : Prop :=
  ∃ S : Set (Input × Data), MeasurableSet S ∧ (∀ r ∈ S, Realizes r.1 r.2) ∧
    ∀ (Λ : Measure Input) (q : Kernel Input Data), IsExploration q Λ → ∀ᵐ r ∂(Λ ⊗ₘ q), r ∈ S

theorem determines_of (h : RealizesBorel) : Determines := by
  obtain ⟨S,hS,h1,h2⟩ := h
  obtain ⟨F,hF,hF'⟩ := borel_reading hS treePart_measurable fun v w D a b => realizes_unique (h1 _ a) (h1 _ b)
  exact ⟨F,hF,fun Λ q hq => (h2 Λ q hq).mono fun r hr => hF' r.1 r.2 hr⟩

end CriticalFK.K13
#print axioms CriticalFK.K13.determines_countable
#print axioms CriticalFK.K13.determines_of
