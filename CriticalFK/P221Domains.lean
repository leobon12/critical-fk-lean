import CriticalFK.P221InternalComponents
import Mathlib.Data.Set.Finite.Powerset

/-! Finitely many exterior passages give finitely many exact restricted
domains. This applies to components of a common depth-layer complement;
finiteness of the caller domains themselves is not a premise. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221

/-- A global component crossing O can use only local components which also
reach outside O. Components wholly inside O cannot join it remotely. -/
theorem crossing_component_local_external {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {A G O : Set X} (hA : IsOpen A)
    (hGO : G ∩ O = A) {x y : X}
    (hy : y ∈ connectedComponentIn G x) (hyO : y ∈ O)
    (hc : ¬ closure (connectedComponentIn G x) ⊆ O) :
    y ∈ A ∧ ¬ closure (connectedComponentIn A y) ⊆ O := by
  have hyA : y ∈ A := by
    rw [← hGO]
    exact ⟨connectedComponentIn_subset G x hy, hyO⟩
  refine ⟨hyA, ?_⟩
  intro hi
  have he := internal_component_eq A G O hA hGO hyA hi
  rw [← connectedComponentIn_eq hy] at he
  apply hc
  rwa [he]

/-- All components reaching outside O, across arbitrary completions of A,
have one finite list of exact intersections with V. The list is a family of
unions of local passages, not merely a list of combinatorial types. -/
theorem finite_crossing_component_restrictions {X T : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (A V O : Set X) (hA : IsOpen A) (hVO : V ⊆ O)
    (G : T → Set X) (x : T → X) (hG : ∀ t, G t ∩ O = A)
    (hc : ∀ t, ¬ closure (connectedComponentIn (G t) (x t)) ⊆ O)
    (hf : (connectedComponentIn A ''
      {y ∈ A ∩ V | ¬ closure (connectedComponentIn A y) ⊆ O}).Finite) :
    (range (fun t => connectedComponentIn (G t) (x t) ∩ V)).Finite := by
  let F := connectedComponentIn A ''
    {y ∈ A ∩ V | ¬ closure (connectedComponentIn A y) ⊆ O}
  apply (hf.powerset.image (fun S : Set (Set X) => (⋃₀ S) ∩ V)).subset
  rintro _ ⟨t, rfl⟩
  let D := connectedComponentIn (G t) (x t)
  refine ⟨{L ∈ F | L ⊆ D}, ?_, ?_⟩
  · exact fun _ h => h.1
  · apply Set.ext
    intro y
    constructor
    · rintro ⟨⟨L, ⟨_, hLD⟩, hyL⟩, hyV⟩
      exact ⟨hLD hyL, hyV⟩
    · rintro ⟨hyD, hyV⟩
      obtain ⟨hyA, hyc⟩ := crossing_component_local_external hA (hG t)
        hyD (hVO hyV) (hc t)
      have hAG : A ⊆ G t := by rw [← hG t]; exact inter_subset_left
      have hLD : connectedComponentIn A y ⊆ D := by
        rw [show D = connectedComponentIn (G t) y from connectedComponentIn_eq hyD]
        exact connectedComponentIn_mono y hAG
      exact ⟨⟨connectedComponentIn A y,
        ⟨⟨y, ⟨⟨hyA, hyV⟩, hyc⟩, rfl⟩, hLD⟩,
        mem_connectedComponentIn hyA⟩, hyV⟩

/-- A finite union over whole local-layer alternatives preserves joint
finiteness over copies, levels, and component choices. -/
theorem finite_crossing_restrictions_of_finite_complements {X T : Type*}
    [TopologicalSpace X] [LocallyConnectedSpace X]
    (V O : Set X) (hVO : V ⊆ O) (G : T → Set X) (x : T → X)
    (hopen : ∀ t, IsOpen (G t ∩ O))
    (hlocal : (range (fun t => G t ∩ O)).Finite)
    (hc : ∀ t, ¬ closure (connectedComponentIn (G t) (x t)) ⊆ O)
    (hf : ∀ t, let A := G t ∩ O
      (connectedComponentIn A ''
        {y ∈ A ∩ V | ¬ closure (connectedComponentIn A y) ⊆ O}).Finite) :
    (range (fun t => connectedComponentIn (G t) (x t) ∩ V)).Finite := by
  have hpart (A : Set X) (hA : A ∈ range (fun t => G t ∩ O)) :
      (range (fun t : {t // G t ∩ O = A} =>
        connectedComponentIn (G t.val) (x t.val) ∩ V)).Finite := by
    obtain ⟨t₀, rfl⟩ := hA
    exact finite_crossing_component_restrictions (G t₀ ∩ O) V O (hopen t₀) hVO
      (fun t : {t // G t ∩ O = G t₀ ∩ O} => G t.val)
      (fun t => x t.val) (fun t => t.property) (fun t => hc t.val) (hf t₀)
  apply (hlocal.biUnion hpart).subset
  rintro _ ⟨t, rfl⟩
  exact mem_iUnion₂.mpr ⟨G t ∩ O, ⟨t, rfl⟩, ⟨t, rfl⟩, rfl⟩

end CriticalFK.P221
