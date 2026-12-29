import CriticalFK.P221Groupings
import Mathlib.Topology.Connected.LocallyConnected

/-! Internal components do not acquire new connections from an exterior
completion. Thus only the finitely many crossing components need finite tags;
there may be infinitely many wholly internal components. Paper p. 101. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

/-- Components are relatively closed in the set in which they are taken. -/
theorem closure_component_inter_subset {X : Type*} [TopologicalSpace X]
    (A : Set X) {x : X} (hx : x ∈ A) :
    closure (connectedComponentIn A x) ∩ A ⊆ connectedComponentIn A x := by
  have hp : IsPreconnected (closure (connectedComponentIn A x) ∩ A) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset A x)) inter_subset_left
  exact hp.subset_connectedComponentIn
    ⟨subset_closure (mem_connectedComponentIn hx), hx⟩ inter_subset_right

/-- A component whose closure stays in the common open region is already a
whole component in every exterior completion. No finiteness of internal
components, and no uniform inradius, is required. -/
theorem internal_component_eq {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (A D O : Set X) (hA : IsOpen A)
    (hDO : D ∩ O = A) {x : X} (hx : x ∈ A)
    (hc : closure (connectedComponentIn A x) ⊆ O) :
    connectedComponentIn D x = connectedComponentIn A x := by
  have hAD : A ⊆ D := by rw [← hDO]; exact inter_subset_left
  refine subset_antisymm ?_ (connectedComponentIn_mono x hAD)
  apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    hA.connectedComponentIn
    ⟨x, mem_connectedComponentIn (hAD hx), mem_connectedComponentIn hx⟩
  intro y hy
  apply closure_component_inter_subset A hx
  refine ⟨hy.1, ?_⟩
  rw [← hDO]
  exact ⟨connectedComponentIn_subset D x hy.2, hc hy.1⟩

/-- Among the local components meeting B, only those reaching outside O can
change their grouping. Their finite relation matrix determines the whole
connectivity reader, including all the infinitely many internal components. -/
theorem finite_extension_connectivity {X T : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] (A B O : Set X) (hA : IsOpen A) (D : T → Set X)
    (hD : ∀ t, D t ∩ O = A)
    (hf : (connectedComponentIn A ''
      {x ∈ A ∩ B | ¬ closure (connectedComponentIn A x) ⊆ O}).Finite) :
    (range (fun t => fun x y : X =>
      decide (x ∈ A ∩ B ∧ y ∈ A ∩ B ∧ y ∈ connectedComponentIn (D t) x))).Finite := by
  let E := {x ∈ A ∩ B | ¬ closure (connectedComponentIn A x) ⊆ O}
  have hAD (t : T) : A ⊆ D t := by rw [← hD t]; exact inter_subset_left
  have he : (connectedComponentIn A '' (A ∩ E)).Finite :=
    hf.subset (image_mono inter_subset_right)
  have hfinite := finite_connectivity_readers A E D hAD he
  let read (f : X → X → Bool) (x y : X) :=
    if x ∈ E ∧ y ∈ E then f x y else
      decide (x ∈ A ∩ B ∧ y ∈ A ∩ B ∧ y ∈ connectedComponentIn A x)
  apply (hfinite.image read).subset
  rintro f ⟨t, rfl⟩
  refine ⟨_, ⟨t, rfl⟩, ?_⟩
  funext x y
  dsimp only [read]
  by_cases hexy : x ∈ E ∧ y ∈ E
  · rw [ite_eq_left hexy]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun h => ⟨hexy.1.1, hexy.2.1, h.2.2⟩,
      fun h => ⟨⟨hexy.1.1.1, hexy.1⟩, ⟨hexy.2.1.1, hexy.2⟩, h.2.2⟩⟩
  · rw [ite_eq_right hexy]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    by_cases hx : x ∈ A ∩ B
    · by_cases hy : y ∈ A ∩ B
      · have heq : y ∈ connectedComponentIn (D t) x ↔ y ∈ connectedComponentIn A x := by
          by_cases hxc : closure (connectedComponentIn A x) ⊆ O
          · rw [internal_component_eq A (D t) O hA (hD t) hx.1 hxc]
          · have hyc : closure (connectedComponentIn A y) ⊆ O := by
              by_contra hyc
              exact hexy ⟨⟨hx, hxc⟩, ⟨hy, hyc⟩⟩
            have hy_eq := internal_component_eq A (D t) O hA (hD t) hy.1 hyc
            rw [component_mem_iff_eq (hAD t hy.1),
              component_mem_iff_eq hy.1]
            constructor
            · intro hh
              have hxC : x ∈ connectedComponentIn A y := by
                rw [← hy_eq, ← hh]
                exact mem_connectedComponentIn (hAD t hx.1)
              exact (connectedComponentIn_eq hxC).symm
            · intro hh
              exact (connectedComponentIn_eq
                (connectedComponentIn_mono y (hAD t)
                  (hh ▸ mem_connectedComponentIn hx.1))).symm
        exact and_congr_right fun _ => and_congr_right fun _ => heq.symm
      · exact ⟨fun h => False.elim (hy h.2.1), fun h => False.elim (hy h.2.1)⟩
    · exact ⟨fun h => False.elim (hx h.1), fun h => False.elim (hx h.1)⟩

/-- The exact S11 grouping reader has finite range when only finitely many
local components can reach the exterior. Infinitely many internal components
are allowed. Openness follows from the actual closed S10 stage traces. -/
theorem finite_caller_groupings_with_internal {T : Type*} (C : T → UnroutedCaller)
    (V B : Window) (hVB : points V ⊆ points B) (A : Fin 2 → Set ℂ)
    (hA : ∀ t k, (points (C t).node.domain \ stageTrace (C t) k) ∩ points B = A k)
    (hfin : ∀ k, (connectedComponentIn (A k) ''
      {x ∈ A k ∩ points V |
        ¬ closure (connectedComponentIn (A k) x) ⊆ points B}).Finite) :
    (range (fun t => componentGrouping (C t) V)).Finite := by
  rcases isEmpty_or_nonempty T with hT | hT
  · let := hT
    exact Set.finite_range _
  obtain ⟨t₀⟩ := hT
  have hk (k : Fin 2) : (range (fun t => componentGrouping (C t) V k)).Finite := by
    let D (t : T) := points (C t).node.domain \ stageTrace (C t) k
    have hop : IsOpen (A k) := by
      rw [← hA t₀ k]
      exact ((C t₀).node.domain.isOpen.sdiff isClosed_closure).inter B.isOpen
    have hf := finite_extension_connectivity (A k) (points V) (points B) hop D
      (fun t => hA t k) (hfin k)
    apply (hf.image (fun f : ℂ → ℂ → Bool =>
      fun i j : ℕ => f (S10.rationalPoint i) (S10.rationalPoint j))).subset
    rintro f ⟨t, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    funext i j
    dsimp only
    rw [componentGrouping_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hi, hj, hc⟩
      exact ⟨hi.2, hj.2, hc⟩
    · rintro ⟨hi, hj, hc⟩
      have hiD : S10.rationalPoint i ∈ D t :=
        connectedComponentIn_nonempty_iff.mp ⟨_, hc⟩
      have hjD := connectedComponentIn_subset _ _ hc
      refine ⟨⟨?_, hi⟩, ⟨?_, hj⟩, hc⟩
      · rw [← hA t k]
        exact ⟨hiD, hVB hi⟩
      · rw [← hA t k]
        exact ⟨hjD, hVB hj⟩
  apply (Set.Finite.pi' hk).subset
  rintro f ⟨t, rfl⟩ k
  exact ⟨t, rfl⟩

/-- Finitely many *joint* local complement alternatives suffice. The finite
union is over alternatives, not over the potentially infinite family of
callers or conditional copies. -/
theorem finite_groupings_of_finite_local_complements {T : Type*}
    (C : T → UnroutedCaller) (V B : Window) (hVB : points V ⊆ points B)
    (hlocal : (range (fun t k =>
      (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite)
    (hfin : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
      (connectedComponentIn A ''
        {x ∈ A ∩ points V | ¬ closure (connectedComponentIn A x) ⊆ points B}).Finite) :
    (range (fun t => componentGrouping (C t) V)).Finite := by
  let localSet (t : T) (k : Fin 2) :=
    (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
  have hf (A : Fin 2 → Set ℂ) (hmem : A ∈ range localSet) :
      (range (fun t : {t // localSet t = A} => componentGrouping (C t.val) V)).Finite := by
    obtain ⟨t₀, rfl⟩ := hmem
    apply finite_caller_groupings_with_internal
      (fun t : {t // localSet t = localSet t₀} => C t.val) V B hVB (localSet t₀)
    · intro t k
      exact congrFun t.property k
    · exact hfin t₀
  apply (hlocal.biUnion hf).subset
  rintro f ⟨t, rfl⟩
  exact mem_iUnion₂.mpr ⟨localSet t, ⟨t, rfl⟩, ⟨t, rfl⟩, rfl⟩

end CriticalFK.P221
