import CriticalFK.P612Cap
import CriticalFK.P612ShiftLoops
import Mathlib.Topology.Connected.Clopen

/-! P612: recovering loop traces on the sphere from their finite parts. -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P612
open S41 S49 ST3 Lib.N16_1Fin

theorem loop_trace_connected (L : Loop) : IsConnected L.trace :=
  isConnected_range (Quot.out L : ParametrizedLoop).continuous

theorem loop_trace_compact (L : Loop) : IsCompact L.trace :=
  isCompact_range (Quot.out L : ParametrizedLoop).continuous

theorem flat_subset_union_pole {A B : Set Sph} (h : flat A ⊆ flat B) : A ⊆ B ∪ {pole} := by
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z => exact Or.inl (h hz)

theorem connected_flat_eq {A B : Set Sph} (hcA : IsConnected A) (hcB : IsConnected B)
    (hA : IsClosed A) (hB : IsClosed B) (he : flat A = flat B) : A = B := by
  have key {A B : Set Sph} (hc : IsPreconnected A) (hB : IsClosed B)
      (hn : B.Nonempty) (he : flat A = flat B) : A ⊆ B := by
    have hsub := flat_subset_union_pole he.subset
    by_cases hp : pole ∈ B
    · exact hsub.trans (union_subset subset_rfl (singleton_subset_iff.2 hp))
    have hd : A ∩ (B ∩ {pole}) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨_, hz, rfl⟩
      exact hp hz
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc B {pole} hB isClosed_singleton hsub hd with h | h
    · exact h
    · have hB' : B ⊆ {pole} := by
        intro z hz
        induction z using OnePoint.rec with
        | infty => rfl
        | coe z =>
            have hz' : pt z ∈ A := by change z ∈ flat A; rw [he]; exact hz
            exact (OnePoint.coe_ne_infty z (h hz')).elim
      obtain ⟨z, hz⟩ := hn
      exact False.elim (hp (mem_singleton_iff.1 (hB' hz) ▸ hz))
  exact Subset.antisymm (key hcA.2 hB hcB.1 he) (key hcB.2 hA hcA.1 he.symm)

theorem flat_outside_iff (A : Set Sph) (K : Set ℂ) :
    flat A ⊆ closedH \ K ↔ A ⊆ closure half \ (pt '' K) := by
  constructor
  · intro h z hz
    induction z using OnePoint.rec with
    | infty => exact ⟨Lib.N1_1.pole_mem_closure_half, by
        rintro ⟨w, _, he⟩; exact OnePoint.coe_ne_infty w he⟩
    | coe z => exact ⟨P439.pt_closed.2 (h hz).1,
        fun hh => (h hz).2 ((pt_mem_image K z).1 hh)⟩
  · intro h z hz
    have hm := h hz
    exact ⟨P439.pt_closed.1 hm.1, by simpa only [pt_mem_image] using hm.2⟩

theorem cap_loop_trace {x y : Decor} {K K' : Set ℂ} {ξ ξ' : ℂ} {φ : ℂ → ℂ}
    (M : DMatch x y K K' ξ ξ' φ) (Hh : FineLengths x.1) (Hk : FineLengths y.1)
    (hc : IsCompact K) (hs : K ⊆ H) {L L' : Loop}
    (hL : flat L.trace ⊆ closedH \ K) (he : flat L'.trace = φ '' flat L.trace) :
    L'.trace = atInfinity φ '' L.trace := by
  have hcont := (cap_continuous M.surf Hh Hk hc hs).mono ((flat_outside_iff L.trace K).1 hL)
  exact connected_flat_eq (loop_trace_connected L')
    ((loop_trace_connected L).image _ hcont)
    (loop_trace_compact L').isClosed ((loop_trace_compact L).image_of_continuousOn hcont).isClosed
    (he.trans (flat_atInfinity_image φ L.trace).symm)

theorem loopsBy_equiv {Γ Δ : LoopCollection} {F : SphereMap}
    (Hf : LoopsBy F univ univ Γ Δ) :
    ∃ e : Occurrence Δ ≃ Occurrence Γ, ∀ i,
      (occurrenceLoop (e i)).trace = F '' (occurrenceLoop i).trace := by
  obtain ⟨e, he⟩ := Hf
  let E : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ univ} ≃ Occurrence Γ :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, subset_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans E, fun i => (he i).2.2⟩

theorem mob_clear {Γ Δ : LoopCollection} {F : SphereMap} (hf : Mob F)
    (Hf : LoopsBy F univ univ Γ Δ) {K : Set ℂ} (hc : IsCompact K)
    (Hc : Clear Γ K) : Clear Δ (mobHole F K) := by
  obtain ⟨e, he⟩ := loopsBy_equiv Hf
  intro i
  rcases Hc (e i) with hi | hi
  · left
    intro z hz
    apply (mob_outside hf K z).1
    exact ((flat_outside_iff _ K).1 hi) (he i ▸ mem_image_of_mem F hz)
  · have hsub : (occurrenceLoop (e i)).trace ⊆ (pt '' K) ∪ {pole} := by
      apply flat_subset_union_pole
      intro z hz
      exact mem_image_of_mem pt (hi hz)
    have hd : (occurrenceLoop (e i)).trace ∩ ((pt '' K) ∩ {pole}) = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      rintro z ⟨_, ⟨w, _, hew⟩, rfl⟩
      exact OnePoint.coe_ne_infty w hew
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (loop_trace_connected _).2
      (pt '' K) {pole} (hc.image OnePoint.continuous_coe).isClosed isClosed_singleton hsub hd with hi | hi
    · right
      intro z hz
      exact hi (he i ▸ mem_image_of_mem F hz)
    · left
      intro z hz
      have hz' := mem_singleton_iff.1 (hi (he i ▸ mem_image_of_mem F hz))
      apply (mob_outside hf K z).1
      rw [hz']
      exact ⟨Lib.N1_1.pole_mem_closure_half, by
        rintro ⟨w, _, hew⟩; exact OnePoint.coe_ne_infty w hew⟩

end CriticalFK.P612
