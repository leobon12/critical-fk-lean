import CriticalFK.S11StatementsShields
import Mathlib.Data.Set.Finite.Powerset

/-! Exact consequences of the relative-array clause of L6.10. Representatives
are selected jointly over a finite family of shields and over all copies.
The resulting sublevel sets are wall-arc readouts; their identification with
the S10 half-layers is not included in the definition. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

def protectedArc (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (a : DirectedPortion) : Prop :=
  a.Nontrivial ∧ a.trace ⊆ H.inside ∧ localArcDepth d (J 0) (roots 0) a < ⊤

def relativeArcProfile (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (a : DirectedPortion) : ℤ :=
  if protectedArc d J roots H a then
    ((localArcDepth d (J s) (roots s) a).toNat : ℤ) - origins s else 0

/-- The mask is retained: a zero junk value outside the mask must not insert
an unrelated arc at level zero. -/
def relativeArcSublevels (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : SharedShield) (origins : ℕ → ℤ) (s : ℕ) (n : ℤ) : Set Sph :=
  closure (⋃ a : DirectedPortion, ⋃ (_ : protectedArc d J roots H a ∧
    relativeArcProfile d J roots H origins s a ≤ n), a.trace)

theorem relativeArcSublevels_congr (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (H : SharedShield) (origins : ℕ → ℤ) {s t : ℕ}
    (h : relativeArcProfile d J roots H origins s =
      relativeArcProfile d J roots H origins t) :
    relativeArcSublevels d J roots H origins s =
      relativeArcSublevels d J roots H origins t := by
  funext n
  simp only [relativeArcSublevels, h]

/-- A finite range has finitely many representatives in its original index
space. The same representative preserves the entire readout. -/
theorem finite_range_representatives {T A : Type*} (f : T → A)
    (hf : (range f).Finite) :
    ∃ reps : Finset T, ∀ t, ∃ u ∈ reps, f t = f u := by
  let pick : range f → T := fun a => Classical.choose a.property
  have hp (a : range f) : f (pick a) = a.val := Classical.choose_spec a.property
  let : Fintype (range f) := hf.fintype
  refine ⟨Finset.univ.image pick, ?_⟩
  intro t
  let a : range f := ⟨f t, mem_range_self t⟩
  exact ⟨pick a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩, (hp a).symm⟩

/-- One finite list of representatives works for all shields simultaneously.
No cutoff has been chosen, and equality holds at every relative level. -/
theorem joint_shield_representatives {I : Type*} [Finite I]
    (d : DepthReader) (J : ExtensionArray) (roots : ℕ → ℕ)
    (H : I → SharedShield) (hH : ∀ i, RelativeArrays d J roots (H i)) :
    ∃ origins : I → ℕ → ℤ, (∀ i s, Even (origins i s)) ∧
      ∃ reps : Finset ℕ, ∀ s, ∃ t ∈ reps,
        (∀ i, relativeArcProfile d J roots (H i) (origins i) s =
          relativeArcProfile d J roots (H i) (origins i) t) ∧
        ∀ i, relativeArcSublevels d J roots (H i) (origins i) s =
          relativeArcSublevels d J roots (H i) (origins i) t := by
  choose origins heven hrange using fun i => (hH i).2
  let profile := fun s i => relativeArcProfile d J roots (H i) (origins i) s
  have hfinite : (range profile).Finite := by
    apply (Set.Finite.pi' (fun i => hrange i)).subset
    rintro _ ⟨s, rfl⟩ i
    refine ⟨s, ?_⟩
    funext a
    simp only [profile, relativeArcProfile, protectedArc]
    by_cases hp : a.Nontrivial ∧ a.trace ⊆ (H i).inside ∧
        localArcDepth d (J 0) (roots 0) a < ⊤
    · exact (ite_eq_left hp).trans (ite_eq_left hp).symm
    · exact (ite_eq_right hp).trans (ite_eq_right hp).symm
  obtain ⟨reps, hreps⟩ := finite_range_representatives profile hfinite
  refine ⟨origins, heven, reps, ?_⟩
  intro s
  obtain ⟨t, ht, he⟩ := hreps s
  exact ⟨t, ht, fun i => congrFun he i,
    fun i => relativeArcSublevels_congr d J roots (H i) (origins i) (congrFun he i)⟩

/-- This is the representative-selection part of the paper's mesh argument.
It uses exactly the second conjunct of `RelativeArrays`; depth formulas and
the separate shield-difference vectors are not needed for this deduction. -/
theorem joint_shield_representatives_of (h : S11.L6_10) :
    ForComparisons fun d J roots K U =>
      ∀ z ∈ K, CommonInternalAt d J roots U z ∨
        ∃ V B shields, ShieldAt d J roots U z V B shields ∧
          ∃ origins : Fin shields.length → ℕ → ℤ,
            (∀ i s, Even (origins i s)) ∧
            ∃ reps : Finset ℕ, ∀ s, ∃ t ∈ reps,
              ∀ i, relativeArcSublevels d J roots (shields.get i) (origins i) s =
                relativeArcSublevels d J roots (shields.get i) (origins i) t := by
  intro d hd K U p q hb κ hκ
  filter_upwards [h d hd K U p q hb κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr z hz
  rcases hJ roots hr z hz with hi | ⟨V, B, shields, hs, hA⟩
  · exact Or.inl hi
  · refine Or.inr ⟨V, B, shields, hs, ?_⟩
    obtain ⟨origins, heven, reps, hreps⟩ := joint_shield_representatives d J roots
      (fun i : Fin shields.length => shields.get i)
      (fun i => (hA _ (List.get_mem _ _)).1)
    refine ⟨origins, heven, reps, ?_⟩
    intro s
    obtain ⟨t, ht, -, he⟩ := hreps s
    exact ⟨t, ht, he⟩

end CriticalFK.P221
