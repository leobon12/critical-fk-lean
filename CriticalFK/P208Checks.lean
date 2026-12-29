import CriticalFK.S10DefsPalm

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P208
open S10

def repeatEntries (S : WallSystem) : WallSystem := fun n => S (n / 2)

theorem repeatEntries_measurable : Measurable repeatEntries := by
  exact Measurable.of_eval (fun n => measurable_pi_apply (n / 2))

theorem occurs_repeatEntries (S : WallSystem) (W : Wall) :
    Occurs (repeatEntries S) W ↔ Occurs S W := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n / 2, hn⟩
  · rintro ⟨n, hn⟩
    refine ⟨2 * n, ?_⟩
    simpa [repeatEntries] using hn

theorem sameSystem_repeatEntries (S : WallSystem) :
    SameSystem S (repeatEntries S) := by
  constructor
  · intro W hW
    exact ⟨W, (occurs_repeatEntries S W).2 hW, rfl, rfl, rfl⟩
  · intro W hW
    exact ⟨W, (occurs_repeatEntries S W).1 hW, rfl, rfl, rfl⟩

theorem repeatEntries_not_valid (p : Bool) (S : WallSystem) (W : Wall)
    (hW : Occurs S W) : ¬ ValidSystem p (repeatEntries S) := by
  rintro ⟨_, huniq, _⟩
  rcases hW with ⟨n, hn⟩
  have h₀ : repeatEntries S (2 * n) = some W := by
    simpa [repeatEntries] using hn
  have h₁ : repeatEntries S (2 * n + 1) = some W := by
    simpa [repeatEntries, Nat.add_div] using hn
  have := huniq (2 * n) (2 * n + 1) W W h₀ h₁ rfl
  omega

/-- The selector predicate before K02 incorporated the P208 repair. -/
def OriginalWallMapSpec (p : Bool) (F : AuxiliaryField → WallSystem) : Prop :=
  Measurable F ∧ ∀ᵐ x ∂preliminaryLaw p, SameSystem x.2 (F x.1)

/-- Repetition preserves the entire original choice predicate. -/
theorem wallMapSpec_repeatEntries (p : Bool) (F : AuxiliaryField → WallSystem)
    (hF : OriginalWallMapSpec p F) :
    OriginalWallMapSpec p (fun J => repeatEntries (F J)) := by
  refine ⟨repeatEntries_measurable.comp hF.1, hF.2.mono ?_⟩
  intro x hx
  constructor
  · intro W hW
    rcases hx.1 W hW with ⟨V, hV, hWV⟩
    exact ⟨V, (occurs_repeatEntries _ _).2 hV, hWV⟩
  · intro V hV
    exact hx.2 V ((occurs_repeatEntries _ _).1 hV)

end CriticalFK.P208
