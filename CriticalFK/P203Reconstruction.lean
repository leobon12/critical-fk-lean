import CriticalFK.P203FieldCoordinates
import CriticalFK.P203SphereAssembly

/-! The reconstruction obligation is countable and local. All local
readouts here still take values in the actual distribution quotient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open S10

theorem reconstruction_iff_local (Q : Measure WallSample) :
    (∃ R : WallSystem → AuxiliaryField, Measurable R ∧
      ∀ᵐ x ∂Q, R x.2 = x.1) ↔
    ∀ n : ℕ, ∃ R : WallSystem → LocalAuxiliaryField (fieldBall n),
      Measurable R ∧ ∀ᵐ x ∂Q, R x.2 = localField (fieldBall n) x.1 := by
  constructor
  · rintro ⟨R, hm, he⟩ n
    refine ⟨localField (fieldBall n) ∘ R, (measurable_localField _).comp hm, ?_⟩
    exact he.mono fun x hx => congrArg (localField (fieldBall n)) hx
  · intro h
    choose R hm he using h
    let F (S : WallSystem) (n : ℕ) := R n S
    have hF : Measurable F := Measurable.of_eval hm
    refine ⟨fieldDecode ∘ F, measurable_fieldDecode.comp hF, ?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx
    have hc : F x.2 = fieldCoordinates x.1 := funext hx
    change fieldDecode (F x.2) = x.1
    rw [hc, fieldDecode_coordinates]

/-- Exact equivalent of the target. Its right-hand side remains an open
construction problem; this is not the requested final `U6_1b_of`. -/
theorem U6_1b_iff_local_reconstruction : U6_1b ↔
    ∀ p : Bool, PreliminaryCoupling p (preliminaryLaw p) ∧
      ∀ n : ℕ, ∃ R : WallSystem → LocalAuxiliaryField (fieldBall n),
        Measurable R ∧ ∀ᵐ x ∂preliminaryLaw p,
          R x.2 = localField (fieldBall n) x.1 := by
  rw [U6_1b_iff_coupling_reconstruction]
  exact forall_congr' fun p => and_congr_right fun _ =>
    reconstruction_iff_local (preliminaryLaw p)

end CriticalFK.P203
