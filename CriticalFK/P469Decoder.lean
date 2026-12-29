import CriticalFK.P469Path
import CriticalFK.F04StandardBorel
import IGBlueprint.Lib.AeFactor

/-! A path decoder from the two nested trees, and its measurable versions. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

def FitsNests (N : Side → S42.Nest) (v : CornerPath) : Prop :=
  ∃ (a : Side → ℝ) (T : ℝ),
    (∀ s, N s [] = some (0, (a s, T))) ∧
    (∀ s, S42.Fills (N s)) ∧ (∀ s, S42.Shrinks (N s)) ∧
    (∀ s, S42.Traces (N s) (S42.trunkPath v s)) ∧
    v.1 = ENNReal.ofReal (2 / Real.pi * T) ∧
    ∀ t : ℝ≥0, v.1 ≤ (t : ℝ≥0∞) → v.2.val t = 0

theorem FitsNests.unique {N : Side → S42.Nest} {v w : CornerPath}
    (hv : FitsNests N v) (hw : FitsNests N w) : v = w := by
  obtain ⟨a, T, h0, hF, hS, hv, hvT, hv0⟩ := hv
  obtain ⟨b, U, h0', _, _, hw, hwT, hw0⟩ := hw
  have he : U = T := congrArg (fun p : ℝ × (ℝ × ℝ) => p.2.2)
    (Option.some.inj ((h0' .left).symm.trans (h0 .left)))
  subst U
  exact cornerPath_eq_of_traces h0 hF hS hv hw hvT hwT hv0 hw0

def decodeNests (N : Side → S42.Nest) : CornerPath :=
  if h : ∃ v, FitsNests N v then h.choose else (0, S05.constantLengths 0)

theorem decodeNests_eq {N : Side → S42.Nest} {v : CornerPath}
    (h : FitsNests N v) : decodeNests N = v := by
  rw [decodeNests, dite_eq_left ⟨v, h⟩]
  exact FitsNests.unique (Exists.choose_spec (show ∃ w, FitsNests N w from ⟨v, h⟩)) h

/-- Only a measurable full set is needed; the source measure may be infinite. -/
theorem exists_ae_measurable_factor {X Y Z : Type}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {μ : Measure X} {π : X → Y} {φ : X → Z} {ψ : Y → Z}
    (hπ : Measurable π) (hφ : AEMeasurable φ μ)
    (he : ∀ᵐ x ∂μ, φ x = ψ (π x)) :
    ∃ g : Y → Z, Measurable g ∧ ∀ᵐ x ∂μ, φ x = g (π x) := by
  have ha := hφ.ae_eq_mk.and he
  let E := (toMeasurable μ {x | ¬ (φ x = hφ.mk φ x ∧ φ x = ψ (π x))})ᶜ
  have hE : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEa : ∀ᵐ x ∂μ, x ∈ E := by
    rw [ae_iff]
    change μ Eᶜ = 0
    rw [show Eᶜ = toMeasurable μ {x | ¬ (φ x = hφ.mk φ x ∧ φ x = ψ (π x))}
      from compl_compl _, measure_toMeasurable]
    exact ae_iff.1 ha
  have hg : ∀ x ∈ E, φ x = hφ.mk φ x ∧ φ x = ψ (π x) := by
    intro x hx
    by_contra hn
    exact hx (subset_toMeasurable _ _ hn)
  obtain ⟨g, hgm, hge⟩ := IGBlueprint.Lib.AeFactor.exists_factor hπ hφ.measurable_mk hE
    (fun x hx => (hg x hx).1.symm.trans (hg x hx).2)
  refine ⟨g, hgm, hEa.mono fun x hx => ?_⟩
  exact (hg x hx).1.trans (hge x hx)

end CriticalFK.P469

#print axioms CriticalFK.P469.decodeNests_eq
#print axioms CriticalFK.P469.exists_ae_measurable_factor
