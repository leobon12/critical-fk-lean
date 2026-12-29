import CriticalFK.ST3Loops
import Mathlib.Topology.Homeomorph.Lemmas

/-! A Jordan boundary determines its simple, unrooted, unoriented loop class.
The simplicity premise is essential: trace equality alone forgets winding. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace CriticalFK.P38
open ST3

theorem loopOf_eq_of_injective_range (η ζ : ParametrizedLoop)
    (hη : Function.Injective η) (hζ : Function.Injective ζ)
    (hr : Set.range η = Set.range ζ) : loopOf η = loopOf ζ := by
  let eη := (η.continuous.isClosedEmbedding hη).isEmbedding.toHomeomorph
  let eζ := (ζ.continuous.isClosedEmbedding hζ).isEmbedding.toHomeomorph
  let e : LoopCircle ≃ₜ LoopCircle :=
    (eη.trans (Homeomorph.setCongr hr)).trans eζ.symm
  have he (t : LoopCircle) : ζ (e t) = η t := by
    exact congrArg Subtype.val (eζ.apply_symm_apply ((Homeomorph.setCongr hr) (eη t)))
  have hc : P12.reparam ζ e = η := by
    ext t
    exact he t
  apply Quot.sound
  change P12.frechet η ζ = 0
  have hle := P12.frechet_le η ζ e
  rw [hc, dist_self] at hle
  exact le_antisymm hle (P12.frechet_nonneg η ζ)

theorem simple_loop_eq_of_trace {a b : Loop}
    (ha : a.IsSimple) (hb : b.IsSimple) (ht : a.trace = b.trace) : a = b := by
  obtain ⟨η, rfl, hη⟩ := ha
  obtain ⟨ζ, rfl, hζ⟩ := hb
  rw [trace_loopOf, trace_loopOf] at ht
  exact loopOf_eq_of_injective_range η ζ hη hζ ht

theorem simple_loop_trace_injective :
    Function.Injective (fun a : {a : Loop // a.IsSimple} => a.val.trace) := by
  intro a b h
  exact Subtype.ext (simple_loop_eq_of_trace a.property b.property h)

#print axioms simple_loop_eq_of_trace

end CriticalFK.P38
