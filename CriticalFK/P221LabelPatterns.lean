import CriticalFK.P221InternalComponents
import CriticalFK.P220RelativeAlgebra

/-! Whole label functions from finitely many external components. Internal
components need not be finite: their relative physical means must be common.
This premise is kept explicit, rather than inferred from finite scalar ranges. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221

theorem finite_component_labels {X T : Type*} [TopologicalSpace X]
    (A V O : Set X) (f : T → X → ℝ) (values : Set ℝ)
    (hvalues : values.Finite)
    (hval : ∀ t x, x ∈ A ∩ V → f t x ∈ values)
    (hcomp : ∀ t x y, x ∈ A ∩ V → y ∈ A ∩ V →
      connectedComponentIn A x = connectedComponentIn A y → f t x = f t y)
    (hpass : (connectedComponentIn A ''
      {x ∈ A ∩ V | ¬ closure (connectedComponentIn A x) ⊆ O}).Finite)
    (hdiff : ∀ s t x y, x ∈ A ∩ V → y ∈ A ∩ V →
      closure (connectedComponentIn A x) ⊆ O →
      closure (connectedComponentIn A y) ⊆ O →
      f s x - f s y = f t x - f t y) :
    (range (fun t x => if x ∈ A ∩ V then f t x else 0)).Finite := by
  let E := connectedComponentIn A ''
    {x ∈ A ∩ V | ¬ closure (connectedComponentIn A x) ⊆ O}
  let : Fintype E := hpass.fintype
  have hex (e : E) : ∃ x, (x ∈ A ∩ V ∧
      ¬ closure (connectedComponentIn A x) ⊆ O) ∧ connectedComponentIn A x = e.val :=
    e.property
  choose rep hrep using hex
  let extCode (t : T) (e : E) := f t (rep e)
  have hext : (range extCode).Finite := by
    apply (Set.Finite.pi' (fun _ : E => hvalues)).subset
    rintro _ ⟨t, rfl⟩ e
    exact hval t (rep e) (hrep e).1.1
  have external (s t : T) (hst : extCode s = extCode t) (x : X)
      (hx : x ∈ A ∩ V) (hxc : ¬ closure (connectedComponentIn A x) ⊆ O) :
      f s x = f t x := by
    let e : E := ⟨connectedComponentIn A x, ⟨x, ⟨hx, hxc⟩, rfl⟩⟩
    calc
      f s x = f s (rep e) := hcomp s x _ hx (hrep e).1.1 (hrep e).2.symm
      _ = f t (rep e) := congrFun hst e
      _ = f t x := (hcomp t x _ hx (hrep e).1.1 (hrep e).2.symm).symm
  by_cases hi : ∃ x ∈ A ∩ V, closure (connectedComponentIn A x) ⊆ O
  · obtain ⟨x₀, hx₀, hc₀⟩ := hi
    let code (t : T) := (extCode t, f t x₀)
    have hcode : (range code).Finite :=
      (hext.prod hvalues).subset (by rintro _ ⟨t, rfl⟩; exact ⟨⟨t, rfl⟩, hval t x₀ hx₀⟩)
    apply P220.finite_range_of_same_fibers code _ hcode
    intro s t hst
    funext x
    by_cases hx : x ∈ A ∩ V
    · simp only [ite_eq_left hx]
      by_cases hc : closure (connectedComponentIn A x) ⊆ O
      · have h := hdiff s t x x₀ hx hx₀ hc hc₀
        have hanchor : f s x₀ = f t x₀ := congrArg Prod.snd hst
        linarith
      · exact external s t (congrArg Prod.fst hst) x hx hc
    · simp only [ite_eq_right hx]
  · apply P220.finite_range_of_same_fibers extCode _ hext
    intro s t hst
    funext x
    by_cases hx : x ∈ A ∩ V
    · simp only [ite_eq_left hx]
      exact external s t hst x hx (fun hc => hi ⟨x, hx, hc⟩)
    · simp only [ite_eq_right hx]

/-- Common physical means, with one offset per caller, supply precisely
the difference identity needed above. The offsets need not be bounded. -/
theorem finite_component_labels_of_offsets {X T : Type*} [TopologicalSpace X]
    (A V O : Set X) (f : T → X → ℝ) (values : Set ℝ)
    (hvalues : values.Finite)
    (hval : ∀ t x, x ∈ A ∩ V → f t x ∈ values)
    (hcomp : ∀ t x y, x ∈ A ∩ V → y ∈ A ∩ V →
      connectedComponentIn A x = connectedComponentIn A y → f t x = f t y)
    (hpass : (connectedComponentIn A ''
      {x ∈ A ∩ V | ¬ closure (connectedComponentIn A x) ⊆ O}).Finite)
    (g : X → ℝ) (offset : T → ℝ)
    (hcommon : ∀ t x, x ∈ A ∩ V → closure (connectedComponentIn A x) ⊆ O →
      f t x = g x - offset t) :
    (range (fun t x => if x ∈ A ∩ V then f t x else 0)).Finite := by
  apply finite_component_labels A V O f values hvalues hval hcomp hpass
  intro s t x y hx hy hxc hyc
  rw [hcommon s x hx hxc, hcommon s y hy hyc,
    hcommon t x hx hxc, hcommon t y hy hyc]
  ring

end CriticalFK.P221
