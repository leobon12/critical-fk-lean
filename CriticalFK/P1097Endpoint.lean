import CriticalFK.P1020Interfaces

/-! The endpoint implication needs extension only along the open marked ray.
No injectivity of the boundary extension, or distinct endpoint impressions,
is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1097

/-- All boundary values on the marked ray belong to the closure of the
image of every set accumulating on that ray. Openness is unnecessary. -/
theorem boundary_image_subset_closure {X : Type*} [TopologicalSpace X]
    {f : ℂ → X} {b : ℝ → X} {N : Set ℂ}
    (hlim : ∀ x : ℝ, 0 < x → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (b x)))
    (hNH : N ⊆ H)
    (hN : {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N) :
    b '' Ioi 0 ⊆ closure (f '' N) := by
  rintro _ ⟨x, hx, rfl⟩
  have hxN : (x : ℂ) ∈ closure N := hN (by simpa using hx)
  have : (𝓝[N] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxN
  exact mem_closure_of_tendsto ((hlim x hx).mono_left (nhdsWithin_mono _ hNH))
    (eventually_mem_nhdsWithin.mono fun z hz => mem_image_of_mem f hz)

/-- Closure propagation includes contacts approached only at an endpoint
of the marked arc, even when both endpoints have the same physical image. -/
theorem contact_of_boundary_limits {X : Type*} [TopologicalSpace X]
    {f : ℂ → X} {b : ℝ → X} {Q : Set X} {N : Set ℂ}
    (hlim : ∀ x : ℝ, 0 < x → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 (b x)))
    (hcontact : (closure (b '' Ioi 0) ∩ frontier Q).Nonempty)
    (hNH : N ⊆ H)
    (hN : {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N) :
    (closure (f '' N) ∩ frontier Q).Nonempty := by
  obtain ⟨q, hq, hqQ⟩ := hcontact
  exact ⟨q, closure_minimal (boundary_image_subset_closure hlim hNH hN)
    isClosed_closure hq, hqQ⟩

/-- A single endpoint limit supplies the contact hypothesis. -/
theorem contact_of_endpoint_limit {X : Type*} [TopologicalSpace X]
    {b : ℝ → X} {Q : Set X} {q : X}
    (hlim : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 q)) (hq : q ∈ frontier Q) :
    (closure (b '' Ioi 0) ∩ frontier Q).Nonempty := by
  exact ⟨q, mem_closure_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun x hx => mem_image_of_mem b hx), hq⟩

/-- Specialization to the physical chart appearing in `StepRecord`. -/
theorem step_endpoint {U : Window} {chart : ℂ → ℂ} {b : ℝ → ST3.Sphere}
    (hlim : ∀ x : ℝ, 0 < x →
      Tendsto (fun z => pt (chart z)) (𝓝[H] (x : ℂ)) (𝓝 (b x)))
    (hcontact : (closure (b '' Ioi 0) ∩ frontier (onSphere U)).Nonempty) :
    ∀ N : Set ℂ, IsOpen N → N ⊆ H →
      {z : ℂ | z.im = 0 ∧ 0 < z.re} ⊆ closure N →
      (closure (pt '' (chart '' N)) ∩ frontier (onSphere U)).Nonempty := by
  intro N _ hNH hN
  simpa only [image_image, Function.comp_def] using
    contact_of_boundary_limits hlim hcontact hNH hN

#print axioms step_endpoint
#print axioms contact_of_endpoint_limit
end CriticalFK.P1097
