import CriticalFK.P613Charts

/-! P613: comparison of two closed annular charts. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P613
open S49

/-- The inverse on a larger closed set agrees with the holomorphic inverse. -/
theorem inverse_hol {A B : Set ℂ} {f : ℂ → ℂ} (hA : IsOpen A)
    (hAB : A ⊆ B) (hd : DifferentiableOn ℂ f A) (hi : InjOn f B) :
    DifferentiableOn ℂ (Function.invFunOn f B) (f '' A) := by
  apply (Lib.N79_1Cut.isOpen_image_and_inverse hA hd (hi.mono hAB)).2.congr
  rintro _ ⟨z, hz, rfl⟩
  rw [hi.leftInvOn_invFunOn (hAB hz), (hi.mono hAB).leftInvOn_invFunOn hz]

def annularChange (r : ℝ) (a b : ℂ → ℂ) : ℂ → ℂ :=
  b ∘ Function.invFunOn a (P615.cring r)

theorem annularChange_apply {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (P615.cring r)) {z : ℂ} (hz : z ∈ P615.cring r) :
    annularChange r a b (a z) = b z := by
  simp only [annularChange, Function.comp_apply, hi.leftInvOn_invFunOn hz]

theorem annularChange_cont {r : ℝ} {a b : ℂ → ℂ}
    (hc : ContinuousOn a (P615.cring r)) (hc' : ContinuousOn b (P615.cring r))
    (hi : InjOn a (P615.cring r)) :
    ContinuousOn (annularChange r a b) (a '' P615.cring r) :=
  hc'.comp (P30.continuousOn_inv_compact (P615.isCompact_cring r) hc hi)
    (fun _ hz => Function.invFunOn_mem hz)

theorem annularChange_inj {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (P615.cring r)) (hi' : InjOn b (P615.cring r)) :
    InjOn (annularChange r a b) (a '' P615.cring r) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
  rw [annularChange_apply hi hz, annularChange_apply hi hw] at he
  exact congrArg a (hi' hz hw he)

theorem annularChange_image {r : ℝ} {a b : ℂ → ℂ}
    (hi : InjOn a (P615.cring r)) {A : Set ℂ} (hA : A ⊆ P615.cring r) :
    annularChange r a b '' (a '' A) = b '' A := by
  rw [← image_comp]
  apply image_congr
  exact fun z hz => annularChange_apply hi (hA hz)

theorem annularChange_hol {r : ℝ} {a b : ℂ → ℂ}
    (ha : DifferentiableOn ℂ a (ring r)) (hb : DifferentiableOn ℂ b (ring r))
    (hi : InjOn a (P615.cring r)) :
    DifferentiableOn ℂ (annularChange r a b) (a '' ring r) := by
  have hs : ring r ⊆ P615.cring r := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  apply hb.comp (inverse_hol (P615.isOpen_ring r) hs ha hi)
  rintro _ ⟨z, hz, rfl⟩
  rw [hi.leftInvOn_invFunOn (hs hz)]
  exact hz

/-- The common lower boundary of the two charts is the unit circle. -/
theorem annularChange_circle {r : ℝ} {U U' K K' : Set ℂ} {p p' : ℂ}
    {a b : ℂ → ℂ} (ha : P615.FullChart r U K p a)
    (hb : P615.FullChart r U' K' p' b) (hi : InjOn a (P615.cring r)) :
    annularChange r a b '' S04.boundaryCircle = S04.boundaryCircle := by
  have hs : sphere (0 : ℂ) r ⊆ P615.cring r := by
    intro z hz
    have hn : ‖z‖ = r := by simpa using hz
    exact ⟨hn.ge, hn.le.trans ha.radius.2.le⟩
  rw [P615.circle_eq]
  calc
    _ = annularChange r a b '' (a '' sphere 0 r) := congrArg _ ha.low.image_eq.symm
    _ = b '' sphere 0 r := annularChange_image hi hs
    _ = sphere 0 1 := hb.low.image_eq

theorem annularChange_root {r : ℝ} {q : ℂ} {a b : ℂ → ℂ}
    (hi : InjOn a (P615.cring r)) (hq : q ∈ P615.cring r)
    (ha : a q = 1) (hb : b q = 1) : annularChange r a b 1 = 1 := by
  calc
    _ = annularChange r a b (a q) := congrArg _ ha.symm
    _ = b q := annularChange_apply hi hq
    _ = 1 := hb

#print axioms annularChange_hol
#print axioms annularChange_circle
end CriticalFK.P613
