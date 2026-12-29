import CriticalFK.I01DefsSurface
import CriticalFK.P418Finite
import CriticalFK.P486Orient
import CriticalFK.F01Comparison

/-! P703: the comparison charts of a surface with a central loop: values, marks, orientation class. -/

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P703
open CriticalFK.I01

variable {Ω : Type} [MeasurableSpace Ω]

theorem primary_spec (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (z : ST1.Sphere) :
    primaryCoordinate p ω j z = ST4.uniformization (ST1.representative (p.finite j ω).2.1.1.1).1
      (p.finite j ω).2.1.1.2 ((p.placement ω j).symm z) := by
  obtain ⟨g, hg⟩ := (P418.uniformization_spec
    (ST1.representative (p.finite j ω).2.1.1.1).1 (p.finite j ω).2.1.1.2).1.1
  have h : ∃ f : ST1.Sphere ≃ₜ ST1.Sphere, ∀ z,
      f z = ST4.uniformization (ST1.representative (p.finite j ω).2.1.1.1).1
        (p.finite j ω).2.1.1.2 ((p.placement ω j).symm z) :=
    ⟨(p.placement ω j).symm.trans g, fun z => congrFun hg _⟩
  unfold primaryCoordinate
  rw [dite_eq_left h]
  exact h.choose_spec z

theorem primary_marks (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (i : Fin 3) :
    primaryCoordinate p ω j (p.placement ω j ((p.finite j ω).2.1.1.2.val i)) =
      ST2.standardMarks i := by
  rw [primary_spec, Homeomorph.symm_apply_apply]
  exact ((P418.uniformization_spec _ _).2 i).trans (P266.target_standard i).symm

/-- Two conformal uniformizations of the same finite sphere are in one homotopy class. -/
theorem conformal_homotopic {n : ℕ+} (M : ST1.PlanarMap n) (f g : ST1.FlagSphere M.val ≃ₜ ST1.Sphere)
    (hf : ST1.IsConformalUniformization M.val f) (hg : ST1.IsConformalUniformization M.val g) :
    ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨f.symm.trans g, (f.symm.trans g).continuous⟩ := by
  obtain ⟨S⟩ := P266.flagSphere_sphere M
  let S' := (P266.flagIso M.val).symm.trans S
  have h := F01.unique_up_to_mobius (P266.pairing M.val) _ _
    (P266.uniformization_of_conformal S' f hf) (P266.uniformization_of_conformal S' g hg)
  refine P486.mobius_homotopic (f.symm.trans g) ?_
  convert h using 1
  funext z
  exact (congrArg g ((P266.flagIso M.val).symm_apply_apply (f.symm z))).symm

theorem primary_homotopic (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ)
    (h : S09.PositivePlacement (x.finiteMarked j ω).1 (x.primary.placement ω j)) :
    ContinuousMap.Homotopic (ContinuousMap.id ST1.Sphere)
      ⟨primaryCoordinate x.primary ω j, (primaryCoordinate x.primary ω j).continuous⟩ := by
  obtain ⟨f, hf, hh⟩ := h
  have hs := (P418.uniformization_spec (ST1.representative (x.primary.finite j ω).2.1.1.1).1
    (x.primary.finite j ω).2.1.1.2).1
  obtain ⟨g, hg⟩ := hs.1
  rw [← hg] at hs
  have h1 := conformal_homotopic _ f g hf hs
  -- g ∘ H⁻¹ is homotopic to g ∘ f⁻¹ : compose f ~ H with H⁻¹ and with g ∘ f⁻¹
  let H := x.primary.placement ω j
  let M : C(ST1.Sphere, ST1.Sphere) := ⟨f.symm.trans g, (f.symm.trans g).continuous⟩
  have h2 : ContinuousMap.Homotopic
      ((M.comp ⟨f, f.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩)
      ((M.comp ⟨H, H.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩) :=
    ((ContinuousMap.Homotopic.refl M).comp hh).comp (ContinuousMap.Homotopic.refl _)
  have e1 : (M.comp ⟨f, f.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩ =
      ⟨primaryCoordinate x.primary ω j, (primaryCoordinate x.primary ω j).continuous⟩ := by
    ext z
    change g (f.symm (f (H.symm z))) = primaryCoordinate x.primary ω j z
    exact (congrArg g (f.symm_apply_apply _)).trans (by rw [primary_spec, ← hg])
  have e2 : (M.comp ⟨H, H.continuous⟩).comp ⟨H.symm, H.symm.continuous⟩ = M := by
    ext z
    exact congrArg M (H.apply_symm_apply z)
  rw [e1, e2] at h2
  exact h1.trans h2.symm

end CriticalFK.P703
