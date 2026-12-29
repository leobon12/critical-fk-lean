import CriticalFK.P38S43Assembly
import CriticalFK.P38FieldReadoutAssembly

/-! Uniqueness of the S43 exhaustion limit and its assembly with the
periodic whole-plane field. The readout and its exhaustion convergence are
explicit obligations; no independent signs enter this construction. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3 IGBlueprint.Lib

theorem s43_wholePlane_law_unique {ν μ : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) (hμ : S43.IsWholePlaneNestedCLE4 μ) : ν = μ := by
  obtain ⟨νR, hνR, htν⟩ := hν
  obtain ⟨μR, hμR, htμ⟩ := hμ
  have he : νR = μR := funext fun n => s43_disk_law_unique (hνR n) (hμR n)
  exact tendsto_nhds_unique htν (he ▸ htμ)

theorem s43_wholePlane_exists_unique {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) :
    ∃! μ : ProbabilityMeasure LoopCollection, S43.IsWholePlaneNestedCLE4 μ :=
  ⟨ν, hν, fun _ hμ => s43_wholePlane_law_unique hμ hν⟩

theorem s43_wholePlane_assembly (ν : ProbabilityMeasure LoopCollection)
    (hν : S43.IsWholePlaneNestedCLE4 ν)
    (ht : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∀ νR : ℕ → ProbabilityMeasure LoopCollection,
        (∀ n, S43.IsNestedCLE4In (S43.disk (R n)) (νR n)) → Tendsto νR atTop (𝓝 ν))
    (hs : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint)
    (hn : ∀ᵐ Γ ∂(ν : Measure LoopCollection), Nonempty (Occurrence Γ)) :
    S43.WholePlane := by
  refine ⟨s43_wholePlane_exists_unique hν, fun μ hμ => ?_⟩
  rw [s43_wholePlane_law_unique hμ hν]
  exact ⟨ht, hs, hn⟩

theorem fractional_homeomorph_unique (M : Mobius) (f : Sphere ≃ₜ Sphere)
    (hf : ∀ w : ℂ, M.c * w + M.d ≠ 0 →
      f (OnePoint.some w) = OnePoint.some ((M.a * w + M.b) / (M.c * w + M.d))) :
    f = mobiusHomeomorph M := by
  have he : (fun w : ℂ => f (OnePoint.some w)) =
      fun w : ℂ => mobiusHomeomorph M (OnePoint.some w) := by
    have hg : Dense {w : ℂ | M.c * w + M.d ≠ 0} := by
      by_cases hc : M.c = 0
      · have hd : M.d ≠ 0 := by
          intro hd
          apply M.determinant_ne_zero
          simp [hc, hd]
        simpa [hc, hd] using (dense_univ : Dense (univ : Set ℂ))
      · have hs : {w : ℂ | M.c * w + M.d ≠ 0} = {-(M.d / M.c)}ᶜ := by
          ext w
          simp only [mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, ne_eq]
          apply not_congr
          constructor
          · intro h
            apply (mul_left_cancel₀ hc)
            field_simp
            linear_combination h
          · intro h
            rw [h]
            field_simp
            ring
        rw [hs]
        exact dense_compl_singleton _
    apply Continuous.ext_on hg (f.continuous.comp OnePoint.continuous_coe)
      ((mobiusHomeomorph M).continuous.comp OnePoint.continuous_coe)
    intro w hw
    change M.c * w + M.d ≠ 0 at hw
    change f (OnePoint.some w) = mobiusHomeomorph M (OnePoint.some w)
    rw [hf w hw, mobiusHomeomorph_spec]
    simp [Mobius.action, hw]
  apply DFunLike.ext
  intro z
  exact congrFun (Continuous.ext_on OnePoint.denseRange_coe
    f.continuous (mobiusHomeomorph M).continuous
    (by rintro _ ⟨w, rfl⟩; exact congrFun he w)) z

theorem s43_wholePlaneMobius_of_field
    (F : WPField unsignedPeriod → LoopCollection)
    (G : ModField deletedPlane unsignedPeriod → LoopCollection)
    (hF : Measurable F) (hG : Measurable G)
    (hscale : ∀ (a : ℂ) (ha : a ≠ 0),
      ∀ᵐ h ∂wpField unsignedPeriod,
        mapCollection (affineSphere a 0 ha) (F h) = F (scaleField a⁻¹ h))
    (htranslate : ∀ b : ℂ, ∀ᵐ h ∂wpField unsignedPeriod,
      mapCollection (affineSphere 1 b one_ne_zero) (F h) =
        F (N34_3.moveRed unsignedPeriod (-b) h))
    (hinvert : ∀ᵐ h ∂wpField unsignedPeriod,
      mapCollection SphereTopology.invertHomeo (F h) = G (scalarInversion unsignedPeriod h))
    (hrecover : ∀ᵐ h ∂wpField unsignedPeriod, G (h.part deletedPlane) = F h)
    (hlaw : S43.IsWholePlaneNestedCLE4 (unsignedFieldLaw.map F)) :
    S43.WholePlaneMobius := by
  intro ν hν a b c d had f hf
  let M : Mobius := ⟨a, b, c, d, had⟩
  have he : f = mobiusHomeomorph M := fractional_homeomorph_unique M f hf
  rw [he, s43_wholePlane_law_unique hν hlaw]
  exact unsigned_loop_law_mobius F G hF hG hscale htranslate hinvert hrecover M

#print axioms s43_wholePlane_law_unique
#print axioms fractional_homeomorph_unique
#print axioms s43_wholePlaneMobius_of_field

end CriticalFK.P38
