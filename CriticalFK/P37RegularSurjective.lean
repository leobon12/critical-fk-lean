import CriticalFK.P37LogObstruction

noncomputable section
open Set Topology
namespace CriticalFK.P37
namespace Regular

/-- One singleton regular fibre already forces surjectivity. -/
theorem surjective_of_one (f : Sphere → Sphere) (hf : Continuous f)
    (x : Sphere) (hx : SingletonRegularAt f x) : Function.Surjective f := by
  classical
  intro p
  by_contra hp
  have hp' (z : Sphere) : f z ≠ p := fun h => hp ⟨z, h⟩
  obtain ⟨ψ, hψ, hr⟩ := MoT.Pf.S01_M2.exists_chart p
  let k : ℂ ≃ₜ ({p}ᶜ : Set Sphere) :=
    hψ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hk (w : ℂ) : (k w).val = ψ w := rfl
  let f₀ : Sphere → ({p}ᶜ : Set Sphere) := fun z => ⟨f z, hp' z⟩
  have hf₀ : Continuous f₀ := hf.subtype_mk _
  let c := k.symm (f₀ x)
  let g : Sphere → ℂ := fun z => k.symm (f₀ z) - c
  have hg : Continuous g := (k.symm.continuous.comp hf₀).sub continuous_const
  have hgx : g x = 0 := sub_self _
  have hzero (z : Sphere) (hz : g z = 0) : z = x := by
    have h : k.symm (f₀ z) = k.symm (f₀ x) := sub_eq_zero.mp hz
    have hfz : f z = f x := congrArg Subtype.val (k.symm.injective h)
    have hz' : z ∈ f ⁻¹' {f x} := hfz
    rw [hx.1] at hz'
    exact hz'
  obtain ⟨U, V, _, hV, hxU, e, he⟩ := hx.2
  let W : Set ℂ := (fun w => ψ (w + c)) ⁻¹' V
  have hW : IsOpen W := hV.preimage
    (hψ.continuous.comp (continuous_id.add continuous_const))
  have hW0 : 0 ∈ W := by
    have hψc : ψ c = f x := by
      rw [← hk]
      exact congrArg Subtype.val (k.apply_symm_apply (f₀ x))
    change ψ (0 + c) ∈ V
    rw [zero_add, hψc, ← he ⟨x, hxU⟩]
    exact (e ⟨x, hxU⟩).property
  let t : W → V := fun w => ⟨ψ (w.val + c), w.property⟩
  have ht : Continuous t :=
    (hψ.continuous.comp (continuous_subtype_val.add continuous_const)).subtype_mk _
  let s : W → Sphere := fun w => (e.symm (t w)).val
  have hs : Continuous s := continuous_subtype_val.comp (e.symm.continuous.comp ht)
  apply LogObstruction.no_unique_zero_open_section g hg x hzero hgx W hW hW0 s hs
  intro w
  have hfs : f (s w) = ψ (w.val + c) := by
    simpa [s, t] using (he (e.symm (t w))).symm
  have hks : f₀ (s w) = k (w.val + c) := Subtype.ext (hfs.trans (hk _).symm)
  simp [g, hks]

end Regular
end CriticalFK.P37
