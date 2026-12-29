import CriticalFK.P553Plan

/-! P878: a coordinate whose column splits over the blocks, with bounded entries, lies in
the span of the bounded one-patch vectors. The preimages of the block parts may be large;
only their images are bounded. This is weaker than a splitting of the whole lattice. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P878

/-- Vectors for which every block part of the image is itself an image. -/
def Splits {d B : ℕ} {dim : Fin B → ℕ}
    (M : IntVec d →ₗ[ℤ] ((b : Fin B) → IntVec (dim b))) : Submodule ℤ (IntVec d) where
  carrier := {y | ∀ b, ∃ y', M y' = Pi.single b (M y b)}
  zero_mem' := fun b => ⟨0, by simp⟩
  add_mem' := by
    intro y z hy hz b
    obtain ⟨y', hy⟩ := hy b
    obtain ⟨z', hz⟩ := hz b
    exact ⟨y' + z', by rw [map_add, hy, hz, map_add, Pi.add_apply, Pi.single_add]⟩
  smul_mem' := by
    intro t y hy b
    obtain ⟨y', hy⟩ := hy b
    exact ⟨t • y', by rw [map_smul, hy, map_smul, Pi.smul_apply, Pi.single_smul]⟩

theorem single_singlePatch {B : ℕ} {dim : Fin B → ℕ} (b : Fin B) (v : IntVec (dim b)) :
    SinglePatch (Pi.single b v : (b : Fin B) → IntVec (dim b)) := by
  intro a a' h
  by_cases ha : a = b
  · right
    exact Pi.single_eq_of_ne (fun h' => h (ha.trans h'.symm)) _
  · left
    exact Pi.single_eq_of_ne ha _

theorem splits_of_singlePatch {d B : ℕ} {dim : Fin B → ℕ}
    (M : IntVec d →ₗ[ℤ] ((b : Fin B) → IntVec (dim b))) (y : IntVec d)
    (h : SinglePatch (M y)) : y ∈ Splits M := by
  intro b
  by_cases hb : M y b = 0
  · exact ⟨0, by rw [hb, map_zero, Pi.single_zero]⟩
  · refine ⟨y, ?_⟩
    funext a
    by_cases ha : a = b
    · subst ha; rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne ha]
      exact (h a b ha).resolve_right hb

theorem mem_span_of_splits (c : I01.FiniteChartCode) (β : ℕ → ℕ)
    (y : IntVec c.key.schema.first.length)
    (h : y ∈ Splits (I01.compiledProgram c).compile.M)
    (hb : ∀ b, (I01.compiledProgram c).compile.M y b ∈
      intBox (c.dim b) (β ((I01.compiledProgram c).complexity b))) :
    y ∈ Submodule.span ℤ (P553.boundedPatchVectors c β) := by
  choose f hf using h
  have h₁ : ∀ b, f b ∈ Submodule.span ℤ (P553.boundedPatchVectors c β) := by
    intro b
    refine Submodule.subset_span ⟨by rw [hf b]; exact single_singlePatch b _, fun a => ?_⟩
    rw [hf b]
    by_cases ha : a = b
    · subst ha; rw [Pi.single_eq_same]; exact hb a
    · rw [Pi.single_eq_of_ne ha]; intro i; simp
  have h₂ : y - ∑ b, f b ∈ Submodule.span ℤ (P553.boundedPatchVectors c β) := by
    have h0 : (I01.compiledProgram c).compile.M (y - ∑ b, f b) = 0 := by
      rw [map_sub, map_sum, Finset.sum_congr rfl fun b _ => hf b, Finset.univ_sum_single, sub_self]
    refine Submodule.subset_span ⟨by rw [h0]; exact fun _ _ _ => .inl rfl, fun a i => ?_⟩
    rw [h0]; simp
  have := Submodule.add_mem _ h₂ (Submodule.sum_mem _ fun b (_ : b ∈ Finset.univ) => h₁ b)
  rwa [sub_add_cancel] at this

#print axioms mem_span_of_splits

end CriticalFK.P878
