import CriticalFK.P38ConformalCoupling

/-! Conformal transport gives a bijection of the actual cell indices.
The countable rational names themselves need not be preserved. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open S10

theorem rationalPoint_mem_cell {U : Window} {A : Layer} {n : ℕ}
    (hn : CellIndex U A n) : rationalPoint n ∈ points (cell U A n) := by
  apply P201.mem_cell.2
  rw [P201.cel_idx ((P201.cellIndex_iff _ _ _).1 hn)]
  exact P201.self_cmp hn.1

def conformalCellIndex {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n}) :
    {n : ℕ // CellIndex V A n} :=
  ⟨P201.ix (P201.off V A) (f (rationalPoint n)), by
    have hn := n.property.1
    change rationalPoint n ∈ points (P201.off U (conformalPullLayer U V f A)) at hn
    rw [conformalPullLayer_off hf] at hn
    exact (P201.cellIndex_iff _ _ _).2 (P201.ix_spec hn.2).1⟩

theorem conformalCellIndex_injective {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    Function.Injective (conformalCellIndex hf A) := by
  intro n m he
  have him := conformalPullLayer_image_cell hf A m.property
  have hz := conformalPullLayer_image_mem_cell hf A (rationalPoint_mem_cell n.property)
  have hn : (conformalCellIndex hf A n).val = (conformalCellIndex hf A m).val :=
    congrArg Subtype.val he
  change f (rationalPoint n) ∈ points (cell V A (conformalCellIndex hf A n).val) at hz
  rw [hn] at hz
  change f (rationalPoint n) ∈ points (cell V A
    (P201.ix (P201.off V A) (f (rationalPoint m)))) at hz
  rw [← him] at hz
  obtain ⟨z, hz, hez⟩ := hz
  have hez' := hf.2.injOn (P202.cell_le' _ _ _ hz) n.property.1.1 hez
  subst z
  exact Subtype.ext (P202.cell_unique (rationalPoint_mem_cell n.property) hz)

theorem conformalCellIndex_surjective {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    Function.Surjective (conformalCellIndex hf A) := by
  intro m
  have hm : rationalPoint m ∈ points (P201.off V A) := m.property.1
  rw [← conformalPullLayer_image_off hf A] at hm
  obtain ⟨z, hz, hez⟩ := hm
  obtain ⟨n, hn⟩ := P202.exists_cell hz
  let N : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n} :=
    ⟨n, P202.index_of_mem hn⟩
  refine ⟨N, Subtype.ext ?_⟩
  have ht := conformalPullLayer_image_mem_cell hf A hn
  rw [hez] at ht
  exact P202.cell_unique ht (rationalPoint_mem_cell m.property)

def conformalCellEquiv {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer) :
    {n : ℕ // CellIndex U (conformalPullLayer U V f A) n} ≃
      {n : ℕ // CellIndex V A n} :=
  Equiv.ofBijective (conformalCellIndex hf A)
    ⟨conformalCellIndex_injective hf A, conformalCellIndex_surjective hf A⟩

theorem conformalCellEquiv_domain {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n}) :
    f '' points (cell U (conformalPullLayer U V f A) n) =
      points (cell V A (conformalCellEquiv hf A n)) :=
  conformalPullLayer_image_cell hf A n.property

theorem conformalCellEquiv_label {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V f A) n}) :
    (conformalPullLayer U V f A).label n = A.label (conformalCellEquiv hf A n) := rfl

theorem conformalCellEquiv_sphere {U V : Window} {f : ST3.Sphere → ST3.Sphere}
    (hf : IsUniformization f (onSphere U) (onSphere V)) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V (localCoord f) A) n}) :
    f '' onSphere (cell U (conformalPullLayer U V (localCoord f) A) n) =
      onSphere (cell V A (conformalCellEquiv (conformal_localCoord hf) A n)) := by
  have he := conformalCellEquiv_domain (conformal_localCoord hf) A n
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [localCoord_lift hf (P202.cell_le' _ _ _ hz)]
    exact ⟨localCoord f z, he ▸ ⟨z, hz, rfl⟩, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hez⟩ := he.symm ▸ hw
    refine ⟨pt z, ⟨z, hz, rfl⟩, ?_⟩
    rw [localCoord_lift hf (P202.cell_le' _ _ _ hz), hez]

theorem conformalCellEquiv_boundary {U V : Window}
    (f : ST3.Sphere ≃ₜ ST3.Sphere)
    (hf : IsUniformization f (onSphere U) (onSphere V)) (A : Layer)
    (n : {n : ℕ // CellIndex U (conformalPullLayer U V (localCoord f) A) n}) :
    f '' frontier (onSphere (cell U (conformalPullLayer U V (localCoord f) A) n)) =
      frontier (onSphere (cell V A (conformalCellEquiv (conformal_localCoord hf) A n))) := by
  rw [f.image_frontier, conformalCellEquiv_sphere hf A n]

#print axioms conformalCellEquiv
#print axioms conformalCellEquiv_boundary

end CriticalFK.P38
