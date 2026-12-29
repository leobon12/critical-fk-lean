import CriticalFK.P221StageLabels

/-! The five possible relative physical means in the first two half-layers.
The second layer is read with the first cell's own mean, as in S11. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def stageAlphabet : Set ℝ := {-2 * heightGap, -heightGap, 0, heightGap, 2 * heightGap}

theorem stageAlphabet_finite : stageAlphabet.Finite := by
  unfold stageAlphabet
  exact (finite_singleton _).insert _ |>.insert _ |>.insert _ |>.insert _

theorem stageMean_mem_alphabet (C : UnroutedCaller)
    (hl : ∀ i, CellIndex C.node.domain (halfLayer C.node.domain C.node.mean C.node.field) i →
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean - 1) * heightGap ∨
      (halfLayer C.node.domain C.node.mean C.node.field).label i =
        (C.node.mean + 1) * heightGap)
    (hl₂ : let A := halfLayer C.node.domain C.node.mean C.node.field
      ∀ i, CellIndex C.node.domain A i →
      let B := halfLayer (cell C.node.domain A i) (A.label i / heightGap)
        (restrictField (cell C.node.domain A i) C.node.field)
      ∀ j, CellIndex (cell C.node.domain A i) B j →
        B.label j = A.label i - heightGap ∨ B.label j = A.label i + heightGap)
    (k : Fin 2) {x : ℂ} (hx : x ∈ points C.node.domain \ stageTrace C k) :
    stageMean C k x ∈ stageAlphabet := by
  let A := halfLayer C.node.domain C.node.mean C.node.field
  have hxA : x ∈ points C.node.domain \ A.trace :=
    ⟨hx.1, fun h => hx.2 (firstLayer_subset_stageTrace C k h)⟩
  obtain ⟨i, hxi⟩ := P202.exists_cell hxA
  have hi := P202.index_of_mem hxi
  have hfirst := hl i hi
  change A.label i = (C.node.mean - 1) * heightGap ∨
    A.label i = (C.node.mean + 1) * heightGap at hfirst
  have hm := P202.layerMean_of_mem hxi
  by_cases hk : k.val = 0
  · simp only [stageMean, hk, ite_eq_left]
    change layerMean C.node.domain A x - C.node.mean * heightGap ∈ stageAlphabet
    rw [hm]
    simp only [stageAlphabet, mem_insert_iff, mem_singleton_iff]
    rcases hfirst with h | h
    · exact Or.inr (Or.inl (by rw [h]; ring))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h]; ring))))
  · have hk1 : k = 1 := Fin.ext (by omega)
    subst k
    let W := cell C.node.domain A i
    let B := halfLayer W (A.label i / heightGap) (restrictField W C.node.field)
    have hT : B.trace ⊆ stageTrace C 1 := secondLayer_subset_stageTrace C hl i hi
    obtain ⟨j, hxj⟩ := P202.exists_cell (show x ∈ points W \ B.trace from
      ⟨hxi, fun h => hx.2 (hT h)⟩)
    have hsecond := hl₂ i hi j (P202.index_of_mem hxj)
    change B.label j = A.label i - heightGap ∨ B.label j = A.label i + heightGap at hsecond
    have hindex := cellIndexAt_of_mem hxi
    have hmean : stageMean C 1 x = B.label j - C.node.mean * heightGap := by
      simp only [stageMean, show (1 : Fin 2).val ≠ 0 by decide]
      dsimp only [A] at hindex
      rw [hindex]
      change layerMean W B x - _ = _
      rw [P202.layerMean_of_mem hxj]
    rw [hmean]
    simp only [stageAlphabet, mem_insert_iff, mem_singleton_iff]
    rcases hfirst with h | h <;> rcases hsecond with g | g
    · exact Or.inl (by rw [g, h]; ring)
    · exact Or.inr (Or.inr (Or.inl (by rw [g, h]; ring)))
    · exact Or.inr (Or.inr (Or.inl (by rw [g, h]; ring)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [g, h]; ring))))

end CriticalFK.P221
