import CriticalFK.P553Plan

/-! P880: exact row reductions for the local discrepancy bound. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P880

theorem retained_column_zero (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (j : Fin (c.dim b))
    (hj : c.rows[b][j].isRetainedCoordinate = true)
    (a : Fin c.key.schema.chunks) :
    (I01.compiledProgram c).compile.column a b j = 0 := by
  have hk := P553.retained_key_mem c hc b _ (List.getElem_mem j.isLt) hj
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hk
  have hr := P553.retained_compiled c hc b j hj ⟨i, hi⟩ he
  change (I01.compiledRow c c.rows[b][j]).compile.discrepancy
    (Pi.single a 1) = 0
  rw [hr]
  rfl

/-- This includes an empty block. Retained-coordinate blocks have radius zero. -/
theorem retained_block_representative (c : I01.FiniteChartCode) (hc : c.Compilable)
    (b : Fin c.blocks) (h : ∀ j : Fin (c.dim b),
      c.rows[b][j].isRetainedCoordinate = true) (a : Fin c.key.schema.chunks) :
    ∃ v ∈ intBox (c.dim b) 0,
      (I01.compiledProgram c).compile.column a b - v ∈
        (I01.compiledProgram c).compile.lattice b := by
  have hz : (I01.compiledProgram c).compile.column a b = 0 := by
    ext i
    exact retained_column_zero c hc b i (h i) a
  refine ⟨0, ?_, ?_⟩
  · intro i
    simp
  · rw [hz, sub_self]
    exact Submodule.zero_mem _

theorem representative_of_variation {d r B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d r B dim) (b : Fin B) (a : Fin r)
    (y : IntVec d) (R : ℕ)
    (hy : p.M y b + p.column a b ∈ intBox (dim b) R) :
    ∃ v ∈ intBox (dim b) R, p.column a b - v ∈ p.lattice b := by
  refine ⟨p.M y b + p.column a b, hy, -y, ?_⟩
  change p.M (-y) b = p.column a b - (p.M y b + p.column a b)
  simp only [map_neg, Pi.neg_apply]
  abel

/-- Initial outline: it suffices to bound a common integral variation on all
rows of a block. Retained rows are handled by `retained_column_zero`; terminal
and transport rows still require the inner-side counting argument. -/
theorem Gap6_of_variations
    (h : ∀ (Ω : Type) [MeasurableSpace Ω] (p : I01.PrimaryData Ω)
      B (buffers : S12.PrivateBuffers B ST1.Sphere), buffers.Separated →
      I01.IsMarkedPrimaryExtraction p → ∃ β : ℕ → ℕ,
        ∀ k, ∀ᵐ _z ∂I01.compiledChartLaw p buffers k, ∀ b a,
          let π := (I01.compiledProgram (I01.chartIndex k).1).compile
          a ∈ π.localColumns b → ∃ y,
            π.M y b + π.column a b ∈
              intBox ((I01.chartIndex k).1.dim b) (β (π.complexity b))) :
    P553.Gap6 := by
  intro Ω _ p B buffers hb hp
  obtain ⟨β, hβ⟩ := h Ω p B buffers hb hp
  refine ⟨β, fun k => ?_⟩
  filter_upwards [hβ k] with z hz
  intro b a
  dsimp only
  intro ha
  obtain ⟨y, hy⟩ := hz b a ha
  exact representative_of_variation _ b a y _ hy

#print axioms retained_column_zero
#print axioms retained_block_representative
#print axioms representative_of_variation
#print axioms Gap6_of_variations

end CriticalFK.P880
