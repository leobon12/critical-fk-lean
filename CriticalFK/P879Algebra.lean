import CriticalFK.I01DefsProjections
import CriticalFK.S12DefsWitnesses

/-! Exact algebra of a compilable chart: a discrepancy column lies in the lattice of a
block if one realization moves it away from the block (`column_mem_of_pair`), and it does
not if some integer combination of the rows of the block reads it (`column_not_mem`). -/
noncomputable section
open scoped Classical
namespace CriticalFK.P879
open I01 S12 F07

/-- Every integer row is the compiled form of an expression. -/
theorem exists_expression {d r : ℕ} (a : IntegerRow d r) :
    ∃ e : SlotExpression d r, e.compile = a := by
  let F : AddSubgroup (IntVec d →ₗ[ℤ] ℤ) :=
    { carrier := {f | ∃ e : SlotExpression d r, e.compile = ⟨f, 0, 0⟩}
      zero_mem' := ⟨.unit 0, rfl⟩
      add_mem' := by
        rintro f g ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨.add a b, by simp [SlotExpression.compile, ha, hb]⟩
      neg_mem' := by
        rintro f ⟨a, ha⟩
        exact ⟨.neg a, by simp [SlotExpression.compile, ha]⟩ }
  let G : AddSubgroup (IntVec r →ₗ[ℤ] ℤ) :=
    { carrier := {f | ∃ e : SlotExpression d r, e.compile = ⟨0, f, 0⟩}
      zero_mem' := ⟨.unit 0, rfl⟩
      add_mem' := by
        rintro f g ⟨a, ha⟩ ⟨b, hb⟩
        exact ⟨.add a b, by simp [SlotExpression.compile, ha, hb]⟩
      neg_mem' := by
        rintro f ⟨a, ha⟩
        exact ⟨.neg a, by simp [SlotExpression.compile, ha]⟩ }
  have hsum {n : ℕ} (f : IntVec n →ₗ[ℤ] ℤ) :
      f = ∑ i : Fin n, f (Pi.single i 1) • (LinearMap.proj i : IntVec n →ₗ[ℤ] ℤ) := by
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    simp [Pi.single_apply]
  have hF : a.first ∈ F := by
    rw [hsum a.first]
    exact sum_mem fun i _ => zsmul_mem (show _ ∈ F from ⟨.first i, rfl⟩) _
  have hG : a.discrepancy ∈ G := by
    rw [hsum a.discrepancy]
    exact sum_mem fun i _ => zsmul_mem (show _ ∈ G from ⟨.discrepancy i, rfl⟩) _
  obtain ⟨e, he⟩ := hF
  obtain ⟨e', he'⟩ := hG
  exact ⟨.add (.add e e') (.unit a.constant), by
    simp only [SlotExpression.compile, he, he', add_zero, zero_add]⟩

/-- The remote discrepancy columns vanish modulo the exact lattice of each block. -/
def Absorbs (c : FiniteChartCode) : Prop :=
  ∀ b a, a ∉ c.localChunks b →
    (compiledProgram c).compile.column a b ∈ (compiledProgram c).compile.lattice b

/-- An integer combination `w` of the readings of block `b` equals the combination `u` of
the discrepancies, up to a constant, on every realization of the chart code. -/
def ReadsDiscrepancy (c : FiniteChartCode) (b : Fin c.blocks) (w : Fin (c.dim b) → ℤ)
    (u : Fin c.key.schema.chunks → ℤ) (k : ℤ) : Prop :=
  ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
    ∑ i, w i * (slotRowValue c.key x P m c.rows[b][i]).getD 0 =
      ∑ a, u a * (chartCoordinates c.key x P m).e a + k

/-- A discrepancy which the block can read is not absorbed by the lattice of the block. -/
theorem column_not_mem (c : FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (w : Fin (c.dim b) → ℤ) (u : Fin c.key.schema.chunks → ℤ) (k : ℤ)
    (h : ReadsDiscrepancy c b w u k) (a : Fin c.key.schema.chunks) (ha : u a ≠ 0) :
    (compiledProgram c).compile.column a b ∉ (compiledProgram c).compile.lattice b := by
  let row := fun i => ((compiledProgram c).row b i).compile
  obtain ⟨e, he⟩ := exists_expression (⟨∑ i, w i • (row i).first,
    ∑ i, w i • (row i).discrepancy, ∑ i, w i * (row i).constant⟩ : IntegerRow
      c.key.schema.first.length c.key.schema.chunks)
  obtain ⟨e', he'⟩ := exists_expression (⟨0, ∑ i, u i • LinearMap.proj i, k⟩ : IntegerRow
      c.key.schema.first.length c.key.schema.chunks)
  have key : e.compile = e'.compile := by
    refine hc.1 e e' fun x P m hx => ?_
    rw [← compile_eval, ← compile_eval, he, he']
    have H := h x P m hx
    have hv : ∀ i, (slotRowValue c.key x P m c.rows[b][i]).getD 0 =
        (row i).eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e := by
      intro i
      rw [compiledProgram_exact c hc x P m hx b i, compile_eval]
      rfl
    simp only [hv] at H
    simp only [IntegerRow.eval, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.proj_apply, LinearMap.zero_apply, zero_add] at H ⊢
    rw [← H]
    simp only [mul_add, Finset.sum_add_distrib]
  rw [he, he'] at key
  have hfirst : ∑ i, w i • (row i).first = 0 := congrArg IntegerRow.first key
  have hdisc : ∑ i, w i • (row i).discrepancy = ∑ i, u i • LinearMap.proj i :=
    congrArg IntegerRow.discrepancy key
  rintro ⟨y, hy⟩
  have h1 : ∑ i, w i * ((compiledProgram c).compile.M y b i) = 0 := by
    have := congrArg (fun f => f y) hfirst
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    exact this
  have h2 : ∑ i, w i * ((compiledProgram c).compile.column a b i) = u a := by
    have := congrArg (fun f => f (Pi.single a 1)) hdisc
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact this
  have hy' : (compiledProgram c).compile.M y b = (compiledProgram c).compile.column a b := hy
  rw [hy', h2] at h1
  exact ha h1

/-- Four rows suffice: two retained interfaces are seen from both sides of a ring. The
two distances differ by the discrepancies of the retained chunk `a₀` and of the chunk `a`
between them, so `a` is not absorbed. -/
theorem crossed_not_absorbs (c : FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (outer outer' inner inner' : Fin (c.dim b)) (a₀ a : Fin c.key.schema.chunks) (k : ℤ)
    (hne : a ≠ a₀) (ha : a ∉ c.localChunks b)
    (h : ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), c.Realized x P m →
      let v := fun i : Fin (c.dim b) => (slotRowValue c.key x P m c.rows[b][i]).getD 0
      (v inner' - v inner) - (v outer' - v outer) =
        (chartCoordinates c.key x P m).e a₀ + (chartCoordinates c.key x P m).e a + k) :
    ¬ Absorbs c := by
  intro H
  refine column_not_mem c hc b
    (Pi.single inner' 1 - Pi.single inner 1 - (Pi.single outer' 1 - Pi.single outer 1))
    (Pi.single a₀ 1 + Pi.single a 1) k ?_ a (by simp [hne]) (H b a ha)
  intro x P m hx
  have := h x P m hx
  simpa [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Pi.single_apply] using this

/-- The one-sided placement of p.118 on actual realizations: if one more inner base can be
put on the chunk `a` without changing any reading of `b`, its column is absorbed. The
other integers may change at will. -/
theorem column_mem_of_pair (c : FiniteChartCode) (hc : c.Compilable) (b : Fin c.blocks)
    (a : Fin c.key.schema.chunks) (x x' : PalmSample) (P P' : ℝ) (m m' : MosaicMarks)
    (hx : c.Realized x P m) (hx' : c.Realized x' P' m')
    (he : (chartCoordinates c.key x' P' m').e =
      (chartCoordinates c.key x P m).e + Pi.single a 1)
    (hr : ∀ i : Fin (c.dim b), slotRowValue c.key x' P' m' c.rows[b][i] =
      slotRowValue c.key x P m c.rows[b][i]) :
    (compiledProgram c).compile.column a b ∈ (compiledProgram c).compile.lattice b := by
  refine ⟨(chartCoordinates c.key x P m).Y - (chartCoordinates c.key x' P' m').Y, ?_⟩
  funext i
  have h := hr i
  rw [compiledProgram_exact c hc x P m hx b i, compiledProgram_exact c hc x' P' m' hx' b i,
    Option.some_inj] at h
  change ((compiledProgram c).row b i).eval _ _ = ((compiledProgram c).row b i).eval _ _ at h
  rw [← compile_eval, ← compile_eval, he] at h
  simp only [IntegerRow.eval, map_add] at h
  change ((compiledProgram c).row b i).compile.first (_ - _) =
    ((compiledProgram c).row b i).compile.discrepancy (Pi.single a 1)
  rw [map_sub]
  omega

#print axioms column_not_mem
#print axioms crossed_not_absorbs
#print axioms column_mem_of_pair

end CriticalFK.P879
