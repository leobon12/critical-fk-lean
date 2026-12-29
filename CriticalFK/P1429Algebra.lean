import CriticalFK.P1298Plan

/-! The rows of all blocks in one integer vector; the completion fibre as a coset
M Y + C e = o; the base points lie in the range and converge at the perimeter scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P1429
open I01 P1298

abbrev Slot (c : FiniteChartCode) := Σ b : Fin c.blocks, Fin (c.dim b)
abbrev rowCount (c : FiniteChartCode) : ℕ := Fintype.card (Slot c)
def slot (c : FiniteChartCode) : Fin (rowCount c) ≃ Slot c := (Fintype.equivFin (Slot c)).symm

/-- The chunks which are not retained. -/
abbrev Free (c : FiniteChartCode) := {j : Fin c.key.schema.chunks // ¬ c.chunkRetained j}

/-- All rows in one vector. -/
def flat (c : FiniteChartCode) :
    ((b : Fin c.blocks) → F07.IntVec (c.dim b)) →ₗ[ℤ] (Fin (rowCount c) → ℤ) where
  toFun v i := v (slot c i).1 (slot c i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flatReal (c : FiniteChartCode) (y : RowNumbers c) : Fin (rowCount c) → ℝ :=
  fun i => y (slot c i).1 (slot c i).2

theorem flatReal_continuous (c : FiniteChartCode) : Continuous (flatReal c) :=
  continuous_pi fun i => (continuous_apply _).comp (continuous_apply (slot c i).1)

theorem flat_injective (c : FiniteChartCode) : Function.Injective (flat c) := by
  intro v w h
  funext b i
  have := congrFun h ((slot c).symm ⟨b,i⟩)
  change v (slot c _).1 (slot c _).2 = w (slot c _).1 (slot c _).2 at this
  rwa [Equiv.apply_symm_apply] at this

/-- Discrepancies which vanish on the retained chunks. -/
def extend (c : FiniteChartCode) : (Free c → ℤ) →ₗ[ℤ] F07.IntVec c.key.schema.chunks where
  toFun e j := if h : c.chunkRetained j then 0 else e ⟨j,h⟩
  map_add' e f := by funext j; by_cases h : c.chunkRetained j <;> simp [h]
  map_smul' r e := by funext j; by_cases h : c.chunkRetained j <;> simp [h]

theorem extend_retained (c : FiniteChartCode) (e : Free c → ℤ) (j) (h : c.chunkRetained j) :
    extend c e j = 0 := dite_eq_left h
theorem extend_free (c : FiniteChartCode) (e : Free c → ℤ) (j : Free c) :
    extend c e j.1 = e j := dite_eq_right j.2

def rowMap (c : FiniteChartCode) : (Fin c.firsts → ℤ) →ₗ[ℤ] (Fin (rowCount c) → ℤ) :=
  (flat c).comp (compiledProgram c).compile.M
def freeMap (c : FiniteChartCode) : (Free c → ℤ) →ₗ[ℤ] (Fin (rowCount c) → ℤ) :=
  (flat c).comp ((compiledProgram c).compile.C.comp (extend c))

/-- Total discrepancy of the retained chunks. -/
def disc (c : FiniteChartCode) (a : BlockAtoms c) : F07.IntVec c.key.schema.chunks :=
  fun j => ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j

def base (c : FiniteChartCode) (a : BlockAtoms c) : Fin (rowCount c) → ℤ :=
  flat c fun b => (a b).1.2 -
    ((compiledProgram c).compile.C (disc c a) b + (compiledProgram c).compile.c b)

theorem freeMap_range (c : FiniteChartCode) (hc : c.Separable) (e : Free c → ℤ) :
    freeMap c e ∈ LinearMap.range (rowMap c) := by
  have h : (compiledProgram c).compile.C (extend c e) ∈
      LinearMap.range (compiledProgram c).compile.M := by
    rw [hc.2.1]
    intro b _
    exact P1117.columns_absorbed hc b _ fun j hj =>
      extend_retained c e j ⟨b, (P1117.mem_chunks b j).2 hj⟩
  obtain ⟨Y, hY⟩ := h
  exact ⟨Y, congrArg (flat c) hY⟩

theorem fibre_iff (c : FiniteChartCode) (a : BlockAtoms c) (e : Free c → ℤ)
    (Y : Fin c.firsts → ℤ) :
    Y ∈ completionFiber c a (extend c e) ↔ rowMap c Y + freeMap c e = base c a := by
  have h1 : rowMap c Y + freeMap c e = flat c ((compiledProgram c).compile.M Y +
      (compiledProgram c).compile.C (extend c e)) := rfl
  rw [h1, base, (flat_injective c).eq_iff, funext_iff]
  refine forall_congr' fun b => ?_
  change (compiledProgram c).eval Y (extend c e + disc c a) b = _ ↔ _
  rw [P1117.eval_eq, map_add, Pi.add_apply, Pi.add_apply]
  constructor
  · intro h; rw [← h]; abel
  · intro h
    rw [← add_assoc, h]; abel

theorem base_range (c : FiniteChartCode) (hc : c.Separable) (a : BlockAtoms c)
    (ha : a ∈ supported c) : base c a ∈ LinearMap.range (rowMap c) := by
  obtain ⟨Y, hY⟩ := completion_nonempty c hc a ha (extend c 0) fun j hj =>
    extend_retained c 0 j hj
  refine ⟨Y, ?_⟩
  have := (fibre_iff c a 0 Y).1 hY
  rwa [map_zero, add_zero] at this

theorem finrank_ker (c : FiniteChartCode) :
    Module.finrank ℤ (LinearMap.ker (rowMap c)) = completionRank c := by
  rw [rowMap, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.2 (flat_injective c))]
  rfl

theorem disc_le (c : FiniteChartCode) {P : ℝ} (hP : 0 < P) (a : BlockAtoms c) (j) :
    |(disc c a j : ℝ)| / P ≤ discrepancySize c P a := by
  have e : (∑ b, ∑ i, |(rawDiscrepancy (a b).1.1 i : ℝ)|) / P = discrepancySize c P a := by
    simp only [discrepancySize, abs_of_pos hP, Finset.sum_div]
  rw [← e]
  gcongr
  simp only [disc]
  push_cast
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun b _ => localDiscrepancy_le c a b j)

/-- The base points converge like the rows. -/
theorem base_tendsto (c : FiniteChartCode) (P : ℕ → ℝ) (a : ℕ → BlockAtoms c)
    (y : RowNumbers c) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hd : Tendsto (fun j => discrepancySize c (P j) (a j)) atTop (𝓝 0))
    (hy : Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 y)) :
    Tendsto (fun j i => (base c (a j) i : ℝ) / P j) atTop (𝓝 (flatReal c y)) := by
  refine tendsto_pi_nhds.2 fun i => ?_
  let r := (compiledRow c c.rows[(slot c i).1][(slot c i).2]).compile
  have h1 := tendsto_pi_nhds.1 (((flatReal_continuous c).tendsto y).comp hy) i
  have hdj : ∀ l, Tendsto (fun j => (disc c (a j) l : ℝ) / P j) atTop (𝓝 0) := fun l =>
    squeeze_zero_norm (fun j => by
      have h0 : 0 < P j := by linarith [hP1 j]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h0]
      exact disc_le c h0 (a j) l) hd
  have h2 : Tendsto (fun j => (r.discrepancy (disc c (a j)) : ℝ) / P j) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun l _ =>
      (hdj l).const_mul (r.discrepancy (Pi.single l 1) : ℝ)
    simp only [mul_zero, Finset.sum_const_zero] at h
    refine h.congr fun j => ?_
    rw [linear_sum r.discrepancy]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => (mul_div_assoc _ _ _).symm
  have h3 := hP.const_div_atTop (r.constant : ℝ)
  have h4 := h1.sub (h2.add h3)
  rw [add_zero, sub_zero] at h4
  refine h4.congr fun j => ?_
  have e : base c (a j) i = (a j (slot c i).1).1.2 (slot c i).2 -
      (r.discrepancy (disc c (a j)) + r.constant) := rfl
  rw [e]
  push_cast
  simp only [Function.comp_apply, flatReal, rowsOf]
  ring

end CriticalFK.P1429
