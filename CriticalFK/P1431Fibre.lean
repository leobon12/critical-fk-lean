import CriticalFK.P1431Sums

/-! Probability, under the independent blocks, that a given integer vector solves the
completion equations: the row densities multiply and the discrepancies sum out. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1431
open I01 P1298

/-- The row of a retained outer count is one coordinate of Y. -/
theorem outer_coordinate (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks)
    (j : Fin (compiledLayout c b).chunks.length) :
    ∃ (k : Fin c.firsts) (i : Fin (c.dim b)),
      (∀ Y e, (compiledProgram c).eval Y e b i = Y k) ∧
      ∀ a, localRetainedRow (compiledLayout c b) a ((compiledProgram c).compile.rowKind b i) =
        some (a.2.1 j : ℤ) := by
  have hm : (compiledLayout c b).chunks[j] ∈ c.localChunks b :=
    (P1117.mem_chunks b _).1 (List.getElem_mem j.isLt)
  have h1 : SlotRowQuery.outer (compiledLayout c b).chunks[j].val ∈ c.rows[b] :=
    (Finset.mem_filter.mp hm).2
  obtain ⟨i, hi, hq⟩ := List.getElem_of_mem h1
  obtain ⟨k, hk, hkey⟩ := List.getElem_of_mem (P553.retained_key_mem c hc.1 b _ h1 rfl)
  have h0 : c.rows[b][(⟨i,hi⟩ : Fin (c.dim b))] = .outer (compiledLayout c b).chunks[j].val := hq
  refine ⟨⟨k,hk⟩, ⟨i,hi⟩, fun Y e => ?_, fun a => ?_⟩
  · have h2 := P553.retained_compiled c hc.1 b ⟨i,hi⟩ (by rw [h0]; rfl)
      ⟨k,hk⟩ (by rw [h0]; exact hkey)
    change (compiledRow c c.rows[b][(⟨i,hi⟩ : Fin (c.dim b))]).eval Y e = _
    rw [← S12.compile_eval, h2, S12.compile_eval]
    rfl
  · have h3 : (compiledProgram c).compile.rowKind b ⟨i,hi⟩ =
        .outerSize (compiledLayout c b).chunks[j].val := by
      change (c.rows[b][(⟨i,hi⟩ : Fin (c.dim b))]).kind = _
      rw [h0]; rfl
    rw [h3]
    have hn : (compiledLayout c b).chunks.Nodup := (List.nodup_finRange _).filter _
    change ((List.finRange _).find? _).map _ = _
    cases hf : (List.finRange (compiledLayout c b).chunks.length).find?
        (fun i => (compiledLayout c b).chunks[i].val = (compiledLayout c b).chunks[j].val) with
    | none =>
      have := List.find?_eq_none.1 hf j (List.mem_finRange j)
      simp at this
    | some i' =>
      have h4 : (compiledLayout c b).chunks[i'].val = (compiledLayout c b).chunks[j].val := by
        simpa using List.find?_some hf
      have h5 : i' = j := Fin.ext (hn.getElem_inj_iff.1 (Fin.ext h4))
      rw [h5]; rfl

/-- **The density of the rows.** -/
theorem fibre_mass (c : FiniteChartCode) (hc : c.Separable) (δ C P : ℝ) (hP : 1 < P)
    (h : ∀ (b : Fin c.blocks) (o : Fin (c.dim b) → ℤ)
      (n : Fin (compiledLayout c b).chunks.length → ℕ)
      (d : Fin (compiledLayout c b).chunks.length → ℤ),
      referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
        ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
          ∏ j, runLaw (n j) (d j))
    (e : F07.IntVec c.key.schema.chunks) (Y : F07.IntVec c.firsts) :
    (Measure.pi fun b => referenceBlockLaw c b P)
        {a | (∀ b i, δ * F05.peelingTime P ≤ ((a b).1.1.1.1 i : ℝ)) ∧ Y ∈ completionFiber c a e} ≤
      ∏ b, ENNReal.ofReal
        (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) := by
  have := fun b => blockLaw_probability c b P
  choose k i hk hi using fun b j => outer_coordinate c hc b j
  let D := (b : Fin c.blocks) → Fin (compiledLayout c b).chunks.length → ℤ
  let o (d : D) (b : Fin c.blocks) : Fin (c.dim b) → ℤ := (compiledProgram c).eval Y
    (fun j => e j + ∑ b, ∑ i : Fin (compiledLayout c b).chunks.length,
      if (compiledLayout c b).chunks[i] = j then d b i else 0) b
  let n (b : Fin c.blocks) (j : Fin (compiledLayout c b).chunks.length) : ℕ := (Y (k b j)).toNat
  let S (d : D) (b : Fin c.blocks) : Set (BlockAtom c b) :=
    {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
          z.1.2 = o d b ∧ z.1.1.2.1 = n b ∧ rawDiscrepancy z.1.1 = d b}
  have hsup : ∀ᵐ a ∂(Measure.pi fun b => referenceBlockLaw c b P), a ∈ supported c :=
    blocks_supported c hc P hP
  have hsub : {a : BlockAtoms c | (∀ b i, δ * F05.peelingTime P ≤ ((a b).1.1.1.1 i : ℝ)) ∧
      Y ∈ completionFiber c a e} ≤ᵐ[Measure.pi fun b => referenceBlockLaw c b P]
      (⋃ d : D, univ.pi (S d) : Set (BlockAtoms c)) := by
    filter_upwards [hsup] with a ha hY
    obtain ⟨h1, h2⟩ := hY
    refine mem_iUnion.2 ⟨fun b => rawDiscrepancy (a b).1.1, fun b _ => ⟨h1 b, (h2 b).symm, ?_, rfl⟩⟩
    funext j
    have h3 := (ha b).2 (i b j) _ (hi b j (a b).1.1)
    have h4 := congrFun (h2 b) (i b j)
    rw [hk b j, h3] at h4
    simp only [n, h4, Int.toNat_natCast]
  refine (measure_mono_ae hsub).trans ((measure_iUnion_le _).trans ?_)
  simp only [Measure.pi_pi]
  refine (ENNReal.tsum_le_tsum fun d => Finset.prod_le_prod fun b _ =>
    h b (o d b) (n b) (d b)).trans (le_of_eq ?_)
  rw [P562.tsum_fin_dependent_prod fun b (d : Fin (compiledLayout c b).chunks.length → ℤ) =>
    ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
      ∏ j, runLaw (n b j) (d j)]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [ENNReal.tsum_mul_left, P309.tsum_fin_prod _ fun j d => runLaw (n b j) d]
  simp only [runLaw_sum, Finset.prod_const_one, mul_one]

/-- The ranks: kernel and block lattices fill all first-scale integers. -/
theorem rank_le (c : FiniteChartCode) : c.firsts ≤ completionRank c +
    ∑ b, Module.finrank ℤ ((compiledProgram c).compile.lattice b) := by
  let p := (compiledProgram c).compile
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker p.M)
  rw [Module.finrank_fin_fun, p.M.quotKerEquivRange.finrank_eq] at h1
  let f : LinearMap.range p.M →ₗ[ℤ] ((b : Fin c.blocks) → p.lattice b) :=
    LinearMap.pi fun b => LinearMap.codRestrict (p.lattice b)
      ((LinearMap.proj b).comp (LinearMap.range p.M).subtype) (by
        rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    refine Subtype.ext (funext fun b => ?_)
    exact congrArg Subtype.val (congrFun hxy b)
  have h2 := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi_fintype] at h2
  change c.key.schema.first.length ≤
    Module.finrank ℤ (LinearMap.ker p.M) + ∑ b, Module.finrank ℤ (p.lattice b)
  omega

end CriticalFK.P1431
