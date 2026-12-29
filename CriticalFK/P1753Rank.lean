import CriticalFK.P883Ratio
import CriticalFK.P1302BlockRows
import CriticalFK.P1430Rows

/-! P1753: rank of the lattice of one completion fibre. Both ends of a retained sweep and the outer size
of a retained chunk are independent coordinates, each once. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1753
open I01

/-- A row which the raw stage fixes is the row of one retained item. -/
theorem fixed_item (c : FiniteChartCode) (b : Fin c.blocks)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length)
    (q : SlotRowQuery) (h : (localRetainedRow (compiledLayout c b) a q.kind).isSome = true) :
    ∃ i, P1302.itemRow c b i = q := by
  have hf : ∀ {n : ℕ} (p : Fin n → Bool), ((List.finRange n).find? p).isSome = true → ∃ j, p j = true := by
    intro n p h
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 h
    exact ⟨j, List.find?_some hj⟩
  cases q <;> simp only [SlotRowQuery.kind, localRetainedRow, Option.isSome_map, Option.isSome_none,
    Bool.false_eq_true] at h
  · obtain ⟨j, hj⟩ := hf _ h
    exact ⟨.inr j, congrArg _ (of_decide_eq_true hj)⟩
  · obtain ⟨j, hj⟩ := hf _ h
    exact ⟨.inl (.inl j), congrArg _ (of_decide_eq_true hj)⟩
  · obtain ⟨j, hj⟩ := hf _ h
    exact ⟨.inl (.inr j), congrArg _ (of_decide_eq_true hj)⟩

theorem fibre_rank (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    Module.finrank ℤ ((compiledProgram c).compile.lattice b) =
      Module.finrank ℤ (P883.fibreLattice c b) +
        (2 * (compiledLayout c b).sweeps.length + (compiledLayout c b).chunks.length) := by
  obtain ⟨x, P, m, hx⟩ := P552.compilable_realized c hc.1
  obtain ⟨J, hJ⟩ := P1302.positions hx b
  let L := (compiledProgram c).compile.lattice b
  let φ : L →ₗ[ℤ] (P1302.RetainedItem c b → ℤ) := (LinearMap.funLeft ℤ ℤ J).comp L.subtype
  have hs : LinearMap.range φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun z => ?_
    obtain ⟨v, hv, h⟩ := P1302.items_independent hc b J hJ z
    exact ⟨⟨v, hv⟩, funext h⟩
  have hk : (LinearMap.ker φ).map L.subtype = P883.fibreLattice c b := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w.2, fun i hi => ?_⟩
      obtain ⟨t, ht⟩ := fixed_item c b _ c.rows[b][i] hi
      have he : J t = i := List.nodup_iff_injective_getElem.mp (P553.rows_nodup c hc.1 b)
        ((hJ t).trans ht)
      rw [← he]
      exact congrFun (LinearMap.mem_ker.1 hw) t
    · rintro ⟨h1, h2⟩
      refine ⟨⟨v, h1⟩, LinearMap.mem_ker.2 (funext fun t => h2 (J t) ?_), rfl⟩
      obtain ⟨z, hz⟩ := P1302.item_value c b (referenceCemetery _ _) t
      have hr : (compiledProgram c).compile.rowKind b (J t) = (P1302.itemRow c b t).kind :=
        congrArg SlotRowQuery.kind (hJ t)
      rw [hr, hz]; rfl
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  rw [φ.quotKerEquivRange.finrank_eq, hs, finrank_top] at h1
  have h2 : Module.finrank ℤ ((LinearMap.ker φ).map L.subtype) = Module.finrank ℤ (LinearMap.ker φ) :=
    (Submodule.equivMapOfInjective L.subtype L.injective_subtype _).finrank_eq.symm
  rw [hk] at h2
  have h3 : Module.finrank ℤ (P1302.RetainedItem c b → ℤ) =
      2 * (compiledLayout c b).sweeps.length + (compiledLayout c b).chunks.length := by
    rw [Module.finrank_fintype_fun_eq_card]
    simp only [P1302.RetainedItem, Fintype.card_sum, Fintype.card_fin]; ring
  rw [h3, ← h2] at h1
  exact h1.symm.trans (add_comm _ _)

end CriticalFK.P1753
