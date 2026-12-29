import CriticalFK.I01DefsTreeCharts

/-! K19: the clause of `FiniteChartCode.Separable`: no piece stands twice in a group. -/
noncomputable section
open scoped Classical
namespace CriticalFK.K19
open I01

variable {c : FiniteChartCode}

/-- No piece stands twice in a group. -/
theorem nodup (h : c.Separable) : ∀ g ∈ c.groups, g.Nodup := h.2.2.1.1.2

/-- The list of pieces of a block. -/
theorem block_nodup (h : c.Separable) (b : ℕ) : (c.groups.getD b []).Nodup := by
  rw [List.getD_eq_getElem?_getD]
  cases hg : c.groups[b]? with
  | none => exact List.nodup_nil
  | some g => exact nodup h g (List.mem_of_getElem? hg)

/-- Two places of a block with the same piece are the same place. -/
theorem place_unique (h : c.Separable) {b k l i : ℕ} (hk : (c.groups.getD b [])[k]? = some i) (hl : (c.groups.getD b [])[l]? = some i) : k = l := by
  obtain ⟨hk', e⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hl', e'⟩ := List.getElem?_eq_some_iff.1 hl
  exact (List.Nodup.getElem_inj_iff (block_nodup h b)).1 (e.trans e'.symm)

/-- A terminal belongs to one block (the projection did not move). -/
theorem once (h : c.Separable) : ∀ (b b' : Fin c.blocks) (i : ℕ), SlotRowQuery.terminal i ∈ c.rows[b] → SlotRowQuery.terminal i ∈ c.rows[b'] → b = b' := h.2.2.1.2

end CriticalFK.K19
#print axioms CriticalFK.K19.place_unique
