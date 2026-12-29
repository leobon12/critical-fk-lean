import CriticalFK.P1374Touch
import CriticalFK.P873Outline

/-! P1374: the cell of a primary caller contains the cells of its descendants. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1374
open I01 S03 S08 S48

/-- The caller from which an address of one side descends. -/
theorem side_caller (x : PalmSample) (s : Bool) (l : List ℕ) :
    finiteCaller x (sideAddress s l) = (embeddedCut (markedLoop x)).bind fun q =>
      descendCaller x.2.1 (freshCaller x.2.1 (if s then q.2 else q.1) true) l := by
  unfold finiteCaller
  cases s
  · cases l with
    | nil => rfl
    | cons i l => rfl
  · rfl

theorem descend_append {k : ℕ} (x : FiniteSample k) (l m : List ℕ) : ∀ c : FanCaller (ST1.representative x.1.1),
    descendCaller x c (l ++ m) = (descendCaller x c l).bind fun d => descendCaller x d m := by
  induction l with
  | nil => intro c; rfl
  | cons i l ih =>
    intro c
    simp only [List.cons_append, descendCaller, Option.bind_assoc]
    exact Option.bind_congr fun d _ => ih d

/-- The cell of a descendant is a part of the cell. -/
theorem cell_descend {x : PalmSample} {s : Bool} {l m : List ℕ} {c d}
    (hc : finiteCaller x (sideAddress s l) = some c) (hd : finiteCaller x (sideAddress s (l ++ m)) = some d) :
    d.disk.cell ⊆ c.disk.cell := by
  have hx := P872.exact_caller x _ hc
  rw [side_caller] at hc hd
  obtain ⟨q, hq, hc⟩ := Option.bind_eq_some_iff.1 hc
  obtain ⟨q', hq', hd⟩ := Option.bind_eq_some_iff.1 hd
  cases hq.symm.trans hq'
  rw [descend_append, hc] at hd
  exact (descend_keep (Q := fun D => P872.Exact D ∧ D.cell ⊆ c.disk.cell) (fun z a hz ha =>
    ⟨⟨(P872.exact_event hz.1 ha).1, (event_cells hz.1 ha).1.trans hz.2⟩,
      ⟨(P872.exact_event hz.1 ha).2, (event_cells hz.1 ha).2.trans hz.2⟩⟩) m ⟨hx, subset_rfl⟩ hd).2

/-- A disk is not empty. -/
theorem cell_nonempty {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : D.cell.Nonempty := by
  by_cases h : D.filling.1 = 0
  · exact ⟨D.point, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨d, -⟩ := P490.bd_exists D.filling.2 (Nat.pos_of_ne_zero h) 0
    exact ⟨_, P1284.origin_mem_cell D d⟩

/-- State and event at a step of a primary caller. -/
theorem request_fair {x : PalmSample} {a : S12.Address} {l : ℕ} {z e} (hz : requestState x a l = some z)
    (he : (requestTrace x a)[l]? = some e) : IsPeelEvent x.2.1 z e ∧ P872.Exact z.disk ∧ Fair z.disk := by
  cases hc : finiteCaller x a with
  | none => simp [requestState, hc] at hz
  | some c =>
    obtain ⟨h1, h2⟩ := P872.request_step hz he
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at he
    refine ⟨h1, h2, (caller_keep (Q := Fair) (fun z a h h' => fair_event h h') (fair_caller x a hc) he ?_).2⟩
    simp only [requestState, hc] at hz
    unfold P872.before P872.start
    split_ifs at hz ⊢ with h0
    · simpa using hz
    · simpa using hz

end CriticalFK.P1374
#print axioms CriticalFK.P1374.cell_descend
#print axioms CriticalFK.P1374.request_fair
