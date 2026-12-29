import CriticalFK.S19StatementsAssembly

/-! P386: a recursion record is a finite tree over countable labels. -/
noncomputable section
namespace CriticalFK.P386
open F14 S19

theorem small_countable (n : ℕ) : {t : RecursionTree | sizeOf t < n}.Countable := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : Countable {t : RecursionTree | sizeOf t < n} := ih.to_subtype
    refine (Set.countable_range (fun x : ℕ × Word × List {t : RecursionTree | sizeOf t < n} =>
      RecursionTree.node x.1 x.2.1 (x.2.2.map Subtype.val))).mono ?_
    rintro ⟨p, w, ts⟩ ht
    have hs : ∀ t ∈ ts, sizeOf t < n := by
      intro t h
      have h1 := List.sizeOf_lt_of_mem h
      have h2 : sizeOf (RecursionTree.node p w ts) < n + 1 := ht
      simp only [RecursionTree.node.sizeOf_spec] at h2
      omega
    refine ⟨(p, w, ts.attach.map fun t => ⟨t.1, hs t.1 t.2⟩), ?_⟩
    simp [List.map_map, Function.comp_def]

theorem TreeCodeCountable_of : CriticalFK.S19.TreeCodeCountable := by
  refine Set.countable_univ_iff.mp ((Set.countable_iUnion small_countable).mono ?_)
  intro t _
  exact Set.mem_iUnion.mpr ⟨sizeOf t + 1, Nat.lt_succ_self _⟩

end CriticalFK.P386
