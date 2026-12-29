import CriticalFK.P2246Plan

/-! P2280: cyclic lists. A bridge takes the two neighbours p, q out of the rim A p X q Q: the survivor is A Q, the child is X. New neighbours: the last one of A and the first one of Q, the last one and the first one of X. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P2280
open P2052 (Cyc cyc_rotate cyc_left cyc_right)

/-- Neighbours in a list. -/
def Adj (l : List ℕ) (a b : ℕ) : Prop := ∃ i, l[i]? = some a ∧ l[i+1]? = some b

theorem adj_append {M N : List ℕ} {a b : ℕ} : Adj (M ++ N) a b ↔ Adj M a b ∨ Adj N a b ∨ (M.getLast? = some a ∧ N.head? = some b) := by
  constructor
  · rintro ⟨i, h1, h2⟩
    rcases Nat.lt_trichotomy (i+1) M.length with h | h | h
    · rw [List.getElem?_append_left (by omega)] at h1 h2
      exact .inl ⟨i, h1, h2⟩
    · rw [List.getElem?_append_left (by omega)] at h1
      rw [List.getElem?_append_right (by omega), h, Nat.sub_self] at h2
      refine .inr (.inr ⟨?_, by rw [List.head?_eq_getElem?]; exact h2⟩)
      rw [List.getLast?_eq_getElem?, ← h, Nat.add_sub_cancel]; exact h1
    · rw [List.getElem?_append_right (by omega)] at h1 h2
      exact .inr (.inl ⟨i - M.length, h1, by rw [← h2]; congr 1; omega⟩)
  · rintro (⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨h1, h2⟩)
    · have := (List.getElem?_eq_some_iff.1 h2).1
      exact ⟨i, by rw [List.getElem?_append_left (by omega)]; exact h1, by rw [List.getElem?_append_left (by omega)]; exact h2⟩
    · refine ⟨M.length + i, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact h1
      · rw [List.getElem?_append_right (by omega), show M.length + i + 1 - M.length = i + 1 by omega]; exact h2
    · rw [List.getLast?_eq_getElem?] at h1
      have := (List.getElem?_eq_some_iff.1 h1).1
      rw [List.head?_eq_getElem?] at h2
      refine ⟨M.length - 1, by rw [List.getElem?_append_left this]; exact h1, ?_⟩
      rw [List.getElem?_append_right (by omega), show M.length - 1 + 1 - M.length = 0 by omega]; exact h2

theorem cyc_adj {l : List ℕ} {a b : ℕ} : Cyc l a b ↔ Adj l a b ∨ (l.getLast? = some a ∧ l.head? = some b) := by
  rw [List.getLast?_eq_getElem?, List.head?_eq_getElem?]
  constructor
  · rintro ⟨i, h1, h2⟩
    have hi := (List.getElem?_eq_some_iff.1 h1).1
    rcases (Nat.succ_le_of_lt hi).eq_or_lt with h | h
    · rw [show i + 1 = l.length from h, Nat.mod_self] at h2
      exact .inr ⟨by rw [← h]; exact h1, h2⟩
    · rw [Nat.mod_eq_of_lt h] at h2; exact .inl ⟨i, h1, h2⟩
  · rintro (⟨i, h1, h2⟩ | ⟨h1, h2⟩)
    · exact P2052.cyc_step h1 h2
    · have := (List.getElem?_eq_some_iff.1 h1).1
      exact ⟨_, h1, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; exact h2⟩

theorem cyc_turn {l : List ℕ} {m a b : ℕ} : Cyc (l.rotate m) a b ↔ Cyc l a b := by
  refine ⟨cyc_rotate, fun h => ?_⟩
  obtain ⟨m', h'⟩ : ∃ m', (l.rotate m).rotate m' = l := by
    refine ⟨l.length - m % l.length, ?_⟩
    rw [← List.rotate_mod l m, List.rotate_rotate]
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · rw [List.eq_nil_of_length_eq_zero h0]; simp
    · rw [Nat.add_sub_cancel' (Nat.mod_lt _ h0).le, List.rotate_length]
  exact cyc_rotate (r := m') (by rw [h']; exact h)

/-- p, X, q stand in the rim l; without them it is l'. -/
def Cut (l l' X : List ℕ) (p q : ℕ) : Prop := l.Nodup ∧ X ≠ [] ∧ ∃ A Q m m', A ≠ [] ∧ Q ≠ [] ∧ l.rotate m = A ++ ([p] ++ (X ++ ([q] ++ Q))) ∧ l'.rotate m' = A ++ Q

variable {l l' X : List ℕ} {p q a b : ℕ}

theorem last_some {A : List ℕ} (h : A ≠ []) : ∃ w, A.getLast? = some w := ⟨_, List.getLast?_eq_some_getLast h⟩
theorem head_some {A : List ℕ} (h : A ≠ []) : ∃ w, A.head? = some w := ⟨_, List.head?_eq_some_head h⟩
theorem head_app {A B : List ℕ} (h : A ≠ []) : (A ++ B).head? = A.head? := by cases A <;> simp_all
theorem last_app {A B : List ℕ} (h : B ≠ []) : (A ++ B).getLast? = B.getLast? := by
  rw [List.getLast?_append]; obtain ⟨w, hw⟩ := last_some h; rw [hw]; rfl

/-- The six neighbourhoods at the cut. -/
theorem Cut.ends (h : Cut l l' X p q) : ∃ w v x y, Cyc l w p ∧ Cyc l q v ∧ Cyc l' w v ∧ Cyc l p x ∧ Cyc l y q ∧ Cyc X y x ∧
    (∀ a b, Cyc l' a b → Cyc l a b ∨ (a = w ∧ b = v)) ∧ ∀ a b, Cyc X a b → Cyc l a b ∨ (a = y ∧ b = x) := by
  obtain ⟨-, hX, A, Q, m, m', hA, hQ, h1, h2⟩ := h
  obtain ⟨w, hw⟩ := last_some hA
  obtain ⟨v, hv⟩ := head_some hQ
  obtain ⟨x, hx⟩ := head_some hX
  obtain ⟨y, hy⟩ := last_some hX
  have e1 : ∀ a b, Cyc l a b ↔ Cyc (A ++ ([p] ++ (X ++ ([q] ++ Q)))) a b := fun a b => by rw [← h1, cyc_turn]
  have e2 : ∀ a b, Cyc l' a b ↔ Cyc (A ++ Q) a b := fun a b => by rw [← h2, cyc_turn]
  have L : (A ++ ([p] ++ (X ++ ([q] ++ Q)))).getLast? = Q.getLast? := by
    rw [last_app (by simp), last_app (by simp), last_app (by simp), last_app hQ]
  refine ⟨w, v, x, y, ?_, ?_, ?_, ?_, ?_, ?_, fun a b h => ?_, fun a b h => ?_⟩
  · rw [e1, cyc_adj, adj_append]; exact .inl (.inr (.inr ⟨hw, rfl⟩))
  · rw [e1, cyc_adj, adj_append, adj_append, adj_append, adj_append]
    exact .inl (.inr (.inl (.inr (.inl (.inr (.inl (.inr (.inr ⟨rfl, hv⟩))))))))
  · rw [e2, cyc_adj, adj_append]; exact .inl (.inr (.inr ⟨hw, hv⟩))
  · rw [e1, cyc_adj, adj_append, adj_append]
    exact .inl (.inr (.inl (.inr (.inr ⟨rfl, by rw [head_app hX]; exact hx⟩))))
  · rw [e1, cyc_adj, adj_append, adj_append, adj_append]
    exact .inl (.inr (.inl (.inr (.inl (.inr (.inr ⟨hy, rfl⟩))))))
  · exact cyc_adj.2 (.inr ⟨hy, hx⟩)
  · rw [e2, cyc_adj, adj_append, head_app hA, last_app hQ] at h
    rw [e1, cyc_adj, L, head_app hA, adj_append, adj_append, adj_append, adj_append]
    rcases h with (h | h | ⟨h, h'⟩) | h
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inl (.inr (.inl (.inr (.inl (.inr (.inl h)))))))))
    · exact .inr ⟨Option.some.inj (h.symm.trans hw), Option.some.inj (h'.symm.trans hv)⟩
    · exact .inl (.inr h)
  · rw [cyc_adj] at h
    rcases h with h | ⟨h, h'⟩
    · left; rw [e1, cyc_adj, adj_append, adj_append, adj_append]
      exact .inl (.inr (.inl (.inr (.inl (.inl h)))))
    · exact .inr ⟨Option.some.inj (h.symm.trans hy), Option.some.inj (h'.symm.trans hx)⟩

theorem Cut.out (h : Cut l l' X p q) (g : Cyc l' a b) (hn : ¬ Cyc l a b) : Cyc l a p ∧ Cyc l q b := by
  obtain ⟨w, v, x, y, h1, h2, -, -, -, -, h3, -⟩ := h.ends
  obtain ⟨rfl, rfl⟩ := (h3 a b g).resolve_left hn
  exact ⟨h1, h2⟩
theorem Cut.kid (h : Cut l l' X p q) (g : Cyc X a b) (hn : ¬ Cyc l a b) : Cyc l a q ∧ Cyc l p b := by
  obtain ⟨w, v, x, y, -, -, -, h1, h2, -, -, h3⟩ := h.ends
  obtain ⟨rfl, rfl⟩ := (h3 a b g).resolve_left hn
  exact ⟨h2, h1⟩
theorem Cut.out_back (h : Cut l l' X p q) (g : Cyc l a p) (g' : Cyc l q b) : Cyc l' a b := by
  obtain ⟨w, v, x, y, h1, h2, h3, -⟩ := h.ends
  rwa [cyc_left h.1 g h1, cyc_right h.1 g' h2]
theorem Cut.kid_back (h : Cut l l' X p q) (g : Cyc l a q) (g' : Cyc l p b) : Cyc X a b := by
  obtain ⟨w, v, x, y, -, -, -, h1, h2, h3, -⟩ := h.ends
  rwa [cyc_left h.1 g h2, cyc_right h.1 g' h1]

theorem Cut.mem (h : Cut l l' X p q) {v : ℕ} : v ∈ l ↔ v ∈ l' ∨ v ∈ X ∨ v = p ∨ v = q := by
  obtain ⟨-, -, A, Q, m, m', -, -, h1, h2⟩ := h
  rw [← List.mem_rotate (n := m), h1, ← List.mem_rotate (l := l') (n := m'), h2]
  simp only [List.mem_append, List.mem_singleton]; tauto

theorem Cut.gone (h : Cut l l' X p q) : p ≠ q ∧ (p ∉ l' ∧ p ∉ X) ∧ q ∉ l' ∧ q ∉ X := by
  obtain ⟨h0, -, A, Q, m, m', -, -, h1, h2⟩ := h
  have h3 : (l.rotate m).Nodup := List.nodup_rotate.2 h0
  rw [h1] at h3
  rw [← List.mem_rotate (l := l') (n := m'), ← List.mem_rotate (l := l') (n := m'), h2]
  simp only [List.nodup_append, List.mem_append, List.mem_singleton, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true, true_and, forall_eq, not_or, ne_eq] at h3 ⊢
  obtain ⟨-, ⟨⟨-, ⟨-, a1⟩, a2⟩, a3⟩, a4⟩ := h3
  refine ⟨fun h => ?_, ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact a3 q (.inr (.inl rfl)) h
  · exact a4 p h p (.inl rfl) rfl
  · exact a3 p (.inr (.inr h)) rfl
  · exact a3 p (.inl h) rfl
  · exact a4 q h q (.inr (.inr (.inl rfl))) rfl
  · exact a1 q h rfl
  · exact a2 q h q (.inl rfl) rfl
end CriticalFK.P2280
