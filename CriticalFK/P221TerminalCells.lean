import CriticalFK.P221RawCells

/-! Terminal restarts are genuine full-layer cells. This uses the two-step
composition identities and does not assume a mesh for the unstopped tree. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

theorem present_nonempty (R : HalfNode) (hR : (points R.domain).Nonempty)
    {a : List ℕ} (ha : (sweepNode R.domain R.mean R.field a).present = true) :
    (points (sweepNode R.domain R.mean R.field a).domain).Nonempty := by
  cases a using List.reverseRecOn with
  | nil => exact hR
  | append_singleton b i =>
    obtain ⟨_, hi, hd, _⟩ := P211.present_split ha
    rw [hd]
    exact ⟨_, P211.cell_nonempty hi⟩

theorem rawNice_labels (R : HalfNode) (hN : RawNice R)
    (a : List ℕ) (i : ℕ)
    (hp : (sweepNode R.domain R.mean R.field (a ++ [i])).present = true) :
    (sweepNode R.domain R.mean R.field (a ++ [i])).mean =
      (sweepNode R.domain R.mean R.field a).mean - 1 ∨
    (sweepNode R.domain R.mean R.field (a ++ [i])).mean =
      (sweepNode R.domain R.mean R.field a).mean + 1 := by
  obtain ⟨ha, hi, hd, _⟩ := P211.present_split hp
  have hne : (points (sweepNode R.domain R.mean R.field (a ++ [i])).domain).Nonempty := by
    rw [hd]; exact ⟨_, P211.cell_nonempty hi⟩
  have hn := hN a (hne.mono (P214.sweepNode_domain_subset _ _ _ a [i]))
  have hj := raw_step_index R a i hne
  rw [P214.sweepNode_append_singleton]
  exact P211.ch_mean hn.two hj

theorem active_even_under (R : HalfNode) (hN : RawNice R)
    (hne : (points R.domain).Nonempty) (n : ℕ) :
    ∀ a : List ℕ, a.length = 2 * n → R.field ∈ P211.alv R.domain R.mean a →
      P211.Under R (sweepNode R.domain R.mean R.field a) := by
  induction n with
  | zero =>
    intro a ha _
    obtain rfl := List.length_eq_zero_iff.mp ha
    have h := P211.under_refl R
    exact ⟨h.sub, h.up, h.down⟩
  | succ n ih =>
    intro a ha hp
    rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
    · simp at ha
    rcases List.eq_nil_or_concat e with rfl | ⟨b, j, rfl⟩
    · simp at ha; omega
    simp only [List.concat_eq_append] at ha hp ⊢
    have hb : b.length = 2 * n := by simp at ha; omega
    have hbp := P211.prefix_alv (by simp : [j, i] ≠ [])
      (by simpa using hp.1)
    have hneA := present_nonempty R hne hp.1
    have hneJ := hneA.mono (P214.sweepNode_domain_subset _ _ _ (b ++ [j]) [i])
    have hneB := hneJ.mono (P214.sweepNode_domain_subset _ _ _ b [j])
    have hmA := (P211.parity (rawNice_labels R hN) _ hp).1
      (by rw [ha]; exact even_two_mul _)
    have hmB := (P211.parity (rawNice_labels R hN) _ hbp).1
      (by rw [hb]; exact even_two_mul _)
    have hj := raw_step_index R b j hneJ
    have hi := raw_step_index R (b ++ [j]) i hneA
    have hm := hmA.trans hmB.symm
    rw [P214.sweepNode_append_singleton] at hi
    rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hm ⊢
    have h := P211.under_step (ih b hb hbp) (hN b hneB) hj hi hm
    exact ⟨h.sub, h.up, h.down⟩

theorem terminal_mean (R : HalfNode) {a : List ℕ}
    (ha : IsTerminal R.domain R.mean R.field a) :
    (sweepNode R.domain R.mean R.field a).mean = R.mean - 2 ∨
      (sweepNode R.domain R.mean R.field a).mean = R.mean + 2 := by
  cases a using List.reverseRecOn with
  | nil => exact Bool.noConfusion ha.2
  | append_singleton b i =>
    unfold IsTerminal at ha
    rw [P214.sweepNode_append_singleton] at ha ⊢
    have hp := of_decide_eq_true ha.1
    have ht := of_decide_eq_false ha.2
    change ¬ (_ ∧ _ ≠ _ ∧ _ ≠ _) at ht
    by_contra hn
    exact ht ⟨hp, (not_or.mp hn).1, (not_or.mp hn).2⟩

theorem terminal_full_cell (R : HalfNode) (hN : RawNice R)
    (hne : (points R.domain).Nonempty) {a : List ℕ}
    (ht : IsTerminal R.domain R.mean R.field a) :
    ∃ k, CellIndex R.domain (P211.FF R) k ∧
      (sweepNode R.domain R.mean R.field a).domain = cell R.domain (P211.FF R) k := by
  have htm := terminal_mean R ht
  rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
  · exact Bool.noConfusion ht.2
  simp only [List.concat_eq_append] at ht htm ⊢
  have hep := (P211.present_split ht.1).1
  have hlen : ¬ Even e.length := by
    intro he
    have hm := (P211.parity (rawNice_labels R hN) e hep).1 he
    have hi := rawNice_labels R hN e i ht.1
    rcases htm with htm | htm <;> rcases hi with hi | hi <;> linarith
  rcases List.eq_nil_or_concat e with rfl | ⟨b, j, rfl⟩
  · exact (hlen (by simp)).elim
  simp only [List.concat_eq_append] at ht htm hep hlen ⊢
  have hb : Even b.length := by
    simpa only [List.length_append, List.length_singleton, Nat.even_add_one, not_not] using hlen
  have hbp := (P211.present_split hep.1).1
  have hbm := (P211.parity (rawNice_labels R hN) b hbp).1 hb
  have hneA := present_nonempty R hne ht.1
  have hneJ := hneA.mono (P214.sweepNode_domain_subset _ _ _ (b ++ [j]) [i])
  have hneB := hneJ.mono (P214.sweepNode_domain_subset _ _ _ b [j])
  have hj := raw_step_index R b j hneJ
  have hi := raw_step_index R (b ++ [j]) i hneA
  have hm : (sweepNode R.domain R.mean R.field (b ++ [j] ++ [i])).mean ≠
      (sweepNode R.domain R.mean R.field b).mean := by
    rcases htm with htm | htm <;> intro he <;> linarith
  obtain ⟨n, hn⟩ := hb
  have hu := active_even_under R hN hne n b (by omega) hbp
  have hB := hN b hneB
  rw [P214.sweepNode_append_singleton] at hi
  rw [P214.sweepNode_append_singleton, P214.sweepNode_append_singleton] at hm ⊢
  obtain ⟨k, hk, he⟩ := P211.term_cell hB.comp hB.kids hj hi hm
  obtain ⟨l, hl, he'⟩ := hu.up k hk
  exact ⟨l, hl, he.trans he'⟩

end CriticalFK.P221
