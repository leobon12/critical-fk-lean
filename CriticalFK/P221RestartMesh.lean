import CriticalFK.P221Unstopped
import CriticalFK.P221Mesh
import Mathlib.Data.Set.Card

/-! Continuing a stopped sweep through terminal cells. The finite exit-domain
premise below is geometric, not a uniform mesh assertion about the raw tree. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10

/-- Every nonempty raw node which is no longer present has a genuinely
terminal proper prefix. Invalid component indices cannot cause this case. -/
theorem raw_first_terminal (U : Window) (c : ℝ) (h : Fld U) (a : List ℕ)
    (hne : (points (sweepNode U c h a).domain).Nonempty) :
    (sweepNode U c h a).present = true ∨
      ∃ b e, a = b ++ e ∧ IsTerminal U c h b ∧ e ≠ [] := by
  induction a using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton a i ih =>
    have hpar := hne.mono (P214.sweepNode_domain_subset U c h a [i])
    rcases ih hpar with hp | ⟨b, e, rfl, hb, he⟩
    · by_cases ha : (sweepNode U c h a).active = true
      · left
        rw [P214.sweepNode_append_singleton]
        apply decide_eq_true
        refine ⟨hp, ha, ?_⟩
        obtain ⟨x, hx⟩ := hne
        rw [P214.sweepNode_append_singleton] at hx
        exact P202.index_of_mem hx
      · exact Or.inr ⟨a, [i], rfl, ⟨hp, Bool.eq_false_iff.mpr ha⟩, by simp⟩
    · exact Or.inr ⟨b, e ++ [i], by simp, hb, by simp⟩

theorem raw_restart_domain (R : HalfNode) (a b : List ℕ) :
    (sweepNode (sweepNode R.domain R.mean R.field a).domain
      (sweepNode R.domain R.mean R.field a).mean
      (sweepNode R.domain R.mean R.field a).field b).domain =
        (sweepNode R.domain R.mean R.field (a ++ b)).domain := by
  simpa only [restartData, rootNode] using congrArg HalfNode.domain
    (restarted_continuation_data R.domain R.mean R.field a b)

/-- A finite collection of possible large exit domains, each strictly inside
its restarting caller, upgrades stopped-tree finiteness to raw-tree finiteness.
No bound on the number of small terminal domains is needed. -/
theorem finite_raw_of_finite_exit_domains (R : HalfNode) (P : Window → Prop)
    (hne : ∀ a, P (sweepNode R.domain R.mean R.field a).domain →
      (points (sweepNode R.domain R.mean R.field a).domain).Nonempty)
    (hmono : ∀ a b, P (sweepNode R.domain R.mean R.field (a ++ b)).domain →
      P (sweepNode R.domain R.mean R.field a).domain)
    (hf : ∀ a, {b : List ℕ |
      (sweepNode (sweepNode R.domain R.mean R.field a).domain
        (sweepNode R.domain R.mean R.field a).mean
        (sweepNode R.domain R.mean R.field a).field b).present = true ∧
      P (sweepNode R.domain R.mean R.field (a ++ b)).domain}.Finite)
    (F : Set Window) (hF : F.Finite)
    (hexit : ∀ a b,
      IsTerminal (sweepNode R.domain R.mean R.field a).domain
        (sweepNode R.domain R.mean R.field a).mean
        (sweepNode R.domain R.mean R.field a).field b →
      P (sweepNode R.domain R.mean R.field (a ++ b)).domain →
      (sweepNode R.domain R.mean R.field (a ++ b)).domain ∈ F ∧
      (sweepNode R.domain R.mean R.field (a ++ b)).domain <
        (sweepNode R.domain R.mean R.field a).domain) :
    {a : List ℕ | P (sweepNode R.domain R.mean R.field a).domain}.Finite := by
  let N (a : List ℕ) := sweepNode R.domain R.mean R.field a
  let below (a : List ℕ) := {D ∈ F | D < (N a).domain}
  have hbelow (a) : (below a).Finite := hF.subset fun _ h => h.1
  have decrease (a b) (ht : IsTerminal (N a).domain (N a).mean (N a).field b)
      (hp : P (N (a ++ b)).domain) : (below (a ++ b)).ncard < (below a).ncard := by
    obtain ⟨hm, hlt⟩ := hexit a b ht hp
    apply Set.ncard_lt_ncard _ (hbelow a)
    refine ⟨fun D hD => ⟨hD.1, lt_trans hD.2 hlt⟩, ?_⟩
    intro hsub
    have hh := hsub (show (N (a ++ b)).domain ∈ below a from ⟨hm, hlt⟩)
    exact (lt_irrefl _) hh.2
  have aux : ∀ n a, (below a).ncard = n →
      {b : List ℕ | P (N (a ++ b)).domain}.Finite := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a hn
      let T := {b : List ℕ | IsTerminal (N a).domain (N a).mean (N a).field b ∧
        P (N (a ++ b)).domain}
      have hT : T.Finite := (hf a).subset fun b hb => ⟨hb.1.1, hb.2⟩
      have hdesc (b : List ℕ) (hb : b ∈ T) :
          {e : List ℕ | P (N ((a ++ b) ++ e)).domain}.Finite :=
        ih _ (hn ▸ decrease a b hb.1 hb.2) (a ++ b) rfl
      apply ((hf a).union (hT.biUnion fun b hb =>
        (hdesc b hb).image (fun e => b ++ e))).subset
      intro e he
      have hne' : (points (sweepNode (N a).domain (N a).mean (N a).field e).domain).Nonempty := by
        rw [raw_restart_domain]
        exact hne _ he
      rcases raw_first_terminal (N a).domain (N a).mean (N a).field e hne' with
        hp | ⟨b, c, rfl, ht, _⟩
      · exact Or.inl ⟨hp, he⟩
      · have hp : P (N (a ++ b)).domain := hmono (a ++ b) c (by simpa using he)
        exact Or.inr (mem_iUnion₂.mpr ⟨b, ⟨ht, hp⟩, c, by simpa using he, rfl⟩)
  simpa only [List.nil_append] using aux (below []).ncard [] rfl

end CriticalFK.P221
