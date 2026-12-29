import CriticalFK.P215NodeContact

/-! A full-cell wall touching this half-layer is drawn by the next one. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

variable {U : Window} {c : ℝ} {h : Fld U}

theorem live_mean_avoids {a : List ℕ} (hl : (sweepNode U c h a).active = true) :
    (sweepNode U c h a).mean ≠ c - 2 ∧ (sweepNode U c h a).mean ≠ c + 2 := by
  rcases List.eq_nil_or_concat a with rfl | ⟨e, i, rfl⟩
  · change c ≠ c - 2 ∧ c ≠ c + 2
    constructor <;> linarith
  · simp only [List.concat_eq_append, P214.sweepNode_append_singleton] at hl ⊢
    exact (of_decide_eq_true hl : _ ∧ _ ∧ _).2

theorem fullCell_drawn_next
    (hb : Bornology.IsBounded (points U))
    (hnice : ∀ a : List ℕ, (sweepNode U c h a).present = true →
      (sweepNode U c h a).active = true → P211.Nice (sweepNode U c h a))
    (ht : TerminalOff (rootNode U c h)) {a : List ℕ}
    (hp : (sweepNode U c h a).present = true) (hl : (sweepNode U c h a).active = true)
    {V : S10.Wall} (hV : V.Valid) (hVF : V.loop.trace ⊆ pt '' (fullLayer U c h).trace)
    {t : Side} {m : ℕ}
    (hm : CellIndex (sweepNode U c h a).domain (P211.FF (sweepNode U c h a)) m)
    (he : V.side t = onSphere (cell (sweepNode U c h a).domain
      (P211.FF (sweepNode U c h a)) m)) {z : ℂ}
    (hzV : pt z ∈ V.loop.trace) (hzH : z ∈ (P211.HL (sweepNode U c h a)).trace) :
    V.loop.trace ⊆ pt '' drawnHalfLayers U c h (a.length + 2) := by
  let N := sweepNode U c h a
  have hn : P211.Nice N := hnice a hp hl
  have hbN := hb.subset (P214.sweepNode_domain_subset_root U c h a)
  have htrace := P211.trace_of_side hV (hbN.subset (P202.cell_le' _ _ _)) he
  have hzE : z ∈ frontier (points (cell N.domain (P211.FF N) m)) := by
    rw [htrace] at hzV
    exact P211.pt_mem.mp hzV
  obtain ⟨j, k, hj, hk, hsub⟩ := P211.locate hn.comp hm
  have ej := P214.sweepNode_append_singleton U c h a j
  have ek := P214.sweepNode_append_singleton U c h (a ++ [j]) k
  have hpj : (sweepNode U c h (a ++ [j])).present = true := by
    rw [ej]; exact decide_eq_true ⟨hp, hl, hj⟩
  by_cases hlj : (sweepNode U c h (a ++ [j])).active = true
  · have hnj := hnice (a ++ [j]) hpj hlj
    by_cases hmean : (P211.ch (P211.ch N j) k).mean = N.mean
    · have hpk : (sweepNode U c h (a ++ [j] ++ [k])).present = true := by
        rw [ek]; exact decide_eq_true ⟨hpj, hlj, by rw [ej]; exact hk⟩
      have hlk : (sweepNode U c h (a ++ [j] ++ [k])).active = true := by
        rw [ek]
        apply decide_eq_true
        refine ⟨⟨hpj, hlj, by rw [ej]; exact hk⟩, ?_, ?_⟩
        · change (P211.ch (sweepNode U c h (a ++ [j])) k).mean ≠ c - 2
          rw [ej]
          exact hmean ▸ (live_mean_avoids hl).1
        · change (P211.ch (sweepNode U c h (a ++ [j])) k).mean ≠ c + 2
          rw [ej]
          exact hmean ▸ (live_mean_avoids hl).2
      have hnk := hnice (a ++ [j] ++ [k]) hpk hlk
      obtain ⟨l, hil, hel⟩ := P211.in_ret hn.comp hn.kids hj hk hmean hm hsub
      have hcl : z ∈ closure (points (cell (P211.ch (P211.ch N j) k).domain
          (P211.FF (P211.ch (P211.ch N j) k)) l)) := hel ▸ frontier_subset_closure hzE
      rw [ek, ej] at hnk
      exact False.elim ((P214.cell_subset N.domain (P211.HL N) j
        (P202.cell_le' _ _ _ (hnk.rim l hil hcl))).2 hzH)
    · have heq := P211.in_term hn.comp hn.kids hj hk hmean hm hsub
      rw [heq] at htrace
      rw [htrace]
      apply image_mono
      have hf := P211.frontier_cell hnj.two.A.frontier k
      rw [ej] at hf
      have hd := drawn_contains_layer (a := a ++ [j]) (n := a.length + 2) (by simp) hpj hlj
      rw [ej] at hd
      exact hf.trans hd
  · have hf : frontier (points (P211.ch N j).domain) ⊆
        drawnHalfLayers U c h (a.length + 2) :=
      (P211.frontier_cell hn.two.A.frontier j).trans
        (drawn_contains_layer (by omega) hp hl)
    intro x hx
    obtain ⟨w, hw, rfl⟩ := htrace ▸ hx
    have hwcl : w ∈ closure (points (P211.ch N j).domain) :=
      closure_mono (hsub.trans (P202.cell_le' _ _ _)) (frontier_subset_closure hw)
    have hwoff : w ∉ points (P211.ch N j).domain := by
      intro hwj
      have hterm : IsTerminal U c h (a ++ [j]) := ⟨hpj, Bool.eq_false_iff.mpr hlj⟩
      have hwj' : w ∈ points (sweepNode U c h (a ++ [j])).domain := by
        rw [ej]; exact hwj
      apply disjoint_left.mp (ht _ hterm) hwj' 
      exact P211.pt_mem.mp (hVF hx)
    exact ⟨w, hf ⟨hwcl, fun hi => hwoff (interior_subset hi)⟩, rfl⟩

end CriticalFK.P215
