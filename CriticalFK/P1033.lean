import CriticalFK.P989Plan

/-! P1033: occupied immediate pieces have good charts and are pairwise disjoint. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P1033
open S44 S49 P25 P609

/-- Domains of distinct entries are disjoint; the bank `b` may depend on the side. -/
theorem domains_disjoint {b : Side → Side} {x : Duo} {c : Curve}
    (hc : S41.GoodCut 2 (x.1, c)) {q r : Side × ℕ}
    (hq : ((cutList q.1 (b q.1) x c).out q.2).isSome)
    (hr : ((cutList r.1 (b r.1) x c).out r.2).isSome) (hne : q ≠ r) :
    Disjoint ((cutList q.1 (b q.1) x c).piece q.2).U ((cutList r.1 (b r.1) x c).piece r.2).U := by
  obtain ⟨d₀, hd₀⟩ := hc.2.2.1
  let d : Side → CutData := fun s =>
    if ∃ k, ((cutList s (b s) x c).out k).isSome then cutList s (b s) x c else d₀ s
  have hd : S41.IsCut 2 (S41.Cut.raw (x.1, c)) d := fun s => by
    dsimp only [d]
    split_ifs with H
    · obtain ⟨k, hk⟩ := H
      exact (P468.cutList_spec hk).1
    · exact hd₀ s
  have eq : d q.1 = cutList q.1 (b q.1) x c := ite_eq_left ⟨q.2, hq⟩
  have er : d r.1 = cutList r.1 (b r.1) x c := ite_eq_left ⟨r.2, hr⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hr
  have hU := (Sk15.piece_geom (P468.cutList_entry hp).1).1
  have hU' := (Sk15.piece_geom (P468.cutList_entry hp').1).1
  refine disjoint_left.2 fun z hz hz' => hne ?_
  have he := Sk15.comp_eq_of_mem hU hU' hz hz'
  have hsingle : S41.Cut.raw (x.1, c) 0 = some (0, x.1, fun _ => c) := by
    simp [S41.Cut.raw, RawChain.single]
  refine ((hc.2.2.2 d hd).1 0 0 x.1 (fun _ => c) hsingle _ hU).unique ?_ ?_
  · rw [eq]
    exact ⟨hq, P468.cutList_idx hq, rfl⟩
  · rw [er]
    exact ⟨hr, P468.cutList_idx hr, he.symm⟩

/-- An occupied piece of a bead is a bead or a disk of the tree. -/
theorem piece_gd {x : Duo} (hg : P989.good x) (hC : P989.charted x) {s : Side} {σ : List ℕ}
    {v : Node} (hv : bead s x σ = some v) {q : Side × ℕ} (hq : P989.occupied s σ v q) :
    Gd (v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F) := by
  obtain ⟨t, k⟩ := q
  dsimp only [P989.occupied] at hq ⊢
  by_cases hσ : σ = []
  · subst hσ
    have hv' : bead t x [] = some v := hv
    simp only [List.length_nil] at hq ⊢
    rw [lists_zero s t] at hq ⊢
    obtain ⟨w, hw, h⟩ := next_in (k := k) hv' (by simpa using hq)
    have h2 := h.2.2
    simp only [ite_true, List.length_nil] at h2
    exact h2 ▸ hC.1 t _ w hw
  · by_cases ht : t = s
    · subst ht
      obtain ⟨w, hw, h⟩ := cell_of (hg t σ v hv) hσ hv hq
      exact h.2.2 ▸ hC.2 t σ w hw
    · obtain rfl : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
      obtain ⟨w, hw, h⟩ := next_in (k := k) hv (by rwa [ite_eq_right hσ])
      have h2 := h.2.2
      rw [ite_eq_right hσ] at h2
      exact h2 ▸ hC.1 s _ w hw

theorem Gap2_of : CriticalFK.P989.Gap2 := by
  intro x hg hC s σ v hv
  refine ⟨fun q hq => piece_gd hg hC hv hq, fun q r hq hr hne => ?_⟩
  have hd := domains_disjoint (b := fun t => if σ.length = 0 then t.opp else s.opp)
    (hg s σ v hv).good hq hr hne
  have fq := piece_facts hq
  have fr := piece_facts hr
  show Disjoint ((v.chart ∘ _) '' half) ((v.chart ∘ _) '' half)
  rw [image_comp, image_comp, fq.1, fr.1]
  exact hd.image ((hC.1 s σ v hv).inj.mono subset_closure) fq.2.2 fr.2.2

end CriticalFK.P1033

#print axioms CriticalFK.P1033.Gap2_of
