import CriticalFK.P469RootClock

/-! The two bank lengths of a cell, read from the nested lengths. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44 MoT.S13V

def nodeLists (s : Side) (n : ℕ) (v : Node) (t : Side) : CutData :=
  cutList t s.opp v.duo (nodeLine s n v.duo.2)

theorem nodeLists_spec {s : Side} {n : ℕ} {v : Node}
    (h : GoodNode s n v) (hn : n ≠ 0) :
    IsCut 2 (Cut.raw (v.duo.1, nodeLine s n v.duo.2)) (nodeLists s n v) ∧
      ∀ t, Numbered s.opp (nodeLists s n v t) := by
  have H (t : Side) : (nodeLists s n v t).Of 2 half (walls (sideOf t))
      (Cut.raw (v.duo.1, nodeLine s n v.duo.2)) ∧ Numbered s.opp (nodeLists s n v t) := by
    apply cutList_spec
    cases s <;> cases t <;> first | exact h.old | exact h.trunk hn
  exact ⟨fun t => (H t).1, fun t => (H t).2⟩

theorem piece_some_iff {s t : Side} {v : Node} {c : Curve} {k : ℕ} :
    (v.piece s t c k).isSome ↔ ((cutList s t v.duo c).out k).isSome := by
  simp [Node.piece]

theorem piece_field {s t : Side} {v w : Node} {c : Curve} {k : ℕ}
    (h : v.piece s t c k = some w) :
    fieldAt (cutList s t v.duo c).out k = w.duo.1 := by
  unfold Node.piece at h
  cases he : (cutList s t v.duo c).out k with
  | none => simp [he] at h
  | some p =>
    have hw : w = ⟨p.1, (p.2, psiIn ((cutList s t v.duo c).piece k) v.duo.2),
        v.chart ∘ ((cutList s t v.duo c).piece k).F⟩ := by simpa [he] using h.symm
    rw [hw, fieldAt_eq he]

theorem chainLen_single {r : RawChain HField} {k : ℕ}
    (hk : (r k).isSome) (hu : ∀ j, (r j).isSome → j = k) (s : Side) :
    chainLen 2 s r = len 2 s (fieldAt r k) := by
  unfold chainLen
  rw [tsum_eq_single k]
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
    rw [hp, fieldAt_eq hp]
    rfl
  · intro j hj
    cases he : r j with
    | none => rfl
    | some p => exact (hj (hu j (by simp [he]))).elim

theorem cell_piece {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w) :
    ∃ k, v.piece s s.opp (nodeLine s σ.length v.duo.2) k = some w := by
  simp only [cell, hσ, ite_false, hb, Option.bind_some] at hc
  split_ifs at hc with h
  · exact ⟨Nat.find h, hc⟩

theorem cell_old_length {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v) : len 2 s w.duo.1 = len 2 s v.duo.1 := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  obtain ⟨k, hk⟩ := cell_piece hσ hb hc
  have hk' : ((nodeLists s σ.length v s).out k).isSome :=
    piece_some_iff.1 (by simp [hk])
  have hu : ∀ j, ((nodeLists s σ.length v s).out j).isSome → j = k := by
    intro j hj
    exact (hG.one hn).unique (piece_some_iff.2 hj) (by simp [hk])
  have hf := piece_field hk
  change fieldAt (nodeLists s σ.length v s).out k = w.duo.1 at hf
  have hs := (P291.Cut_totals_of _ _ hG.cut (nodeLists_spec hG hn).1).1 s
  rwa [chainLen_single hk' hu s, hf] at hs

theorem cell_inner_length {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v) :
    len 2 s.opp w.duo.1 = chainLen 2 s (nodeLists s σ.length v s.opp).out := by
  have hn : σ.length ≠ 0 := by simpa using hσ
  obtain ⟨k, hk⟩ := cell_piece hσ hb hc
  have hk' : ((nodeLists s σ.length v s).out k).isSome :=
    piece_some_iff.1 (by simp [hk])
  have hu : ∀ j, ((nodeLists s σ.length v s).out j).isSome → j = k := by
    intro j hj
    exact (hG.one hn).unique (piece_some_iff.2 hj) (by simp [hk])
  have hf := piece_field hk
  change fieldAt (nodeLists s σ.length v s).out k = w.duo.1 at hf
  have hs : chainLen 2 s.opp (nodeLists s σ.length v s).out =
      chainLen 2 s (nodeLists s σ.length v s.opp).out := by
    have H := (P291.Cut_totals_of _ _ hG.cut (nodeLists_spec hG hn).1).2
    cases s
    · exact H
    · exact H.symm
  rwa [chainLen_single hk' hu s.opp, hf] at hs

theorem nest_row_outer {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v)
    (hfin : ∀ k w, bead s x (k :: σ) = some w → len 2 s w.duo.1 < ⊤) :
    S42.outer ((nestLens s x).row σ) = chainLen 2 s (nodeLists s σ.length v s.opp).out := by
  unfold S42.outer chainLen
  apply tsum_congr
  intro k
  have he : bead s x (k :: σ) = v.piece s.opp s.opp (nodeLine s σ.length v.duo.2) k := by
    simp [bead, hb, hσ]
  cases hp : (nodeLists s σ.length v s.opp).out k with
  | none =>
    have he0 : bead s x (k :: σ) = none := by
      rw [he]
      change ((nodeLists s σ.length v s.opp).out k).map _ = none
      rw [hp]
      rfl
    simp [S42.Nest.row, nestLens, he0]
  | some p =>
    have hw : bead s x (k :: σ) = some
        ⟨p.1, (p.2, psiIn ((nodeLists s σ.length v s.opp).piece k) v.duo.2),
          v.chart ∘ ((nodeLists s σ.length v s.opp).piece k).F⟩ := by
      rw [he]
      change ((nodeLists s σ.length v s.opp).out k).map _ = _
      rw [hp]
      rfl
    have hf := hfin k _ hw
    simp only [S42.Nest.row, nestLens, List.cons_ne_nil, ↓reduceIte, hw,
      Option.map_some, Option.elim_some]
    exact ENNReal.ofReal_toReal hf.ne

theorem cell_lens_eq {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hσ : σ ≠ []) (hb : bead s x σ = some v) (hc : cell s x σ = some w)
    (hG : GoodNode s σ.length v)
    (hfin : ∀ k w, bead s x (k :: σ) = some w → len 2 s w.duo.1 < ⊤) :
    cellLens s (nestLens s x) σ = sideLens 2 w.duo.1 := by
  have ho := cell_old_length hσ hb hc hG
  have hi := cell_inner_length hσ hb hc hG
  rw [← nest_row_outer hσ hb hfin] at hi
  unfold cellLens
  simp only [nestLens, hσ, ite_false, hb, Option.map_some, Option.getD_some]
  change s.select ((len 2 s v.duo.1).toReal, (S42.outer ((nestLens s x).row σ)).toReal)
    ((S42.outer ((nestLens s x).row σ)).toReal, (len 2 s v.duo.1).toReal) = _
  rw [← ho, ← hi]
  cases s <;> rfl

end CriticalFK.P469

#print axioms CriticalFK.P469.cell_lens_eq
