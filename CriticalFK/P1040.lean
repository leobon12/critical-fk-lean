import CriticalFK.P990Plan

/-! P1040: a loop in a bead is in exactly one descendant disk (`P990.Gap2`).
Only `Cover` and `Place` are used: at the first node where two addresses differ the loop would be in two pieces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical

namespace CriticalFK.P1040
open ST3 (Occurrence occurrenceLoop)
open S44 (Duo Node bead cell)
open S49 (nodeLists)
open P609 (L)
open P611 (IsNext isNext_map)

/-- The closed region of a node. -/
abbrev Rg (v : Node) : Set Sph := closure (v.chart '' half)

theorem next_sub {s t : Side} {n k : ℕ} {v w : Node} (h : IsNext s n v t k w) : Rg w ⊆ Rg v := by
  have hp := P609.piece_facts h.1
  refine closure_mono ?_
  rw [h.2.2, image_comp, hp.1]
  exact image_mono hp.2.2

theorem bead_next {s : Side} {x : Duo} {k : ℕ} {σ : List ℕ} {w : Node} (hw : bead s x (k :: σ) = some w) :
    ∃ v, bead s x σ = some v ∧ IsNext s σ.length v (if σ = [] then s else s.opp) k w := by
  rw [S49.bead_cons] at hw
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 hw
  exact ⟨v, hv, isNext_map h⟩

theorem cell_next {s : Side} {x : Duo} {σ : List ℕ} {w : Node} (hw : cell s x σ = some w) :
    σ ≠ [] ∧ ∃ v k, bead s x σ = some v ∧ IsNext s σ.length v s k w := by
  obtain ⟨hσ, v, k, hv, h⟩ := P468.cell_entry hw
  refine ⟨hσ, v, k, hv, isNext_map ?_⟩
  have hl : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  rw [← h]
  unfold nodeLists; rw [ite_eq_right hl]; rfl

/-- The beads above a bead contain it. -/
theorem bead_above {s : Side} {x : Duo} (σ : List ℕ) : ∀ (τ : List ℕ) {w : Node}, bead s x (τ ++ σ) = some w →
    ∃ v, bead s x σ = some v ∧ Rg w ⊆ Rg v
  | [], w, hw => ⟨w, hw, Subset.rfl⟩
  | k :: τ, w, hw => by
    obtain ⟨u, hu, h⟩ := bead_next (σ := τ ++ σ) hw
    obtain ⟨v, hv, h'⟩ := bead_above σ τ hu
    exact ⟨v, hv, (next_sub h).trans h'⟩

/-- `Place` for one set `T` (the trace of one loop) at one sample. -/
def At (x : Duo) (T : Set Sph) : Prop := ∀ s σ v, bead s x σ = some v → T ⊆ Rg v →
  ∃! q : Side × ℕ, ((nodeLists s σ.length v q.1).out q.2).isSome ∧
    T ⊆ closure ((v.chart ∘ ((nodeLists s σ.length v q.1).piece q.2).F) '' half)

theorem same_piece {x : Duo} {T : Set Sph} (hP : At x T) {s t t' : Side} {σ : List ℕ} {k k' : ℕ} {v w w' : Node}
    (hv : bead s x σ = some v) (h : IsNext s σ.length v t k w) (h' : IsNext s σ.length v t' k' w')
    (hw : T ⊆ Rg w) (hw' : T ⊆ Rg w') : t = t' ∧ k = k' :=
  Prod.ext_iff.1 ((hP s σ v hv (hw.trans (next_sub h))).unique (y₁ := (t, k)) (y₂ := (t', k'))
    ⟨h.1, by rw [← h.2.2]; exact hw⟩ ⟨h'.1, by rw [← h'.2.2]; exact hw'⟩)

theorem opp_ne (s : Side) : s.opp ≠ s := by cases s <;> simp [Side.opp]

/-- **A disk which contains a set of the bead `σ` is below this bead.** -/
theorem below {x : Duo} {T : Set Sph} (hP : At x T) {s s' : Side} {σ' : List ℕ} {w : Node}
    (hw : cell s' x σ' = some w) (hT : T ⊆ Rg w) : ∀ (σ : List ℕ), σ ≠ [] → ∀ {v : Node}, bead s x σ = some v → T ⊆ Rg v →
      s = s' ∧ ∃ τ, σ' = τ ++ σ
  | [], h, _, _, _ => absurd rfl h
  | k :: σ, _, v, hv, hTv => by
    obtain ⟨hσ', b, j, hb, hj⟩ := cell_next hw
    have hTb : T ⊆ Rg b := hT.trans (next_sub hj)
    obtain ⟨u, hu, h⟩ := bead_next hv
    by_cases h0 : σ = []
    · subst h0
      obtain ⟨τ, k', rfl⟩ := (List.eq_nil_or_concat σ').resolve_left hσ'
      rw [List.concat_eq_append] at hb
      obtain ⟨c, hc, hbc⟩ := bead_above [k'] τ hb
      obtain ⟨u', hu', h'⟩ := bead_next hc
      obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
      simp only [ite_true, List.length_nil] at h h'
      have h2 : IsNext s 0 u s' k' c := by
        unfold IsNext at h' ⊢
        rwa [P609.lists_zero s s' u]
      obtain ⟨e1, e2⟩ := same_piece hP hu h h2 hTv (hTb.trans hbc)
      exact ⟨e1, τ, by rw [e2, List.concat_eq_append]⟩
    · obtain ⟨rfl, τ, rfl⟩ := below hP hw hT σ h0 hu (hTv.trans (next_sub h))
      refine ⟨rfl, ?_⟩
      rw [ite_eq_right h0] at h
      rcases List.eq_nil_or_concat τ with rfl | ⟨τ, k', rfl⟩
      · obtain rfl : u = b := Option.some.inj (hu.symm.trans hb)
        exact absurd (same_piece hP hu h hj hTv hT).1 (opp_ne s)
      · have e : τ.concat k' ++ σ = τ ++ (k' :: σ) := by simp
        rw [e] at hb ⊢
        obtain ⟨c, hc, hbc⟩ := bead_above (k' :: σ) τ hb
        obtain ⟨u', hu', h'⟩ := bead_next hc
        obtain rfl : u = u' := Option.some.inj (hu.symm.trans hu')
        rw [ite_eq_right h0] at h'
        exact ⟨τ, by rw [(same_piece hP hu h h' hTv (hTb.trans hbc)).2]⟩

/-- The descendant disks partition the loops of a bead. -/
theorem partition_of (hV : P609.Cover) (hP : P609.Place) : P990.DescendantPartition := by
  filter_upwards [hV, hP] with x hVx hPx
  intro s σ v hσ hv i hi
  have hA : At x (occurrenceLoop i).trace := fun s σ v hv hi => hPx s σ v hv i hi
  obtain ⟨s', σ', w, hw, hT⟩ := hVx i
  obtain ⟨rfl, τ, rfl⟩ := below hA hw hT σ hσ hv hi
  refine ⟨τ, ⟨w, hw, hT⟩, ?_⟩
  rintro τ' ⟨w', hw', hT'⟩
  obtain ⟨h1, b, j, hb, hj⟩ := cell_next hw
  obtain ⟨h1', b', j', hb', hj'⟩ := cell_next hw'
  obtain ⟨-, a, ha⟩ := below hA hw' hT' _ h1 hb (hT.trans (next_sub hj))
  obtain ⟨-, a', ha'⟩ := below hA hw hT _ h1' hb' (hT'.trans (next_sub hj'))
  have l := congrArg List.length ha
  have l' := congrArg List.length ha'
  simp only [List.length_append] at l l'
  obtain rfl : a = [] := List.length_eq_zero_iff.1 (by omega)
  exact List.append_cancel_right ha

theorem Gap2_of : P990.Gap2 := fun _ _ _ hV hP => partition_of hV hP

end CriticalFK.P1040
