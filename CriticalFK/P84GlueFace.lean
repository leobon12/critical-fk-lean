import CriticalFK.P84GlueCount

/-! Exact face counts of a ring gluing, and the resulting Euler identity. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv
namespace RingData
variable {R I : Type} [Finite R] [Finite I] (G : RingData R I)

theorem b_class (i j : I) : P73.cycleClass G.p (G.b i) = P73.cycleClass G.p (G.b j) := by
  refine (G.ind_fwd (Q := fun k => P73.cycleClass G.p (G.b k) = P73.cycleClass G.p (G.b j))
    ?_ (j := j) rfl i)
  intro k hk
  cases hw : G.w k
  · rw [G.b_false k hw, hk]
  · rw [(G.b_true k hw).2, P73.cycleClass_step, ← (G.b_true k hw).1, hk]

theorem r_class (i j : I) : P73.cycleClass G.p (G.r i) = P73.cycleClass G.p (G.r j) := by
  refine (G.ind_fwd (Q := fun k => P73.cycleClass G.p (G.r k) = P73.cycleClass G.p (G.r j))
    ?_ (j := j) rfl i)
  intro k hk
  cases hw : G.w k
  · rw [(G.r_false k hw).1, ← P73.cycleClass_step, (G.r_false k hw).2, hk]
  · rw [G.r_true k hw, hk]

theorem face_ge [hI : Nonempty I] : cyc G.p + Nat.card I ≤
    cyc G.nextP + one G.HasBlue + one G.HasRed := by
  obtain ⟨i₀⟩ := hI
  let u : G.Y → P73.CycleClass G.p ⊕ I := fun y => match y with
    | .inl x => if h : ∃ i, G.base i = x then .inr h.choose else .inl (P73.cycleClass G.p x)
    | .inr (i, _) => .inr i
  have hb : ∀ i, u (.inl (G.base i)) = .inr i := by
    intro i
    have H : ∃ j, G.base j = G.base i := ⟨i, rfl⟩
    exact (dite_eq_left H).trans (congrArg Sum.inr (G.inj H.choose_spec))
  have ho : ∀ x, (∀ i, G.base i ≠ x) → u (.inl x) = .inl (P73.cycleClass G.p x) :=
    fun x h => dite_eq_right (fun ⟨i, hi⟩ => h i hi)
  have hu : ∀ y, u (G.nextP y) = u y := by
    intro y
    change u (G.gNext y) = u y
    rcases y with x | ⟨i, c⟩
    · by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [G.gNext_base, hb]
      · have hx' : ∀ i, G.base i ≠ x := fun i hi => hx ⟨i, hi⟩
        rw [G.gNext_out x hx', ho x hx', ho _ (G.p_out x hx'), P73.cycleClass_step]
    · by_cases hc : c = G.w i
      · subst hc; rw [G.gNext_same]
      · have : c = !G.w i := by revert hc; cases c <;> cases G.w i <;> simp
        subst this
        rw [G.gNext_diff, hb]
  unfold cyc P73.cycleCount
  rw [← Nat.card_sum, ← Nat.card_sum, ← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Sum.elim (Sum.elim
    (Quot.lift u (fun x y h => sameCycle_inv G.nextP u hu
        ((P73.permGraph_reachable_iff _ _ _).mp h)))
    (fun _ => .inl (P73.cycleClass G.p (G.b i₀)))) (fun _ => .inl (P73.cycleClass G.p (G.r i₀))) :
    (P73.CycleClass G.nextP ⊕ {_u : Unit // G.HasBlue}) ⊕ {_u : Unit // G.HasRed} →
      P73.CycleClass G.p ⊕ I) ?_
  rintro (c | i)
  · obtain ⟨x, rfl⟩ := cycleClass_surj _ c
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      cases hw : G.w i
      · refine ⟨.inr ⟨(), i, hw⟩, congrArg Sum.inl ?_⟩
        rw [← (G.r_false i hw).1]
        exact G.r_class _ _
      · refine ⟨.inl (.inr ⟨(), i, hw⟩), congrArg Sum.inl ?_⟩
        rw [← (G.b_true i hw).1]
        exact G.b_class _ _
    · exact ⟨.inl (.inl (P73.cycleClass G.nextP (.inl x))), ho x (fun i hi => hx ⟨i, hi⟩)⟩
  · exact ⟨.inl (.inl (P73.cycleClass G.nextP (.inr (i, true)))), rfl⟩

theorem face_le : cyc G.nextP + one G.HasBlue + one G.HasRed ≤ cyc G.p + Nat.card I := by
  let c : G.Y → P73.CycleClass G.nextP := P73.cycleClass _
  have hc : ∀ y, c (G.gNext y) = c y := P73.cycleClass_step G.nextP
  let v : R → (P73.CycleClass G.nextP ⊕ {_u : Unit // G.HasBlue}) ⊕ {_u : Unit // G.HasRed} :=
    fun x => if h : ∃ i, G.base i = x ∧ G.w i = true then .inl (.inr ⟨(), h.choose, h.choose_spec.2⟩)
      else if h : ∃ i, G.base i = x ∧ G.w i = false then .inr ⟨(), h.choose, h.choose_spec.2⟩
      else .inl (.inl (c (.inl x)))
  have hT : ∀ i, (h : G.w i = true) → v (G.base i) = .inl (.inr ⟨(), i, h⟩) := by
    intro i h
    exact dite_eq_left (⟨i, rfl, h⟩ : ∃ j, G.base j = G.base i ∧ G.w j = true)
  have hF : ∀ i, (h : G.w i = false) → v (G.base i) = .inr ⟨(), i, h⟩ := by
    intro i h
    refine (dite_eq_right ?_).trans
      (dite_eq_left (⟨i, rfl, h⟩ : ∃ j, G.base j = G.base i ∧ G.w j = false))
    rintro ⟨j, hj, hw⟩
    rw [G.inj hj, h] at hw
    cases hw
  have hO : ∀ x, (∀ i, G.base i ≠ x) → v x = .inl (.inl (c (.inl x))) := by
    intro x h
    exact (dite_eq_right (fun ⟨i, hi, _⟩ => h i hi)).trans
      (dite_eq_right (fun ⟨i, hi, _⟩ => h i hi))
  have hv : ∀ x, v (G.p x) = v x := by
    intro x
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, hj, he⟩ := G.p_base i
      rw [he]
      cases hw : G.w i
      · rw [hF i hw, hF j (hj.trans hw)]
      · rw [hT i hw, hT j (hj.trans hw)]
    · have hx' : ∀ i, G.base i ≠ x := fun i hi => hx ⟨i, hi⟩
      rw [hO x hx', hO _ (G.p_out x hx')]
      have h := hc (.inl x)
      rw [G.gNext_out x hx'] at h
      rw [h]
  unfold cyc P73.cycleCount
  rw [← Nat.card_sum, ← Nat.card_sum, ← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Sum.elim
    (Quot.lift v (fun x y h => sameCycle_inv G.p v hv
        ((P73.permGraph_reachable_iff _ _ _).mp h)))
    (fun i => .inl (.inl (c (.inr (i, true))))) : P73.CycleClass G.p ⊕ I →
      (P73.CycleClass G.nextP ⊕ {_u : Unit // G.HasBlue}) ⊕ {_u : Unit // G.HasRed}) ?_
  have hring : ∀ i d, c (.inr (i, d)) = c (.inr (i, true)) := by
    intro i d
    have h := hc (.inr (i, G.w i))
    rw [G.gNext_same] at h
    cases hw : G.w i <;> rw [hw] at h <;> cases d
    · exact h.symm
    · rfl
    · exact h
    · rfl
  rintro ((e | ⟨u, i, h⟩) | ⟨u, i, h⟩)
  · obtain ⟨x | ⟨i, d⟩, rfl⟩ := cycleClass_surj _ e
    · by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        refine ⟨.inr i, congrArg (fun c => Sum.inl (Sum.inl c)) ?_⟩
        have h := hc (.inl (G.base i))
        rw [G.gNext_base, hring] at h
        exact h
      · exact ⟨.inl (P73.cycleClass G.p x), hO x (fun i hi => hx ⟨i, hi⟩)⟩
    · exact ⟨.inr i, congrArg (fun c => Sum.inl (Sum.inl c)) (hring i d).symm⟩
  · exact ⟨.inl (P73.cycleClass G.p (G.base i)), hT i h⟩
  · exact ⟨.inl (P73.cycleClass G.p (G.base i)), hF i h⟩

theorem face_count [Nonempty I] : cyc G.nextP + one G.HasBlue + one G.HasRed =
    cyc G.p + Nat.card I := le_antisymm G.face_le G.face_ge

/-- `V+F` of the glued map from `V+F` of its parts. -/
theorem euler_identity [Nonempty I] :
    cyc (rot G.flipP G.nextP) + cyc G.nextP + 2 * one G.HasBlue + 2 * one G.HasRed =
      cyc (rot G.a G.p) + cyc G.p + Nat.card I + 2 := by
  have h1 := G.vertex_count
  have h2 := G.face_count
  have h3 : one G.HasBlue + one (¬ G.HasBlue) = 1 := by
    by_cases h : G.HasBlue
    · rw [one_pos h, one_neg (not_not.mpr h)]
    · rw [one_neg h, one_pos h]
  have h4 : one G.HasRed + one (¬ G.HasRed) = 1 := by
    by_cases h : G.HasRed
    · rw [one_pos h, one_neg (not_not.mpr h)]
    · rw [one_neg h, one_pos h]
  omega

theorem card_Y : Nat.card G.Y = Nat.card R + 2 * Nat.card I := by
  change Nat.card (R ⊕ (I × Bool)) = _
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

end RingData
#print axioms RingData.euler_identity
end CriticalFK.P84
