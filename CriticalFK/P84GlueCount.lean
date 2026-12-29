import CriticalFK.P84Glue

/-! Exact vertex and face counts of a ring gluing. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv

/-- One when a proposition holds. -/
abbrev one (P : Prop) : ℕ := Nat.card {_u : Unit // P}
theorem one_pos {P : Prop} (h : P) : one P = 1 := by
  have : Unique {_u : Unit // P} := ⟨⟨⟨(), h⟩⟩, fun _ => rfl⟩
  exact Nat.card_unique
theorem one_neg {P : Prop} (h : ¬ P) : one P = 0 := by
  have : IsEmpty {_u : Unit // P} := ⟨fun x => h x.2⟩
  exact Nat.card_of_isEmpty

namespace RingData
variable {R I : Type} [Finite R] [Finite I] (G : RingData R I)

abbrev HasBlue : Prop := ∃ i, G.w i = true
abbrev HasRed : Prop := ∃ i, G.w i = false

abbrev cR : R → P73.CycleClass (rot G.a G.p) := P73.cycleClass _
abbrev cG : G.Y → P73.CycleClass (rot G.flipP G.nextP) := P73.cycleClass _

theorem cG_step (y : G.Y) : G.cG (G.gFlip y) = G.cG (G.gNext y) := rot_class G.flipP G.nextP y
omit [Finite I] in
theorem cR_step (x : R) : G.cR (G.a x) = G.cR (G.p x) := rot_class G.a G.p x

theorem blue_vertex (i : I) (hb : G.HasBlue) :
    G.cG (.inr (G.s⁻¹ i, true)) = G.cG (.inl (G.b i)) := by
  obtain ⟨j, hj⟩ := hb
  have hstep : ∀ i, G.cG (.inr (G.s⁻¹ i, true)) = G.cG (G.gNext (.inr (i, false))) :=
    fun i => G.cG_step (.inr (i, false))
  have h1 : ∀ i, G.w i = true → G.cG (.inr (G.s⁻¹ i, true)) = G.cG (.inl (G.b i)) := by
    intro i hi
    have h := G.gNext_diff i
    rw [hi] at h
    rw [hstep, (G.b_true i hi).1]
    exact congrArg G.cG h
  refine G.ind_bwd (Q := fun i => G.cG (.inr (G.s⁻¹ i, true)) = G.cG (.inl (G.b i))) ?_ (h1 j hj) i
  intro i hi
  cases hw : G.w i
  · have h := G.gNext_same i
    rw [hw] at h
    rw [hstep, ← G.b_false i hw, ← hi, show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i]
    exact congrArg G.cG h
  · exact h1 i hw

theorem red_vertex (i : I) (hb : G.HasRed) :
    G.cG (.inr (i, false)) = G.cG (.inl (G.r i)) := by
  obtain ⟨j, hj⟩ := hb
  have hstep : ∀ i, G.cG (.inr (G.s i, false)) = G.cG (G.gNext (.inr (i, true))) :=
    fun i => G.cG_step (.inr (i, true))
  have h1 : ∀ i, G.w i = false → G.cG (.inr (G.s i, false)) = G.cG (.inl (G.r (G.s i))) := by
    intro i hi
    have h := G.gNext_diff i
    rw [hi] at h
    rw [hstep, (G.r_false i hi).1]
    exact congrArg G.cG h
  refine G.ind_fwd (Q := fun i => G.cG (.inr (i, false)) = G.cG (.inl (G.r i))) ?_ (h1 j hj) i
  intro i hi
  cases hw : G.w i
  · exact h1 i hw
  · have h := G.gNext_same i
    rw [hw] at h
    rw [hstep, G.r_true i hw, ← hi]
    exact congrArg G.cG h

theorem vertex_ge [Nonempty I] : cyc (rot G.a G.p) + one (¬ G.HasBlue) + one (¬ G.HasRed) ≤
    cyc (rot G.flipP G.nextP) := by
  let v : G.Y → (P73.CycleClass (rot G.a G.p) ⊕ {_u : Unit // ¬ G.HasBlue}) ⊕
      {_u : Unit // ¬ G.HasRed} := fun y => match y with
    | .inl x => .inl (.inl (G.cR x))
    | .inr (i, true) => if h : G.HasBlue then .inl (.inl (G.cR (G.b (G.s i))))
        else .inl (.inr ⟨(), h⟩)
    | .inr (i, false) => if h : G.HasRed then .inl (.inl (G.cR (G.r i))) else .inr ⟨(), h⟩
  have hT : ∀ i, G.HasBlue → v (.inr (i, true)) = .inl (.inl (G.cR (G.b (G.s i)))) :=
    fun i h => dite_eq_left h
  have hF : ∀ i, G.HasRed → v (.inr (i, false)) = .inl (.inl (G.cR (G.r i))) :=
    fun i h => dite_eq_left h
  have hT' : ∀ i, (h : ¬ G.HasBlue) → v (.inr (i, true)) = .inl (.inr ⟨(), h⟩) :=
    fun i h => dite_eq_right h
  have hF' : ∀ i, (h : ¬ G.HasRed) → v (.inr (i, false)) = .inr ⟨(), h⟩ :=
    fun i h => dite_eq_right h
  have hv : ∀ y, v (G.gFlip y) = v (G.gNext y) := by
    rintro (x | ⟨i, _ | _⟩)
    · by_cases hx : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := hx
        rw [G.gNext_base]
        change (Sum.inl (Sum.inl (G.cR (G.a (G.base i)))) : (_ ⊕ _) ⊕ _) = _
        rw [G.cR_step]
        cases hw : G.w i
        · rw [hF i ⟨i, hw⟩, (G.r_false i hw).2]
        · rw [hT i ⟨i, hw⟩, (G.b_true i hw).2]
      · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
        exact congrArg (fun c => Sum.inl (Sum.inl c)) (G.cR_step x)
    · change v (.inr (G.s⁻¹ i, true)) = _
      cases hw : G.w i
      · have h := G.gNext_same i
        rw [hw] at h
        rw [h]
        change _ = v (.inr (i, true))
        by_cases hb : G.HasBlue
        · rw [hT _ hb, hT _ hb, G.s_inv, G.b_false i hw]
        · rw [hT' _ hb, hT' _ hb]
      · have h := G.gNext_diff i
        rw [hw] at h
        change _ = v (G.gNext (.inr (i, !true)))
        rw [h, hT _ ⟨i, hw⟩, G.s_inv, (G.b_true i hw).1]
    · change v (.inr (G.s i, false)) = _
      cases hw : G.w i
      · have h := G.gNext_diff i
        rw [hw] at h
        change _ = v (G.gNext (.inr (i, !false)))
        rw [h, hF _ ⟨i, hw⟩, (G.r_false i hw).1]
      · have h := G.gNext_same i
        rw [hw] at h
        rw [h]
        change _ = v (.inr (i, false))
        by_cases hb : G.HasRed
        · rw [hF _ hb, hF _ hb, G.r_true i hw]
        · rw [hF' _ hb, hF' _ hb]
  have h := cyc_ge (rot G.flipP G.nextP) v ((rot_inv_iff _ _ v).mpr hv) (by
    obtain ⟨i⟩ := ‹Nonempty I›
    rintro ((c | ⟨u, h⟩) | ⟨u, h⟩)
    · obtain ⟨x, rfl⟩ := cycleClass_surj _ c
      exact ⟨.inl x, rfl⟩
    · exact ⟨.inr (i, true), hT' i h⟩
    · exact ⟨.inr (i, false), hF' i h⟩)
  rwa [Nat.card_sum, Nat.card_sum] at h

theorem vertex_le [hI : Nonempty I] : cyc (rot G.flipP G.nextP) ≤
    cyc (rot G.a G.p) + one (¬ G.HasBlue) + one (¬ G.HasRed) := by
  obtain ⟨i₀⟩ := hI
  have hv : ∀ x, G.cG (.inl (G.a x)) = G.cG (.inl (G.p x)) := by
    intro x
    have h := G.cG_step (.inl x)
    change G.cG (.inl (G.a x)) = _ at h
    rw [h]
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [G.gNext_base]
      cases hw : G.w i
      · rw [G.red_vertex i ⟨i, hw⟩, (G.r_false i hw).2]
      · have h2 := G.blue_vertex (G.s i) ⟨i, hw⟩
        rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i, (G.b_true i hw).2] at h2
        exact h2
    · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
  have hrc : ∀ c, ∃ x, G.cG x = c := cycleClass_surj _
  unfold cyc P73.cycleCount
  rw [← Nat.card_sum, ← Nat.card_sum]
  refine Nat.card_le_card_of_surjective (Sum.elim (Sum.elim
    (Quot.lift (fun x => G.cG (.inl x)) (fun x y h =>
      sameCycle_inv (rot G.a G.p) (fun x => G.cG (.inl x)) ((rot_inv_iff G.a G.p (fun x => G.cG (.inl x))).mpr hv)
        ((P73.permGraph_reachable_iff _ _ _).mp h)))
    (fun _ => G.cG (.inr (i₀, true)))) (fun _ => G.cG (.inr (i₀, false))) :
    (P73.CycleClass (rot G.a G.p) ⊕ {_u : Unit // ¬ G.HasBlue}) ⊕ {_u : Unit // ¬ G.HasRed} →
      P73.CycleClass (rot G.flipP G.nextP)) ?_
  intro c
  obtain ⟨x | ⟨i, _ | _⟩, rfl⟩ := hrc c
  · exact ⟨.inl (.inl (G.cR x)), rfl⟩
  · by_cases hb : G.HasRed
    · exact ⟨.inl (.inl (G.cR (G.r i))), (G.red_vertex i hb).symm⟩
    · refine ⟨.inr ⟨(), hb⟩, ?_⟩
      change G.cG (.inr (i₀, false)) = G.cG (.inr (i, false))
      refine (G.ind_fwd (Q := fun i => G.cG (.inr (i, false)) = G.cG (.inr (i₀, false)))
        ?_ (j := i₀) rfl i).symm
      intro i hi
      have hw : G.w i = true := by
        cases hw : G.w i
        · exact (hb ⟨i, hw⟩).elim
        · rfl
      have h := G.gNext_same i
      rw [hw] at h
      rw [← hi]
      exact (G.cG_step (.inr (i, true))).trans (congrArg G.cG h)
  · by_cases hb : G.HasBlue
    · refine ⟨.inl (.inl (G.cR (G.b (G.s i)))), ?_⟩
      have h := G.blue_vertex (G.s i) hb
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i] at h
      exact h.symm
    · refine ⟨.inl (.inr ⟨(), hb⟩), ?_⟩
      change G.cG (.inr (i₀, true)) = G.cG (.inr (i, true))
      refine (G.ind_bwd (Q := fun i => G.cG (.inr (i, true)) = G.cG (.inr (i₀, true)))
        ?_ (j := i₀) rfl i).symm
      intro i hi
      have hw : G.w (G.s i) = false := by
        cases hw : G.w (G.s i)
        · rfl
        · exact (hb ⟨_, hw⟩).elim
      have h := G.gNext_same (G.s i)
      rw [hw] at h
      have h2 := G.cG_step (.inr (G.s i, false))
      change G.cG (.inr (G.s⁻¹ (G.s i), true)) = _ at h2
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i, h] at h2
      exact h2.trans hi

theorem vertex_count [Nonempty I] : cyc (rot G.flipP G.nextP) =
    cyc (rot G.a G.p) + one (¬ G.HasBlue) + one (¬ G.HasRed) :=
  le_antisymm G.vertex_le G.vertex_ge

end RingData
#print axioms RingData.vertex_count
end CriticalFK.P84
