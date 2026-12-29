import CriticalFK.P2115Tops
import CriticalFK.P2110Births
import CriticalFK.P1649Child

/-! P2115: every child with a name in both lists is cut off at one designated jump, the same in both sequences. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P872 P865 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {s s' : Bool × ℕ → ℕ}

theorem childStep_birth {x : PalmSample} {A : S12.Address} {s l : ℕ} (h : P1302.childStep x (P873.child A s) = some l) : birthStep x A s = l := by
  have key : ∀ d : Option (Bool × ℚ × ℕ), (d.bind fun q => if q.2.1 ≤ 0 then none else (mosaicJumpIndices x A (palmBlue x) q.2.1 q.1)[q.2.2]?) = some l →
      (match d with | some (f, κ, r) => ((mosaicJumpIndices x A (palmBlue x) κ f)[r]?).getD 0 | none => 0) = l := by
    rintro (_ | ⟨f, κ, r⟩) h
    · cases h
    · dsimp only [Option.bind_some] at h
      split_ifs at h
      simp only [h, Option.getD_some]
  refine key _ ?_
  by_cases hA : A = []
  · subst hA
    simpa only [P1302.childStep, P873.child, ite_true, List.dropLast_singleton, List.getLast?_singleton, Option.bind_eq_bind, Option.bind_some, Nat.add_sub_cancel] using h
  · simpa only [P1302.childStep, P873.child, hA, ite_false, List.dropLast_concat, List.getLast?_concat, Option.bind_eq_bind, Option.bind_some] using h

/-- Every name of the lists is a prefix of the address of a working piece. -/
theorem base0 (b : Bool) {i k : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A b).h)[i]? = some r) : Base0 (D.A b).h (D.nm b i k) := by
  have pre : ∀ {i' : ℕ} {r' : MosaicRequest}, (mosaicRequests (D.A b).h)[i']? = some r' → ¬ IsCentral r' → (∀ a, r' ≠ .fresh a) → ∀ k, Base0 (D.A b).h (r'.address.take k) := by
    intro i' r' h1 h2 h3 k
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rcases Nat.lt_or_ge k r'.address.length with h | h
      · by_cases h0 : r'.address.take (k + 1) = [0]
        · exact .inr (.inl h0)
        have up : ∀ j, k + 1 ≤ j → j ≤ r'.address.length → P865.Under (r'.address.take (k + 1)) (r'.address.take j) := by
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => exact fun _ => .refl
          | succ j hj ih' =>
            intro h4
            obtain ⟨s, hs⟩ := P2110.take_child h4 (fun e => by
              have := congrArg List.length e
              rw [List.length_take, min_eq_left h4] at this; simp at this; omega)
            exact (ih' (by omega)).tail ⟨s, hs⟩
        have := up r'.address.length h le_rfl
        rw [List.take_length] at this
        exact .inr (.inr ⟨i', r', h1, h2, h3, this⟩)
      · rw [List.take_of_length_le (by omega)]; exact .of h1 h2 h3
  rw [nm_eq hr]
  by_cases hc : IsCentral r
  · obtain ⟨t, u, rfl⟩ := hc
    exact .inl (by simp [MosaicRequest.address])
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨j, hv⟩ := ((D.E b).late.legal.at hr).exists
    obtain ⟨c, _, _, _, _, r', h1, h2, h3, _, h5⟩ := hv.2.2.2
    obtain ⟨i', h6⟩ := List.mem_iff_getElem?.1 h1
    rw [show (MosaicRequest.fresh a).address = r'.address from h2.symm]
    refine pre h6 (fun ⟨t, u, h⟩ => h5 t u h) (fun a' e => ?_) k
    · subst e; exact h3 (by rw [← h2]; rfl)
  · exact pre hr hc (fun a e => hf ⟨a, e⟩) k

/-- **Births.** Every child with a name in both lists is cut off at one designated jump of its mother. -/
theorem birth (hn : D.Cal n) (hs : D.Cal (kid n s)) : ∃ i, D.Jmp n i ∧ ∀ᶠ z in D.F, D.tick (.first i) z = birthStep (D.Z z).x (n z) (s z) := by
  obtain ⟨i, k, r, hr, hk, e⟩ := hs
  have e' : ∀ b j, P873.child (n (b,j)) (s (b,j)) = D.nm b i k := fun b j => congrFun e (b,j)
  obtain ⟨r', hr'⟩ := partner false true hr
  have hl := (same_kind false true hr hr').1
  have rr : ∀ b, ∃ r, (mosaicRequests (D.A b).h)[i]? = some r ∧ k ≤ r.address.length := fun b => by cases b; exacts [⟨r, hr, hk⟩, ⟨r', hr', hl ▸ hk⟩]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := by
    rcases k with _ | k
    · exact absurd ((e' false 0).trans (by rw [nm_eq hr]; rfl)) (root_ne _ _).1
    · exact ⟨k, rfl⟩
  -- the mother is the prefix
  have mo : ∀ b j, n (b,j) = D.nm b i k ∧ s (b,j) = s (b,0) := fun b j => by
    obtain ⟨u, hu, hk'⟩ := rr b
    have h1 := e' b j
    rw [nm_eq hu] at h1
    obtain ⟨c, hc⟩ := P2110.take_child (A := u.address) (n := k) hk' (h1 ▸ (root_ne _ _).2)
    have h2 := e' b 0
    rw [nm_eq hu] at h2
    rw [nm_eq hu]
    exact ⟨(kids_inj (h1.trans hc)).1, (kids_inj (h1.trans h2.symm)).2⟩
  obtain ⟨-, i', r₁, a1, a2, a3, a4, -⟩ := (D.E false).birth (n := n (false,0)) (s := s (false,0)) (.inl (by rw [e' false 0]; exact base0 false hr))
  have H : D.Jmp n i' := jmp_both hn (b := false) ⟨r₁, a1, a2, a3⟩
  refine ⟨i', H, ?_⟩
  have h0 : ∀ᶠ j in (D.U : Filter ℕ), D.tick (.first i') (false,j) = birthStep (D.Z (false,j)).x (n (false,j)) (s (false,j)) := by
    filter_upwards [D.ev.1 (jump_ev hn H) false, D.up a4.before] with j h1 h2
    rw [h1.2.1, (mo false j).2, (mo false j).1, ← (mo false 0).1]
    exact h2.1
  refine D.ev.2 fun b => ?_
  cases b
  · exact h0
  filter_upwards [h0, D.up D.clock] with j h1 C
  have hk0 : ((D.A false).stage j).addr i (k + 1) ≠ [0] := fun h => (root_ne _ _).2 ((e' false j).trans h)
  obtain ⟨t, t', b1, b2, b3⟩ := C.births i r k hr hk hk0
  have c1 : P1302.childStep ((D.A false).stage j).x (P873.child (n (false,j)) (s (false,j))) = some t := by rw [e']; exact b1
  have c2 : P1302.childStep ((D.A true).stage j).x (P873.child (n (true,j)) (s (true,j))) = some t' := by rw [e']; exact b2
  have d1 : ((D.A false).stage j).first i' = t := h1.trans (childStep_birth c1)
  obtain ⟨q1, q2, -⟩ := b3 i' r₁ a1 (moves_of a3).1 (a2.trans ((mo false 0).1.trans rfl))
  have d2 : ((D.A true).stage j).first i' = t' := le_antisymm (q2.1 d1.le) (q1.1 d1.ge)
  exact d2.trans (childStep_birth c2).symm

/-- The disk of the root [0] is not cut off below []. -/
theorem root_name {i : ℕ} {r : MosaicRequest} (b b' : Bool) (hr : (mosaicRequests (D.A b).h)[i]? = some r) (hk : 1 ≤ r.address.length) (h : D.nm b i 1 = [0]) : D.nm b' i 1 = [0] := by
  obtain ⟨r', hr'⟩ := partner b b' hr
  have hl := (same_kind b b' hr hr').1
  by_contra h1
  rw [nm_eq hr'] at h1
  obtain ⟨c, hc⟩ := P2110.take_child (A := r'.address) (n := 0) (by omega) h1
  rw [List.take_zero, zero_add] at hc
  obtain ⟨-, i', r₁, a1, a2, a3, a4, -⟩ := (D.E b').birth (n := []) (s := c) (.inl (by rw [← hc, ← nm_eq hr' 1]; exact base0 b' hr'))
  -- the designated jump cuts off the disk named (i,1), on the side b' and so on the side b
  obtain ⟨r₂, a5⟩ := partner b' b a1
  have k2 := same_kind b' b a1 a5
  have hj2 : r₂.isJump = true := k2.2.1.trans a3
  have e2 : r₂.address = [] := List.length_eq_zero_iff.1 (k2.1.trans (by rw [a2]; rfl))
  have h2 : ∀ᶠ j in atTop, P866.Born ((D.A b').stage j).code ((D.A b').stage j).x ((D.A b').stage j).P (D.A b').m i' (r'.address.take 1) := by
    filter_upwards [a4.born, a4, jump_side a1 a3] with j ⟨z, e, h3, h4, _⟩ ⟨⟨d, hd⟩, _⟩ h5
    obtain ⟨c₁, h6, h7⟩ := h3.2
    refine ⟨e, _, h5.2.2.2 z e (by rw [a2]; exact h3.1), by rw [hc]; exact h7, ?_⟩
    rw [P505.detachedCaller_disk]
  have hS := sit_ev (D.E b).late.typ
  have h3 : ∀ᶠ j in atTop, P866.Born ((D.A b).stage j).code ((D.A b).stage j).x ((D.A b).stage j).P (D.A b).m i' (r.address.take 1) := by
    cases b <;> cases b'
    · rw [nm_eq hr'] at *; cases hr.symm.trans hr'; exact h2
    · filter_upwards [h2, D.walk] with j h3 W using (W.born i' r₂ i r r' 1 a5 hj2 hr hr' hk).2 h3
    · filter_upwards [h2, D.walk] with j h3 W using (W.born i' r₁ i r' r 1 a1 a3 hr' hr (by omega)).1 h3
    · cases hr.symm.trans hr'; exact h2
  rw [← nm_eq hr, h] at h3
  have hn : D.Cal (D.name i 1) := by
    obtain ⟨u, hu⟩ := partner b false hr
    exact ⟨i, 1, u, hu, (same_kind b false hr hu).1 ▸ hk, rfl⟩
  obtain ⟨j, ⟨e, d, h4, h5, h6⟩, S, h7, ⟨z, y, e', q1, _, q2, q3, _⟩, q4⟩ := ((D.up h3).and ((D.up hS).and ((D.up (jump_side a5 hj2)).and ((D.up (P1647.jump_facts (D.E b).seen a5 rfl hj2)).and (D.ev.1 (rim_big hn 1) b))))).exists
  have h8 := h7.2.2.2 y e' q3
  cases h4.symm.trans h8
  rw [e2] at q1
  have h9 := q3.2
  rw [e2] at h9
  have h10 := (P872.child_at q1 h9).trans ((P872.at_sub _).trans (P872.st_sub q1 _))
  have h11 : Disjoint (nameDarts ((D.A b).stage j).x []) (nameDarts ((D.A b).stage j).x [0]) := roots_disjoint S
  rw [nameDarts_eq h5] at h11
  refine P874.key_ne_of_disjoint ?_ (h11.symm.mono_right h10) h6
  have h12 : (0 : ℤ) < rimLen ((D.A b).stage j).x [0] := by
    have : D.name i 1 (b,j) = [0] := h
    rw [this] at q4
    have q5 : 1 ≤ targetAt ((D.A b).stage j).x [0] ∧ 1 ≤ rimLen ((D.A b).stage j).x [0] - targetAt ((D.A b).stage j).x [0] := q4
    omega
  rw [rimLen, h5, Option.map_some, Option.getD_some, P656.boundary_length] at h12
  exact_mod_cast h12

end CriticalFK.P2115.Duo
