import CriticalFK.P2256Lone
import CriticalFK.P2256Lead

/-! P2256, part 14: the case split. `tip_mk`: `P2180.Tip` from what is known of the two lists separately. `tip_eats`: a working piece which reads the two prolonged sides of its caller; `tip_fresh`: a fresh terminal at the start. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P2180 (Con LongRun Lim sg Shape Tip)

theorem sd_two (s0 : F14.Side) : ∃ l < 2, sd l = s0 ∧ ∀ l' < 2, l' ≠ l → sd l' ≠ s0 := by
  cases s0
  · exact ⟨0, by omega, rfl, fun l' h1 h2 => by interval_cases l' <;> simp_all [sd]⟩
  · exact ⟨1, by omega, rfl, fun l' h1 h2 => by interval_cases l' <;> simp_all [sd]⟩

section lists
variable {P : ℕ → ℝ} {S : ℕ → List (ℕ × ℕ)} {T : ℕ → ℕ → List (ℕ × ℕ)} {σ : ℕ → Bool} {lead : ℕ → Prop}

/-- A list whose active slot is not continued on its own side: the side ℓ continues it; if the list itself is such a side it has the number 0 only; no long arc is near the active slot. -/
structure Loose (P : ℕ → ℝ) (S : ℕ → List (ℕ × ℕ)) (T : ℕ → ℕ → List (ℕ × ℕ)) (σ : ℕ → Bool) (lead : ℕ → Prop) (l : ℕ) : Prop where
  other : ∃ ℓ < 2, ℓ ≠ l ∧ lead ℓ ∧ Whole P S (T ℓ)
  zero : lead l → ∀ᶠ j in atTop, ∀ d b, Con (S j) (T l j) d b → b = 0
  away : ∀ d' d b : ℕ → ℕ, (∀ᶠ j in atTop, Con (S j) (T l j) (d' j) 0) → LongRun P S (T l) (σ l) d b →
    Lim P (fun j => (b j : ℤ) - sg (σ l) * ((d j : ℤ) - d' j)) 0 ∨ Lim P (fun j => (d j : ℤ) - d' j) 0 → False

theorem tip_mk (hP : Tendsto P atTop atTop) (sh : ∀ l < 2, Shape P S (T l) (σ l)) (act : (∃ ℓ < 2, lead ℓ) → ∀ l < 2, ∀ l' < 2, ∀ᶠ j in atTop, ∀ d, Con (S j) (T l j) d 0 → Con (S j) (T l' j) d 0)
    (H : ∀ l < 2, Whole P S (T l) ∨ Loose P S T σ lead l) : Tip P S T σ lead := by
  refine ⟨fun l hl d hd => ?_, fun ℓ hℓ hlead d b hr hb => ?_, fun l hl d' d b hd hr near => ?_⟩
  · rcases H l hl with W | L
    · exact .inl (W.long hP (sh l hl) (b := fun _ => 0) hd)
    · obtain ⟨ℓ, h1, h2, h3, W⟩ := L.other
      refine .inr ⟨ℓ, h1, h2, h3, W.long hP (sh ℓ h1) (b := fun _ => 0) ?_⟩
      filter_upwards [hd, act ⟨ℓ, h1, h3⟩ l hl ℓ h1] with j a b using b _ a
  · rcases H ℓ hℓ with W | L
    · obtain ⟨d', h1, h2⟩ := W.tip hP (sh ℓ hℓ) hr hb
      refine ⟨d', h1, fun l hl => ?_⟩
      filter_upwards [h2, act ⟨ℓ, hℓ, hlead⟩ ℓ hℓ l hl] with j a b using b _ a
    · exact (no_run hP hr (L.zero hlead)).elim
  · rcases H l hl with W | L
    · exact W.long hP (sh l hl) (b := fun _ => 0) hd
    · exact (L.away d' d b hd hr near).elim

theorem whole_none {T : ℕ → List (ℕ × ℕ)} (h : ∀ᶠ j in atTop, ∀ d b, ¬ Con (S j) (T j) d b) : Whole P S T :=
  ⟨1, .inl rfl, .none (by filter_upwards [h] with j hj b d ⟨d', b', h1, _⟩ using hj _ _ h1)⟩
end lists

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {T : ℕ → ℕ → List (ℕ × ℕ)} {σ : ℕ → Bool} {lead : ℕ → Prop}

/-- Which sides the active slot continues at the cut t. -/
inductive Heads (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (lead : ℕ → Prop) : MosaicTime → Prop
  | start : (∀ ℓ < 2, lead ℓ ↔ ℓ = 0) → Heads p ω h m n lead .start
  | mark (lo hi k) : (∀ ℓ < 2, lead ℓ) → Heads p ω h m n lead (.mark lo hi k)
  | jump (i k₀ : ℕ) (r : MosaicRequest) : (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → k₀ < 2 → (∀ ℓ < 2, lead ℓ ↔ ℓ = k₀) → Turn p ω h m n (sd k₀) i →
      (∀ᶠ j in atTop, ∀ s', s' ≠ sd k₀ → lw p ω h m n s' (.beforeJump i) (.beforeJump i) j = lw p ω h m n s' (.afterJump i) (.afterJump i) j) → Heads p ω h m n lead (.afterJump i)

theorem act_same {t : MosaicTime} {l l' : ℕ} (hl : Live p ω h m n t) (B : Eats p ω h m n (sd l) t (T l)) (B' : Eats p ω h m n (sd l') t (T l')) :
    ∀ᶠ j in atTop, ∀ d, Con (S j) (T l j) d 0 → Con (S j) (T l' j) d 0 := by
  obtain ⟨_, _, _, h1⟩ := B
  obtain ⟨_, _, _, h2⟩ := B'
  filter_upwards [hl, h1, h2] with j ⟨_, z, _, _, k⟩ k1 k2 d ⟨v, h3, h4⟩
  refine ⟨v, h3, (k2 z k v 0).2 (.inl ?_)⟩
  rcases (k1 z k v 0).1 h4 with h | ⟨h, -⟩
  · exact h
  · exact absurd h (lt_irrefl _)

/-- Nothing is seen. -/
theorem off_none {t : MosaicTime} {s : F14.Side} {T : ℕ → List (ℕ × ℕ)} (hl : Live p ω h m n t) (B : Eats p ω h m n s t T) (A : Apart p ω h m S n t) : ∀ᶠ j in atTop, ∀ d b, ¬ Con (S j) (T j) d b := by
  obtain ⟨_, _, _, h1⟩ := B
  filter_upwards [hl, h1, A] with j ⟨_, z, k2, k3, k⟩ k1 k4 d b ⟨v, h3, h4⟩
  refine k4 z k v (List.mem_map.2 ⟨_, h3, rfl⟩) ((mem_boundary (valid_state k2 k3 k)).2 ?_)
  rcases (k1 z k v b).1 h4 with ⟨-, h⟩ | ⟨-, -, ⟨-, h⟩ | ⟨q, -, h⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_, q, h⟩)

variable (E : Gem p ω h m)
include E

section passage
variable {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
include hi

theorem tally : Tally (made p ω h m n t u s0) (endSide p ω h m n u s0) := by
  filter_upwards [sweep_states E.gen.env hi] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ v d hv hd
  rw [made, newLabels_eq h3 h4] at hv
  have e : endSide p ω h m n u s0 j = w.frame.sideList s0 := by simp [endSide, h4]
  rw [e]
  rcases mem_sideLabels.1 (List.mem_filter.1 hv).1 with ⟨rfl, -⟩ | h
  · omega
  · exact h

/-- On the caller of the passage the labels lie on the side s0 only. -/
theorem made_side {t' : MosaicTime} (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n t' j) : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some z →
    ∀ s k d, Ext z.frame s (made p ω h m n t u s0 j) k d → s = s0 := by
  filter_upwards [sweep_states E.gen.env hi, hle, (own_sweep E hi s0).mine.anch.old] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 z' h8 s k d hd
  have k1 := ((ext_later h1 h2 h6 h4 h8 ((AtS.iff h4).1 h7) s k d).1 hd).1
  exact ((ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4) s k d).1 k1).1

/-- **A piece which reads the two prolonged sides of its caller.** -/
theorem tip_eats (hu : Late u) {t' : MosaicTime} (see : See p ω h m n u (endSide p ω h m n u s0) (made p ω h m n t u s0) n' t') (hl : Live p ω h m n' t') (ct : IsCut h n' t') (H : Heads p ω h m n' lead t')
    (B : ∀ l < 2, Eats p ω h m n' (sd l) t' (T l)) (sh : ∀ l < 2, Shape p.scale (made p ω h m n t u s0) (T l) (σ l)) : Tip p.scale (made p ω h m n t u s0) T σ lead := by
  have P := E.gen.scale
  have G := sweep_states E.gen.env hi
  have hm := List.mem_of_getElem? hi
  have cu : IsCut h n u := .sweep_last hm
  have hn' : Here p ω n' := live_here hl
  refine tip_mk P sh (fun _ l hl1 l' hl2 => act_same hl (B l hl1) (B l' hl2)) ?_
  have whole : ∀ l < 2, Tops p ω h m (made p ω h m n t u s0) n' (sd l) t' → Whole p.scale (made p ω h m n t u s0) (T l) := fun l h2 A => A.whole P hl (B l h2)
  cases see with
  | off A => exact fun l h2 => .inl (whole_none (off_none hl (B l h2) A))
  | here e1 e2 =>
    subst e1
    cases H with
    | start H =>
      obtain ⟨j, ⟨_, _, _, _, _, _, _, h1⟩, h2⟩ := (G.and e2).exists
      have : stp p ω h m n' .start j = 0 := rfl
      omega
    | jump i k₀ r hr ha hj h1 h3 J h4 => exact (end_not_after E hn' cu hu J.before J.after J.next e2).elim
    | mark lo hi' k H =>
      have A := tops_end E hi s0 hu (t' := .mark lo hi' k) trivial e2
      obtain ⟨l₀, h1, rfl, h3⟩ := sd_two s0
      intro l h2
      by_cases e : l = l₀
      · subst e; exact .inl (whole l h2 A)
      · have zero : ∀ᶠ j in atTop, ∀ d b, Con (made p ω h m n' t u (sd l₀) j) (T l j) d b → b = 0 := by
          filter_upwards [hl, (B l h2).ext (S := made p ω h m n' t u (sd l₀)), made_side E hi (sd l₀) (t' := .mark lo hi' k) (e2.mono fun j h => h.le)] with j ⟨_, z, _, _, k⟩ k1 k2 d b hd
          by_contra hb
          exact h3 l h2 e (k2 z k _ _ _ ((k1 z k d b hd).1 (Nat.pos_of_ne_zero hb)))
        exact .inr ⟨⟨l₀, h1, Ne.symm e, H _ h1, whole _ h1 A⟩, fun _ => zero, fun d' d b _ hr _ => no_run P hr zero⟩
  | later e1 e2 =>
    subst e1
    have O := own_sweep E hi s0
    cases H with
    | start H =>
      obtain ⟨j, h2⟩ := e2.exists
      exact absurd h2 (Nat.not_lt_zero _)
    | mark lo hi' k H => exact fun l h2 => .inl (whole l h2 (tops_mark E O ct hl trivial e2 (sd l)).1)
    | jump i k₀ r hr ha hj h1 h3 J h4 =>
      have hlb := jump_live E.gen.env hr ha hj
      have hnc : ¬ IsCentral (.sweep n' t u) := by rintro ⟨_, _, h⟩; cases h
      have ho : (∀ᶠ j in atTop, stp p ω h m n' u j < stp p ω h m n' (.beforeJump i) j) ∨ ∀ᶠ j in atTop, stp p ω h m n' u j = stp p ω h m n' (.beforeJump i) j := by
        have e3 : ∀ j, vl p ω h m n' (.last i0) j = stp p ω h m n' u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
        have e4 : ∀ᶠ j in atTop, vl p ω h m n' (.first i) j = stp p ω h m n' (.beforeJump i) j := by
          filter_upwards [jump_facts E.gen.env hr ha hj] with j ⟨_, _, _, _, _, _, _, _, _, k⟩
          rw [vl, P1514.val, firstAt_eq hr]; exact k
        have hN : Named (mosaicRequests h) n' := named_of_occurs (occurs_of hi hnc)
        rcases order (typ_of E.gen.env.set) hN (u := .last i0) (w := .first i) ⟨_, hi, rfl, .inl rfl⟩ ⟨r, hr, ha, .inr (.inl hj)⟩ with k | k | k
        · exact .inl (by filter_upwards [k, e4] with j a b; rwa [e3, b] at a)
        · exact .inr (by filter_upwards [k, e4] with j a b; rwa [e3, b] at a)
        · obtain ⟨j, a, b, c, d⟩ := (k.and (e4.and (e2.and J.next))).exists
          rw [e3, b] at a; omega
      have A := O.move E J.before hlb ho
      obtain ⟨A1, A2⟩ := tops_jump E A J hl h4
      intro l h2
      by_cases e : l = k₀
      · subst e; exact .inl (whole l h2 A1)
      · refine .inr ⟨⟨k₀, h1, Ne.symm e, (h3 _ h1).2 rfl, whole _ h1 A1⟩, fun h => (e ((h3 _ h2).1 h)).elim, fun d' d b hd hr _ => ?_⟩
        obtain ⟨e', f', hs⟩ := run_step P (B l h2) hr
        have m1 := made_side E hi s0 (t' := .beforeJump i) (ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le)
        have m2 := made_side E hi s0 (t' := .afterJump i) (e2.mono fun _ h => h.le)
        obtain ⟨j, k1, k2, k3, ⟨_, z, _, _, k4⟩, ⟨_, y, _, _, k5⟩, k6, k7, k8⟩ := (hd.and (hs.and (((B l h2).ext (S := made p ω h m n' t u s0)).and (hl.and (hlb.and (A2.and (m1.and m2))))))).exists
        have q1 := k8 z k4 _ _ _ (k2 z k4).2.2.2.1
        obtain ⟨e0, q2, q3⟩ := (k3 z k4 _ _ k1).2 rfl
        have q4 := k6 y z k5 k4 (List.mem_map.2 ⟨_, q3, rfl⟩)
        have q5 : sd k₀ = s0 := k7 y k5 _ ((z.frame.sideList (sd k₀)).length + 1) e0 (.inr (by rw [add_sub_cancel_right, rel_nat]; exact ⟨_, q4, _, rfl, q3⟩))
        exact e (sd_inj h2 h1 (q1.trans q5.symm))
  | below R =>
    have O := R.anch E
    cases H with
    | start H =>
      have W0 := whole 0 (by omega) (tops_start_left E R)
      intro l h2
      interval_cases l
      · exact .inl W0
      · by_cases h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n' = 0
        · refine .inr ⟨⟨0, by omega, by omega, (H 0 (by omega)).2 rfl, W0⟩, fun h => absurd ((H 1 h2).1 h) (by omega), fun d' d b hd hr near => ?_⟩
          exact lone_start E R (tally E hi s0) h0 (B 1 h2) hd hr near
        · exact .inl (whole 1 h2 (tops_start_right E R h0))
    | mark lo hi' k H => exact fun l h2 => .inl (whole l h2 (tops_mark E O ct hl trivial (mark_pos E ct) (sd l)).1)
    | jump i k₀ r hr ha hj h1 h3 J h4 =>
      have hlb := jump_live E.gen.env hr ha hj
      have A := O.move E J.before hlb (.inl (before_pos E hn' J.before))
      obtain ⟨A1, A2⟩ := tops_jump E A J hl h4
      intro l h2
      by_cases e : l = k₀
      · subst e; exact .inl (whole l h2 A1)
      · refine .inr ⟨⟨k₀, h1, Ne.symm e, (h3 _ h1).2 rfl, whole _ h1 A1⟩, fun h => (e ((h3 _ h2).1 h)).elim, fun d' d b hd hr near => ?_⟩
        exact lone_jump E R (tally E hi s0) J hl hlb (fun h => e (sd_inj h2 h1 h)) A2 (B l h2) hd hr near

/-- **A fresh terminal at the start.** -/
theorem tip_fresh (see : See p ω h m n u (endSide p ω h m n u s0) (made p ω h m n t u s0) n' .start) (hl : Live p ω h m n' .start) (H : ∀ ℓ < 2, ¬ lead ℓ)
    (h0 : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n' = some c → T 0 j = c.disk.boundary.zipIdx) (h1 : ∀ᶠ j in atTop, T 1 j = [])
    (sh : ∀ l < 2, Shape p.scale (made p ω h m n t u s0) (T l) (σ l)) : Tip p.scale (made p ω h m n t u s0) T σ lead := by
  refine tip_mk E.gen.scale sh (fun ⟨ℓ, a, b⟩ => (H ℓ a b).elim) fun l h2 => .inl ?_
  interval_cases l
  · cases see with
    | off A =>
      refine whole_none ?_
      filter_upwards [A, hl, h0] with j k1 ⟨c, z, k2, k3, k4⟩ k5 d b ⟨v, q1, q2⟩
      rw [k5 c k2] at q2
      obtain ⟨z', R, hd⟩ := rim_of k2 k3
      cases k4.symm.trans R.state
      exact k1 z k4 v (List.mem_map.2 ⟨_, q1, rfl⟩) (by rw [hd]; exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 q2))
    | here e1 e2 =>
      subst e1
      obtain ⟨j, ⟨_, _, _, _, _, _, _, k1⟩, k2⟩ := ((sweep_states E.gen.env hi).and e2).exists
      have : stp p ω h m n' .start j = 0 := rfl
      omega
    | later e1 e2 =>
      obtain ⟨j, k2⟩ := e2.exists
      exact absurd k2 (Nat.not_lt_zero _)
    | below R => exact rim_whole R h0
  · exact whole_none (h1.mono fun j hj d b ⟨v, _, q⟩ => by rw [hj] at q; cases q)
end passage

end CriticalFK.P2256
