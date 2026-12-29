import CriticalFK.P1649Child
import CriticalFK.P1649Basic
import CriticalFK.P1514Defs
import CriticalFK.P1649Mark

/-! P1649: what is used of a sequence of late stages (`Ctx`), and heights whose order settles (`Hgt`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

variable (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks)

/-- The step of a cut at the stage `j`. -/
abbrev stp (n : S12.Address) (t : MosaicTime) (j : ℕ) : ℕ := requestStep (X j) (P j) (mosaicRequests h) m n t

/-- What is used of the stages: the names `N`, the order of the cuts, the sharp places, and which active slots are old. -/
structure Ctx (N : Set S12.Address) : Prop where
  alive : ∀ n ∈ N, ∀ᶠ j in atTop, Alive (X j) n
  cut : ∀ n ∈ N, ∀ t, IsCut h n t → ∀ᶠ j in atTop, stp X P h m n t j ≤ (mosaicTrace (X j) n).length
  order : ∀ n ∈ N, ∀ t u, IsCut h n t → IsCut h n u → Settles fun j => stp X P h m n t j < stp X P h m n u j
  sharp : ∀ n s y y', Mark X P h m n s y → Mark X P h m n s y' → Sharp fun j => y j - y' j
  large : ∀ n ∈ N, ∀ t u, IsCut h n t → IsCut h n u → (∀ᶠ j in atTop, stp X P h m n t j ≤ stp X P h m n u j) → ∀ s,
    Tendsto (lowAt X P h m n t u s) atTop atTop
  tops : ∀ n ∈ N, ∀ t u, IsCut h n t → IsCut h n u → (∀ᶠ j in atTop, stp X P h m n t j < stp X P h m n u j) → ∀ s, Settles fun j =>
    ∃ v, IsA (X j) n (stp X P h m n u j) v ∧ On (X j) n (stp X P h m n t j) s (sideLen (X j) n (stp X P h m n u j) s) v
  tgt : ∀ n ∈ N, Tendsto (fun j => targetAt (X j) n) atTop atTop ∧ Tendsto (fun j => rimLen (X j) n - targetAt (X j) n) atTop atTop
  parent : ∀ n ∈ N, n = [] ∨ n = [0] ∨ ∃ b ∈ N, ∃ s, n = child b s
  births : ∀ n ∈ N, ∀ s, child n s ∈ N →
    (∀ᶠ j in atTop, ∃ e σ r, (mosaicTrace (X j) n)[birthStep (X j) n s]? = some e ∧ e.step = .face σ r) ∨
    ∃ i σ, IsCut h n (.beforeJump i) ∧ IsCut h n (.afterJump i) ∧ ∀ᶠ j in atTop,
      stp X P h m n (.beforeJump i) j = birthStep (X j) n s ∧ stp X P h m n (.afterJump i) j = birthStep (X j) n s + 1 ∧
      ∃ z e k, BornAt (X j) (P j) h m n (child n s) i z e ∧ e.step = .bridge σ k
  sib : ∀ n ∈ N, ∀ s s', child n s ∈ N → child n s' ∈ N → s ≠ s' →
    (∀ᶠ j in atTop, birthStep (X j) n s < birthStep (X j) n s') ∨ ∀ᶠ j in atTop, birthStep (X j) n s' < birthStep (X j) n s
  src : ∀ n ∈ N, (∀ᶠ j in atTop, sourceAt (X j) n = 0) ∨ Tendsto (fun j => sourceAt (X j) n) atTop atTop
  roots : ∀ᶠ j in atTop, Disjoint (nameDarts (X j) []) (nameDarts (X j) [0])

theorem sharp_settles {y : ℕ → ℤ} (hy : Sharp y) (c : ℤ) : Settles fun j => y j < c := by
  rcases hy with ⟨t, h⟩ | h | h
  · by_cases ht : t < c
    · exact .inl (h.mono fun j e => by rw [e]; exact ht)
    · exact .inr (h.mono fun j e => by dsimp only; rw [e]; exact ht)
  · exact .inr ((h.eventually_ge_atTop c).mono fun j e => not_lt.2 e)
  · exact .inl (h.eventually_lt_atBot c)

/-- Heights on the side `s` of the caller `n` whose order settles: constants, and marked heights which go to infinity. -/
def Hgt (n : S12.Address) (s : F14.Side) (y : ℕ → ℤ) : Prop :=
  Fixed y ∨ (Tendsto y atTop atTop ∧ ∃ y0 c, Mark X P h m n (some s) y0 ∧ ∀ᶠ j in atTop, y j = y0 j + c)

variable {X P h m} {N : Set S12.Address} {n : S12.Address} {s : F14.Side} {y y' : ℕ → ℤ} {t u : MosaicTime}

theorem Hgt.congr (H : Hgt X P h m n s y) (e : ∀ᶠ j in atTop, y' j = y j) : Hgt X P h m n s y' := by
  rcases H with ⟨a, H⟩ | ⟨H, y0, c, H0, H1⟩
  · exact .inl ⟨a, (H.and e).mono fun j h => h.2.trans h.1⟩
  · exact .inr ⟨H.congr' (e.mono fun _ h => h.symm), y0, c, H0, (H1.and e).mono fun j h => h.2.trans h.1⟩

theorem Hgt.const (c : ℤ) : Hgt X P h m n s fun _ => c := .inl ⟨c, .of_forall fun _ => rfl⟩

theorem Hgt.add (H : Hgt X P h m n s y) (c : ℤ) : Hgt X P h m n s fun j => y j + c := by
  rcases H with ⟨a, H⟩ | ⟨H, y0, c', H0, H1⟩
  · exact .inl ⟨a + c, H.mono fun j h => by simp only [h]⟩
  · exact .inr ⟨tendsto_atTop_add_const_right _ c H, y0, c' + c, H0, H1.mono fun j h => by simp only [h, add_assoc]⟩

/-- **The order of two heights settles.** -/
theorem Hgt.lt (C : Ctx X P h m N) (H : Hgt X P h m n s y) (H' : Hgt X P h m n s y') : Settles fun j => y j < y' j := by
  rcases H with ⟨a, H⟩ | ⟨H, y0, c, H0, H1⟩ <;> rcases H' with ⟨a', H'⟩ | ⟨H', y0', c', H0', H1'⟩
  · exact (Settles.const (a < a')).congr ((H.and H').mono fun j h => by rw [h.1, h.2])
  · exact .inl ((H.and (H'.eventually_gt_atTop a)).mono fun j h => by rw [h.1]; exact h.2)
  · exact .inr ((H'.and (H.eventually_ge_atTop a')).mono fun j h => by dsimp only; rw [h.1]; exact not_lt.2 h.2)
  · refine (sharp_settles (C.sharp _ _ _ _ H0 H0') (c' - c)).congr ((H1.and H1').mono fun j h => ?_)
    rw [h.1, h.2]; constructor <;> intro <;> omega

theorem Hgt.le (C : Ctx X P h m N) (H : Hgt X P h m n s y) (H' : Hgt X P h m n s y') : Settles fun j => y j ≤ y' j :=
  (H'.lt C H).not.congr (.of_forall fun _ => not_lt.symm)

theorem Hgt.eq (C : Ctx X P h m N) (H : Hgt X P h m n s y) (H' : Hgt X P h m n s y') : Settles fun j => y j = y' j :=
  ((H.le C H').and (H'.le C H)).congr (.of_forall fun _ => le_antisymm_iff)

theorem Ctx.low (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (hu : IsCut h n u)
    (hl : ∀ᶠ j in atTop, stp X P h m n t j ≤ stp X P h m n u j) (s : F14.Side) :
    Hgt X P h m n s fun j => (P965.low (X j) n (stp X P h m n t j) (stp X P h m n u j) s : ℤ) :=
  .inr ⟨C.large n hn t u ht hu hl s, _, 0, .low ht hu, .of_forall fun _ => (add_zero _).symm⟩

theorem Ctx.side (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (s : F14.Side) :
    Hgt X P h m n s fun j => (sideLen (X j) n (stp X P h m n t j) s : ℤ) :=
  (C.low hn ht ht (.of_forall fun _ => le_rfl) s).congr (.of_forall fun j => by rw [P965.low_self])

theorem Ctx.state (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) :
    ∀ᶠ j in atTop, Alive (X j) n ∧ ∃ z, mosaicState (X j) n (stp X P h m n t j) = some z :=
  ((C.alive n hn).and (C.cut n hn t ht)).mono fun _ h => ⟨h.1, state_some h.1 h.2⟩

/-- Two cuts are in one of three orders. -/
theorem Ctx.cases (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (hu : IsCut h n u) :
    (∀ᶠ j in atTop, stp X P h m n t j < stp X P h m n u j) ∨ (∀ᶠ j in atTop, stp X P h m n t j = stp X P h m n u j) ∨
      ∀ᶠ j in atTop, stp X P h m n u j < stp X P h m n t j := by
  rcases C.order n hn t u ht hu with h1 | h1
  · exact .inl h1
  rcases C.order n hn u t hu ht with h2 | h2
  · exact .inr (.inr h2)
  · exact .inr (.inl ((h1.and h2).mono fun j h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)))

/-! Labels with a marked place. -/

variable (X P h m)

/-- The label `v j` is off the boundary, or in one of three marked places, at the cut `t` of the caller `n`. -/
def Home (n : S12.Address) (t : MosaicTime) (v : ℕ → ℕ) : Prop :=
  (∀ᶠ j in atTop, ¬ Bd (X j) n (stp X P h m n t j) (v j)) ∨ (∀ᶠ j in atTop, IsA (X j) n (stp X P h m n t j) (v j)) ∨
  (∀ᶠ j in atTop, IsT (X j) n (stp X P h m n t j) (v j)) ∨
  ∃ s y, Hgt X P h m n s y ∧ ∀ᶠ j in atTop, ∃ g : ℕ, (g : ℤ) = y j ∧ On (X j) n (stp X P h m n t j) s g (v j)

variable {X P h m} {v v' : ℕ → ℕ}

/-- **From one cut to all cuts of the caller.** -/
theorem Home.move (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (hu : IsCut h n u) (H : Home X P h m n t v)
    (hb : ∀ᶠ j in atTop, Bd (X j) n (stp X P h m n t j) (v j)) : Home X P h m n u v := by
  have st := C.state hn ht
  have su := C.state hn hu
  rcases C.cases hn ht hu with o | o | o
  · -- a later cut
    have o' := o.mono fun _ h => h.le
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · obtain ⟨j, h1, h2⟩ := (H.and hb).exists; exact absurd h2 h1
    · exact .inl ((H.and (o.and st)).mono fun j ⟨h1, h2, h3⟩ => h1.gone h3.1 h2)
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h2.2 h3.2).1 h1)))
    · have hl := C.low hn ht hu o' s
      rcases H.lt C hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, H, ?_⟩))
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, h3.new h6.1 h5 h7.2 (by omega)⟩
      · have key : Settles fun j => IsA (X j) n (stp X P h m n u j) (v j) := by
          refine ((C.tops n hn t u ht hu o s).and (H.eq C (C.side hn hu s))).congr ?_
          filter_upwards [H1, o, st, su] with j ⟨g, h2, h3⟩ h5 h6 h7
          constructor
          · intro h8
            obtain ⟨h9, h10⟩ := (h3.later h6.1 h5 h7.2).2 h8
            exact ⟨⟨v j, h8, h9 ▸ h3⟩, by rw [← h2, h9]⟩
          · rintro ⟨⟨w, h8, h9⟩, h10⟩
            have : g = sideLen (X j) n (stp X P h m n u j) s := by omega
            rw [← this] at h9; rw [h3.val h9]; exact h8
        rcases key with h2 | h2
        · exact .inr (.inl h2)
        · refine .inl ?_
          filter_upwards [H1, h1, h2, o, st, su] with j ⟨g, h3, h4⟩ h5 h6 h7 h8 h9 h10
          rcases (h4.later h8.1 h7 h9.2).1.1 h10 with h11 | h11
          · omega
          · exact h6 h11
  · -- the same step
    have e : ∀ᶠ j in atTop, ∀ w, (Bd (X j) n (stp X P h m n t j) w ↔ Bd (X j) n (stp X P h m n u j) w) ∧
        (IsA (X j) n (stp X P h m n t j) w ↔ IsA (X j) n (stp X P h m n u j) w) ∧ (IsT (X j) n (stp X P h m n t j) w ↔ IsT (X j) n (stp X P h m n u j) w) ∧
        ∀ s g, On (X j) n (stp X P h m n t j) s g w ↔ On (X j) n (stp X P h m n u j) s g w :=
      o.mono fun j h w => by rw [h]; exact ⟨.rfl, .rfl, .rfl, fun _ _ => .rfl⟩
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · exact .inl ((H.and e).mono fun j ⟨h1, h2⟩ h3 => h1 ((h2 _).1.2 h3))
    · exact .inr (.inl ((H.and e).mono fun j ⟨h1, h2⟩ => (h2 _).2.1.1 h1))
    · exact .inr (.inr (.inl ((H.and e).mono fun j ⟨h1, h2⟩ => (h2 _).2.2.1.1 h1)))
    · exact .inr (.inr (.inr ⟨s, y, H, (H1.and e).mono fun j ⟨⟨g, h1, h3⟩, h2⟩ => ⟨g, h1, ((h2 _).2.2.2 s g).1 h3⟩⟩))
  · -- an earlier cut
    have o' := o.mono fun _ h => h.le
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · obtain ⟨j, h1, h2⟩ := (H.and hb).exists; exact absurd h2 h1
    · have key : ∀ s, (∀ᶠ j in atTop, On (X j) n (stp X P h m n u j) s (sideLen (X j) n (stp X P h m n t j) s) (v j)) ∨
          ∀ᶠ j in atTop, ¬ On (X j) n (stp X P h m n u j) s (sideLen (X j) n (stp X P h m n t j) s) (v j) := fun s =>
        (C.tops n hn u t hu ht o s).congr (H.mono fun j h1 => ⟨fun h2 => ⟨_, h1, h2⟩, fun ⟨w, h2, h3⟩ => by rw [h1.val h2]; exact h3⟩)
      rcases key .left with h1 | h1
      · exact .inr (.inr (.inr ⟨.left, _, C.side hn ht .left, h1.mono fun j h => ⟨_, rfl, h⟩⟩))
      rcases key .right with h2 | h2
      · exact .inr (.inr (.inr ⟨.right, _, C.side hn ht .right, h2.mono fun j h => ⟨_, rfl, h⟩⟩))
      · refine .inl ?_
        filter_upwards [H, h1, h2, o, su] with j a1 a2 a3 a4 a5 a6
        obtain ⟨s, h3⟩ := a1.old a5.1 a4 a6
        cases s
        · exact a2 h3
        · exact a3 h3
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h3.2 h2.2).2 h1)))
    · have hl := C.low hn hu ht o' s
      rcases H.lt C hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, H, ?_⟩))
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, (h3.old h6.1 h5 h7.2).2 (by omega)⟩
      · refine .inl ?_
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7 h8
        have := (h3.old h6.1 h5 h7.2).1.1 h8
        omega

end CriticalFK.P1649
