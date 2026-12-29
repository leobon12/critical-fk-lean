import CriticalFK.P1893Parts
import CriticalFK.P1649Loc

/-! P1989: what is used of a regular sequence of charts (`Ctx`; the marks change with the stage), the class of readings whose order settles
(`Seen`), and the places of a label at all cuts of a reader (`Home`). Copied from `P1649Ctx`; one class of readings takes the place of marked places,
heights and marked places of a rim. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample)

/-- The step of a cut at the stage `j`. -/
abbrev stp (n : S12.Address) (t : MosaicTime) (j : ℕ) : ℕ := requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n t

/-- What is used of the stages. -/
structure Ctx : Prop where
  alive : ∀ n, readsTarget c n → ∀ᶠ j in atTop, Alive (X j) n
  known : ∀ n ∈ callers c, ∀ᶠ j in atTop, ∃ d, mosaicCaller (X j) n = some d
  caller : ∀ n, readsTarget c n → n ∈ callers c
  cut : ∀ n, readsTarget c n → ∀ t, IsCut c.key.requests n t → ∀ᶠ j in atTop, stp c Q M X n t j ≤ (mosaicTrace (X j) n).length
  order : ∀ n, readsTarget c n → ∀ t u, IsCut c.key.requests n t → IsCut c.key.requests n u → Settles fun j => stp c Q M X n t j < stp c Q M X n u j
  sharp : ∀ n ∈ callers c, ∀ y, Seen c Q M X n y → Sharp y
  loose : LooseSharp c Q M X
  tops : ∀ n, readsTarget c n → ∀ t u, IsCut c.key.requests n t → IsCut c.key.requests n u → (∀ᶠ j in atTop, stp c Q M X n t j < stp c Q M X n u j) → ∀ s,
    Settles fun j => ∃ v, IsA (X j) n (stp c Q M X n u j) v ∧ On (X j) n (stp c Q M X n t j) s (sideLen (X j) n (stp c Q M X n u j) s) v
  parent : ∀ n ∈ callers c, n = [] ∨ n = [0] ∨ ∃ b, readsTarget c b ∧ ∃ s, n = child b s
  births : ∀ n, readsTarget c n → ∀ s, child n s ∈ callers c →
    (∀ᶠ j in atTop, ∃ e σ r, (mosaicTrace (X j) n)[birthStep (X j) n s]? = some e ∧ e.step = .face σ r) ∨
    ∃ i σ, IsCut c.key.requests n (.beforeJump i) ∧ IsCut c.key.requests n (.afterJump i) ∧ ∀ᶠ j in atTop,
      stp c Q M X n (.beforeJump i) j = birthStep (X j) n s ∧ stp c Q M X n (.afterJump i) j = birthStep (X j) n s + 1 ∧
      ∃ z e k, BornAt (X j) (Q j) c.key.requests (M j) n (child n s) i z e ∧ e.step = .bridge σ k
  sib : ∀ n, readsTarget c n → ∀ s s', child n s ∈ callers c → child n s' ∈ callers c → s ≠ s' →
    (∀ᶠ j in atTop, birthStep (X j) n s < birthStep (X j) n s') ∨ ∀ᶠ j in atTop, birthStep (X j) n s' < birthStep (X j) n s
  roots : ∀ᶠ j in atTop, Disjoint (nameDarts (X j) []) (nameDarts (X j) [0])

variable {c Q M X} {n : S12.Address} {s : F14.Side} {y y' : ℕ → ℤ} {t u : MosaicTime}

theorem seen_add (H : Seen c Q M X n y) (d : ℤ) : Seen c Q M X n fun j => y j + d :=
  (H.sub (.const n (-d))).congr (.of_forall fun j => by ring)
theorem seen_plus (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Seen c Q M X n fun j => y j + y' j :=
  (H.sub ((Seen.const n 0).sub H')).congr (.of_forall fun j => by ring)
theorem seen_of (H : Seen c Q M X n y) (e : ∀ᶠ j in atTop, y' j = y j) : Seen c Q M X n y' := H.congr (e.mono fun _ h => h.symm)

/-- **The order of two readings settles.** -/
theorem Ctx.lt (C : Ctx c Q M X) (hn : n ∈ callers c) (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Settles fun j => y j < y' j :=
  (sharp_settles (C.sharp n hn _ (H.sub H')) 0).congr (.of_forall fun _ => sub_neg.symm)
theorem Ctx.le (C : Ctx c Q M X) (hn : n ∈ callers c) (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Settles fun j => y j ≤ y' j :=
  (C.lt hn H' H).not.congr (.of_forall fun _ => not_lt.symm)
theorem Ctx.eq (C : Ctx c Q M X) (hn : n ∈ callers c) (H : Seen c Q M X n y) (H' : Seen c Q M X n y') : Settles fun j => y j = y' j :=
  ((C.le hn H H').and (C.le hn H' H)).congr (.of_forall fun _ => le_antisymm_iff)

theorem seen_low (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) (s : F14.Side) :
    Seen c Q M X n fun j => (P965.low (X j) n (stp c Q M X n t j) (stp c Q M X n u j) s : ℤ) := .low s hn ht hu

theorem seen_side (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (s : F14.Side) :
    Seen c Q M X n fun j => (sideLen (X j) n (stp c Q M X n t j) s : ℤ) :=
  seen_of (seen_low hn ht ht s) (.of_forall fun j => by rw [P965.low_self])

theorem Ctx.state (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) :
    ∀ᶠ j in atTop, Alive (X j) n ∧ ∃ z, mosaicState (X j) n (stp c Q M X n t j) = some z :=
  ((C.alive n hn).and (C.cut n hn t ht)).mono fun _ h => ⟨h.1, state_some h.1 h.2⟩

/-- Two cuts are in one of three orders. -/
theorem Ctx.cases (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) :
    (∀ᶠ j in atTop, stp c Q M X n t j < stp c Q M X n u j) ∨ (∀ᶠ j in atTop, stp c Q M X n t j = stp c Q M X n u j) ∨
      ∀ᶠ j in atTop, stp c Q M X n u j < stp c Q M X n t j := by
  rcases C.order n hn t u ht hu with h1 | h1
  · exact .inl h1
  rcases C.order n hn u t hu ht with h2 | h2
  · exact .inr (.inr h2)
  · exact .inr (.inl ((h1.and h2).mono fun j h => le_antisymm (not_lt.1 h.2) (not_lt.1 h.1)))

/-! The first frame. -/

theorem isCut_start {h : ℕ} : IsCut h n .start := .start

theorem Ctx.start (C : Ctx c Q M X) (hn : readsTarget c n) : ∀ᶠ j in atTop, Alive (X j) n ∧ ∃ R T S, Start (X j) n R T S :=
  (C.alive n hn).mono fun _ h => ⟨h, start_of h caller_valid⟩

/-- **The target of a reader is a reading**: it is given by the source and a side of the first frame. -/
theorem Ctx.target (C : Ctx c Q M X) (hn : readsTarget c n) : Seen c Q M X n fun j => targetAt (X j) n := by
  have L := seen_side (Q := Q) (M := M) (X := X) hn (isCut_start (h := c.key.requests)) .left
  have Y := seen_add (seen_plus (Seen.source hn) L) 1
  rcases C.lt (C.caller n hn) Y (.rim n) with q | q
  · refine seen_of Y ((q.and (C.start hn)).mono fun j ⟨q, _, R, T, S, F⟩ => ?_)
    have := F.hT; have := F.cyc
    change sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 < rimLen (X j) n at q
    change targetAt (X j) n = sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1
    rw [F.src_eq, F.rim_eq] at q; rw [F.src_eq, F.tgt_eq]
    omega
  · refine seen_of (Y.sub (.rim n)) ((q.and (C.start hn)).mono fun j ⟨q, _, R, T, S, F⟩ => ?_)
    have := F.hT; have := F.cyc
    change ¬ sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 < rimLen (X j) n at q
    change targetAt (X j) n = sourceAt (X j) n + (sideLen (X j) n 0 .left : ℕ) + 1 - rimLen (X j) n
    rw [F.src_eq, F.rim_eq] at q; rw [F.src_eq, F.tgt_eq, F.rim_eq]
    omega

/-! Labels with a marked place. -/

variable (c Q M X)

/-- The label `v j` is off the boundary, or in one of three marked places, at the cut `t` of the caller `n`. -/
def Home (n : S12.Address) (t : MosaicTime) (v : ℕ → ℕ) : Prop :=
  (∀ᶠ j in atTop, ¬ Bd (X j) n (stp c Q M X n t j) (v j)) ∨ (∀ᶠ j in atTop, IsA (X j) n (stp c Q M X n t j) (v j)) ∨
  (∀ᶠ j in atTop, IsT (X j) n (stp c Q M X n t j) (v j)) ∨
  ∃ s y, Seen c Q M X n y ∧ ∀ᶠ j in atTop, ∃ g : ℕ, (g : ℤ) = y j ∧ On (X j) n (stp c Q M X n t j) s g (v j)

variable {c Q M X} {v v' : ℕ → ℕ}

/-- **From one cut to all cuts of the caller.** -/
theorem Home.move (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (hu : IsCut c.key.requests n u) (H : Home c Q M X n t v)
    (hb : ∀ᶠ j in atTop, Bd (X j) n (stp c Q M X n t j) (v j)) : Home c Q M X n u v := by
  have st := C.state hn ht
  have su := C.state hn hu
  have hk := C.caller n hn
  rcases C.cases hn ht hu with o | o | o
  · -- a later cut
    have o' := o.mono fun _ h => h.le
    rcases H with H | H | H | ⟨s, y, H, H1⟩
    · obtain ⟨j, h1, h2⟩ := (H.and hb).exists; exact absurd h2 h1
    · exact .inl ((H.and (o.and st)).mono fun j ⟨h1, h2, h3⟩ => h1.gone h3.1 h2)
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h2.2 h3.2).1 h1)))
    · have hl := seen_low (Q := Q) (M := M) (X := X) hn ht hu s
      rcases C.lt hk H hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, H, ?_⟩))
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, h3.new h6.1 h5 h7.2 (by omega)⟩
      · have key : Settles fun j => IsA (X j) n (stp c Q M X n u j) (v j) := by
          refine ((C.tops n hn t u ht hu o s).and (C.eq hk H (seen_side hn hu s))).congr ?_
          filter_upwards [H1, o, st, su] with j ⟨g, h2, h3⟩ h5 h6 h7
          constructor
          · intro h8
            obtain ⟨h9, h10⟩ := (h3.later h6.1 h5 h7.2).2 h8
            exact ⟨⟨v j, h8, h9 ▸ h3⟩, by rw [← h2, h9]⟩
          · rintro ⟨⟨w, h8, h9⟩, h10⟩
            have : g = sideLen (X j) n (stp c Q M X n u j) s := by omega
            rw [← this] at h9; rw [h3.val h9]; exact h8
        rcases key with h2 | h2
        · exact .inr (.inl h2)
        · refine .inl ?_
          filter_upwards [H1, h1, h2, o, st, su] with j ⟨g, h3, h4⟩ h5 h6 h7 h8 h9 h10
          rcases (h4.later h8.1 h7 h9.2).1.1 h10 with h11 | h11
          · omega
          · exact h6 h11
  · -- the same step
    have e : ∀ᶠ j in atTop, ∀ w, (Bd (X j) n (stp c Q M X n t j) w ↔ Bd (X j) n (stp c Q M X n u j) w) ∧
        (IsA (X j) n (stp c Q M X n t j) w ↔ IsA (X j) n (stp c Q M X n u j) w) ∧ (IsT (X j) n (stp c Q M X n t j) w ↔ IsT (X j) n (stp c Q M X n u j) w) ∧
        ∀ s g, On (X j) n (stp c Q M X n t j) s g w ↔ On (X j) n (stp c Q M X n u j) s g w :=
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
    · have key : ∀ s, (∀ᶠ j in atTop, On (X j) n (stp c Q M X n u j) s (sideLen (X j) n (stp c Q M X n t j) s) (v j)) ∨
          ∀ᶠ j in atTop, ¬ On (X j) n (stp c Q M X n u j) s (sideLen (X j) n (stp c Q M X n t j) s) (v j) := fun s =>
        (C.tops n hn u t hu ht o s).congr (H.mono fun j h1 => ⟨fun h2 => ⟨_, h1, h2⟩, fun ⟨w, h2, h3⟩ => by rw [h1.val h2]; exact h3⟩)
      rcases key .left with h1 | h1
      · exact .inr (.inr (.inr ⟨.left, _, seen_side hn ht .left, h1.mono fun j h => ⟨_, rfl, h⟩⟩))
      rcases key .right with h2 | h2
      · exact .inr (.inr (.inr ⟨.right, _, seen_side hn ht .right, h2.mono fun j h => ⟨_, rfl, h⟩⟩))
      · refine .inl ?_
        filter_upwards [H, h1, h2, o, su] with j a1 a2 a3 a4 a5 a6
        obtain ⟨s, h3⟩ := a1.old a5.1 a4 a6
        cases s
        · exact a2 h3
        · exact a3 h3
    · exact .inr (.inr (.inl ((H.and (st.and su)).mono fun j ⟨h1, h2, h3⟩ => (isT_iff h2.1 h3.2 h2.2).2 h1)))
    · have hl := seen_low (Q := Q) (M := M) (X := X) hn hu ht s
      rcases C.lt hk H hl with h1 | h1
      · refine .inr (.inr (.inr ⟨s, y, H, ?_⟩))
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7
        exact ⟨g, h2, (h3.old h6.1 h5 h7.2).2 (by omega)⟩
      · refine .inl ?_
        filter_upwards [H1, h1, o', st, su] with j ⟨g, h2, h3⟩ h4 h5 h6 h7 h8
        have := (h3.old h6.1 h5 h7.2).1.1 h8
        omega

end CriticalFK.P1989
