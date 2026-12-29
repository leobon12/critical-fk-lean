import CriticalFK.P2017Rough

/-! P2017. **Neighbours stay neighbours**: two neighbours on the rim of a loose caller which are far from all readings are neighbours on the same side,
or both missing, at every cut of every reader, and neighbours or both missing on every rim (`Pairs`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2017
open I01 S08 P965 P873 P1514 P1649 P1989
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample)

/-- At a cut: neighbours on one side, far from all readings, or both missing. -/
def AdjOn (n : S12.Address) (t : MosaicTime) (v v' : ℕ → ℕ) : Prop :=
  (∀ᶠ j in atTop, (¬ Bd (X j) n (stp c Q M X n t j) (v j) ∧ ¬ Bd (X j) n (stp c Q M X n t j) (v' j)) ∨
    ∃ σ g g', On (X j) n (stp c Q M X n t j) σ g (v j) ∧ On (X j) n (stp c Q M X n t j) σ g' (v' j) ∧ (g' = g + 1 ∨ g = g' + 1)) ∧
  ∀ y, Seen c Q M X n y → ∀ᶠ j in atTop, ∀ σ g, (On (X j) n (stp c Q M X n t j) σ g (v j) ∨ On (X j) n (stp c Q M X n t j) σ g (v' j)) → (g : ℤ) ≠ y j

/-- On a rim. -/
def AdjRim (n : S12.Address) (v v' : ℕ → ℕ) : Prop :=
  (∀ᶠ j in atTop, ((∀ p, ¬ Rim (X j) n p (v j)) ∧ ∀ p, ¬ Rim (X j) n p (v' j)) ∨
    ∃ p p', Rim (X j) n p (v j) ∧ Rim (X j) n p' (v' j) ∧ (p' = p + 1 ∨ p = p' + 1)) ∧
  ∀ y, Seen c Q M X n y → ∀ᶠ j in atTop, ∀ p, (Rim (X j) n p (v j) ∨ Rim (X j) n p (v' j)) → (p : ℤ) ≠ y j

variable {c Q M X} {n a : S12.Address} {t u : MosaicTime} {v v' : ℕ → ℕ} {s : ℕ}

theorem AdjOn.none (C : Ctx c Q M X) (hn : readsTarget c n)
    (h : ∀ᶠ j in atTop, ¬ Bd (X j) n (stp c Q M X n t j) (v j) ∧ ¬ Bd (X j) n (stp c Q M X n t j) (v' j)) : AdjOn c Q M X n t v v' :=
  ⟨h.mono fun _ h => .inl h, fun _ _ => (h.and (C.alive n hn)).mono fun _ ⟨h, a⟩ _ _ h' => absurd h' (by
    rintro (h' | h'); exacts [h.1 (h'.bd a), h.2 (h'.bd a)])⟩

theorem AdjRim.none (h : ∀ᶠ j in atTop, (∀ p, ¬ Rim (X j) n p (v j)) ∧ ∀ p, ¬ Rim (X j) n p (v' j)) : AdjRim c Q M X n v v' :=
  ⟨h.mono fun _ h => .inl h, fun _ _ => h.mono fun _ h p h' => absurd h' (by rintro (h' | h'); exacts [h.1 p h', h.2 p h'])⟩

/-- **From the child to the parent.** -/
theorem AdjRim.up (C : Ctx c Q M X) (hn : readsTarget c n) (hs : child n s ∈ callers c) (R : AdjRim c Q M X (child n s) v v')
    (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) (hv' : ∀ᶠ j in atTop, Lies (X j) (child n s) (v' j)) (hu : IsCut c.key.requests n u) :
    AdjOn c Q M X n u v v' := by
  have A := C.alive n hn
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact .none C hn ((K.and (hv.and hv')).mono fun j h => ⟨h.1 _ _ h.2.1, h.1 _ _ h.2.2⟩)
  have sB := seen_side (Q := Q) (M := M) (X := X) hn h1 σ
  have sA := seen_side (Q := Q) (M := M) (X := X) hn h2 σ
  -- just before the bridge
  have L0 : AdjOn c Q M X n (.beforeJump i) v v' := by
    constructor
    · filter_upwards [A, K, hv, hv', R.1] with j a K l l' r
      rcases r with ⟨r1, r2⟩ | ⟨p, p', r1, r2, r3⟩
      · exact .inl ⟨fun h => by obtain ⟨-, p, hp⟩ := (K.lies _ l).1 _ le_rfl h; exact r1 p hp, fun h => by
          obtain ⟨-, p, hp⟩ := (K.lies _ l').1 _ le_rfl h; exact r2 p hp⟩
      · have hz := K.size
        have e1 := rim_len r1; have e2 := rim_len r2
        have f : ∀ p : ℕ, (p : ℤ) < rimLen (X j) (child n s) → ((if σ = .left then sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ - 1 - p
            else sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 + p : ℕ) : ℤ) =
            if σ = .left then (sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ : ℤ) - 1 - p
            else sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 + p := fun p hp => by split_ifs <;> omega
        refine .inr ⟨σ, _, _, (K.on_iff a l σ _).2 ⟨rfl, p, r1, e1, f p e1⟩, (K.on_iff a l' σ _).2 ⟨rfl, p', r2, e2, f p' e2⟩, ?_⟩
        split_ifs <;> omega
    · intro y hy
      have k1 := R.2 _ (Cross.pass K (sB.sub (P1989.seen_add hy 1)))
      have k2 := R.2 _ (Cross.pass K ((P1989.seen_add hy (-2)).sub sA))
      filter_upwards [A, K, hv, hv', k1, k2] with j a K l l' k1 k2 τ g ho
      obtain ⟨p, hp, hg⟩ : ∃ p : ℕ, (Rim (X j) (child n s) p (v j) ∨ Rim (X j) (child n s) p (v' j)) ∧
          (g : ℤ) = if σ = .left then (sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ : ℤ) - 1 - p
            else sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 + p := by
        rcases ho with ho | ho
        · obtain ⟨-, p, hp, -, h⟩ := (K.on_iff a l τ g).1 ho; exact ⟨p, .inl hp, h⟩
        · obtain ⟨-, p, hp, -, h⟩ := (K.on_iff a l' τ g).1 ho; exact ⟨p, .inr hp, h⟩
      have := k1 p hp; have := k2 p hp
      split_ifs at hg <;> omega
  rcases C.cases hn hu h1 with o | o | o
  · -- an earlier cut
    have B := (A.and (K.and (hv.and hv'))).and (o.and ((C.state hn hu).and (C.state hn h1)))
    constructor
    · have d : ∀ τ, ∀ᶠ j in atTop, ∀ σ g, (On (X j) n (stp c Q M X n (.beforeJump i) j) σ g (v j) ∨ On (X j) n (stp c Q M X n (.beforeJump i) j) σ g (v' j)) →
          (g : ℤ) ≠ P965.low (X j) n (stp c Q M X n u j) (stp c Q M X n (.beforeJump i) j) τ := fun τ => L0.2 _ (seen_low hn hu h1 τ)
      filter_upwards [B, L0.1, d .left, d .right] with j ⟨⟨a, K, l, l'⟩, o, st, st'⟩ r d1 d2
      have d : ∀ τ g, (On (X j) n (stp c Q M X n (.beforeJump i) j) τ g (v j) ∨ On (X j) n (stp c Q M X n (.beforeJump i) j) τ g (v' j)) →
          g ≠ P965.low (X j) n (stp c Q M X n u j) (stp c Q M X n (.beforeJump i) j) τ := fun τ g h => by
        cases τ with
        | left => exact_mod_cast d1 _ g h
        | right => exact_mod_cast d2 _ g h
      obtain ⟨a1, a2, a3⟩ := K.early a l o st.2 st'.2
      obtain ⟨b1, b2, b3⟩ := K.early a l' o st.2 st'.2
      rcases r with ⟨r1, r2⟩ | ⟨τ, g, g', r1, r2, r3⟩
      · exact .inl ⟨fun h => r1 ((K.lies _ l).1 _ o.le h).1, fun h => r2 ((K.lies _ l').1 _ o.le h).1⟩
      · have e1 := d τ g (.inl r1); have e2 := d τ g' (.inr r2)
        by_cases hg : g < P965.low (X j) n (stp c Q M X n u j) (stp c Q M X n (.beforeJump i) j) τ
        · exact .inr ⟨τ, g, g', (a3 _ _).2 ⟨hg, r1⟩, (b3 _ _).2 ⟨by omega, r2⟩, r3⟩
        · refine .inl ⟨fun h => ?_, fun h => ?_⟩
          · rcases (bd_iff a).1 h with h | h | ⟨τ', g1, h⟩
            · exact a1 h
            · exact a2 h
            · obtain ⟨h3, h4⟩ := (a3 _ _).1 h
              obtain ⟨rfl, rfl⟩ := h4.uniq a r1
              exact hg h3
          · rcases (bd_iff a).1 h with h | h | ⟨τ', g1, h⟩
            · exact b1 h
            · exact b2 h
            · obtain ⟨h3, h4⟩ := (b3 _ _).1 h
              obtain ⟨rfl, rfl⟩ := h4.uniq a r2
              omega
    · intro y hy
      filter_upwards [B, L0.2 y hy] with j ⟨⟨a, K, l, l'⟩, o, st, st'⟩ d τ g h
      refine d τ g (h.imp (fun h => ?_) fun h => ?_)
      · exact (((K.early a l o st.2 st'.2).2.2 τ g).1 h).2
      · exact (((K.early a l' o st.2 st'.2).2.2 τ g).1 h).2
  · constructor
    · filter_upwards [o, L0.1] with j o h; rw [o]; exact h
    · intro y hy
      filter_upwards [o, L0.2 y hy] with j o h; rw [o]; exact h
  · exact .none C hn ((K.and (o.and (hv.and hv'))).mono fun j ⟨K, o, l, l'⟩ => ⟨(K.lies _ l).2 _ o, (K.lies _ l').2 _ o⟩)

/-- **From the first frame to the rim.** -/
theorem AdjOn.rim (C : Ctx c Q M X) (hn : readsTarget c n) (H : AdjOn c Q M X n .start v v') : AdjRim c Q M X n v v' := by
  have sT := C.target hn
  have sR : Seen c Q M X n fun j => rimLen (X j) n := .rim n
  have e0 : ∀ j, stp c Q M X n .start j = 0 := fun j => rfl
  have key : ∀ᶠ j in atTop, ∀ p, (Rim (X j) n p (v j) ∨ Rim (X j) n p (v' j)) → ∃ σ g, (On (X j) n 0 σ g (v j) ∨ On (X j) n 0 σ g (v' j)) := by
    filter_upwards [H.1, C.start hn] with j h ⟨a, _⟩ p hp
    simp only [e0] at h
    rcases h with ⟨h1, h2⟩ | ⟨σ, g, g', h1, -⟩
    · rcases hp with hp | hp
      exacts [absurd (rim_bd hp) h1, absurd (rim_bd hp) h2]
    · exact ⟨σ, g, .inl h1⟩
  constructor
  · have d1 := H.2 _ (P1989.seen_add sT (-1))
    have d2 := H.2 _ (P1989.seen_add (sR.sub sT) (-1))
    filter_upwards [H.1, d1, d2, C.start hn] with j h d1 d2 ⟨a, R, T, S, F⟩
    simp only [e0] at h d1 d2
    rcases h with ⟨h1, h2⟩ | ⟨σ, g, g', h1, h2, h3⟩
    · exact .inl ⟨fun p hp => h1 (rim_bd hp), fun p hp => h2 (rim_bd hp)⟩
    have a1 := d1 σ g (.inl h1); have a2 := d1 σ g' (.inr h2)
    have b1 := d2 σ g (.inl h1); have b2 := d2 σ g' (.inr h2)
    rw [F.tgt_eq] at a1 a2 b1 b2; rw [F.rim_eq] at b1 b2
    have hT := F.hT; have hL := F.len
    have wrap : ∀ {q r : ℕ}, q % R = r → q < 2 * R → (q = r ∨ q = r + R) := fun {q r} h h' => by
      rcases lt_or_ge q R with h1 | h1
      · rw [Nat.mod_eq_of_lt h1] at h; exact .inl h
      · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h; exact .inr (by omega)
    have lt : ∀ q, q % R < R := fun q => Nat.mod_lt _ (by omega)
    cases σ with
    | left =>
      obtain ⟨c1, c2⟩ := (F.left _ _).1 h1
      obtain ⟨c3, c4⟩ := (F.left _ _).1 h2
      refine .inr ⟨_, _, c2, c4, ?_⟩
      have l1 := lt (T + R - 1 - g); have l2 := lt (T + R - 1 - g')
      rcases wrap (q := T + R - 1 - g) rfl (by omega) with w1 | w1 <;> rcases wrap (q := T + R - 1 - g') rfl (by omega) with w2 | w2 <;> omega
    | right =>
      obtain ⟨c1, c2⟩ := (F.right _ _).1 h1
      obtain ⟨c3, c4⟩ := (F.right _ _).1 h2
      refine .inr ⟨_, _, c2, c4, ?_⟩
      have l1 := lt (T + 1 + g); have l2 := lt (T + 1 + g')
      rcases wrap (q := T + 1 + g) rfl (by omega) with w1 | w1 <;> rcases wrap (q := T + 1 + g') rfl (by omega) with w2 | w2 <;> omega
  · intro y hy
    have d1 := H.2 _ (P1989.seen_add (sT.sub hy) (-1))
    have d2 := H.2 _ (P1989.seen_add ((P1989.seen_plus sR sT).sub hy) (-1))
    have d3 := H.2 _ (P1989.seen_add (hy.sub sT) (-1))
    have d4 := H.2 _ (P1989.seen_add ((P1989.seen_plus hy sR).sub sT) (-1))
    filter_upwards [H.1, d1, d2, d3, d4, C.start hn] with j h d1 d2 d3 d4 ⟨a, R, T, S, F⟩ p hp
    simp only [e0] at h d1 d2 d3 d4
    have one : ∀ w, Rim (X j) n p w → (∃ σ g, On (X j) n 0 σ g w) → (∀ σ g, On (X j) n 0 σ g w → On (X j) n 0 σ g (v j) ∨ On (X j) n 0 σ g (v' j)) → (p : ℤ) ≠ y j := by
      rintro w hp ⟨σ, g, hg⟩ hw
      have a1 := d1 σ g (hw _ _ hg); have a2 := d2 σ g (hw _ _ hg); have a3 := d3 σ g (hw _ _ hg); have a4 := d4 σ g (hw _ _ hg)
      rw [F.tgt_eq] at a1 a2 a3 a4; rw [F.rim_eq] at a2 a4
      rcases F.place hp with ⟨-, h⟩ | ⟨-, h⟩ | ⟨g', h, -, h'⟩ | ⟨g', h, -, h'⟩
      · exact absurd h (hg.not_t a)
      · exact absurd h (hg.not_a a)
      · obtain ⟨rfl, rfl⟩ := hg.uniq a h; omega
      · obtain ⟨rfl, rfl⟩ := hg.uniq a h; omega
    rcases h with ⟨h1, h2⟩ | ⟨σ, g, g', h1, h2, -⟩
    · rcases hp with hp | hp
      exacts [absurd (rim_bd hp) h1, absurd (rim_bd hp) h2]
    · rcases hp with hp | hp
      · exact one _ hp ⟨σ, g, h1⟩ fun _ _ => .inl
      · exact one _ hp ⟨σ, g', h2⟩ fun _ _ => .inr

variable (c Q M X) in
/-- Neighbours everywhere, or both missing. -/
structure Pairs (v v' : ℕ → ℕ) : Prop where
  rim : ∀ n ∈ callers c, AdjRim c Q M X n v v'
  on : ∀ n, readsTarget c n → ∀ t, IsCut c.key.requests n t → AdjOn c Q M X n t v v'

/-- **Neighbours on the rim of a loose caller, far from all readings.** -/
theorem pairs_of (C : Ctx c Q M X) (ha : a ∈ callers c) (hl : ¬ readsTarget c a) {p t t' : ℕ → ℕ}
    (hr : ∀ᶠ j in atTop, Rim (X j) a (p j) (t j) ∧ Rim (X j) a (p j + 1) (t' j)) (hd : ∀ y, Seen c Q M X a y → ∀ᶠ j in atTop, (p j : ℤ) ≠ y j) :
    Pairs c Q M X t t' := by
  have l1 : ∀ᶠ j in atTop, Lies (X j) a (t j) := hr.mono fun j h => h.1.lies
  have l2 : ∀ᶠ j in atTop, Lies (X j) a (t' j) := hr.mono fun j h => h.2.lies
  have R0 : AdjRim c Q M X a t t' := by
    refine ⟨hr.mono fun j h => .inr ⟨_, _, h.1, h.2, .inl rfl⟩, fun y hy => ?_⟩
    filter_upwards [hr, hd y hy, hd _ (P1989.seen_add hy (-1))] with j h h1 h2 q hq
    rcases hq with hq | hq
    · rw [← rim_inj h.1 hq]; exact h1
    · rw [← rim_inj h.2 hq]; push_cast; omega
  have go : ∀ {n}, Below c n a → AdjRim c Q M X n t t' ∧ (readsTarget c n → ∀ u, IsCut c.key.requests n u → AdjOn c Q M X n u t t') := by
    intro n B
    induction B with
    | refl _ => exact ⟨R0, fun h => absurd h hl⟩
    | head h1 h2 h3 ih =>
      have := fun u hu => (ih ha hl hr hd l1 l2 R0).1.up C h1 h2 (h3.lies C l1) (h3.lies C l2) (u := u) hu
      exact ⟨(this _ P1989.isCut_start).rim C h1, fun _ => this⟩
  have off : ∀ {n}, n ∈ callers c → Below c n a ∨ ∀ᶠ j in atTop, ¬ Lies (X j) n (t j) ∧ ¬ Lies (X j) n (t' j) := by
    intro n hn
    rcases nested C ha hn with B | B | B
    · exact .inl B
    · cases B with
      | refl h => exact .inl (.refl h)
      | head h _ _ => exact absurd h hl
    · refine .inr ((B.and (l1.and l2)).mono fun j ⟨h1, h2, h3⟩ => ⟨fun h => ?_, fun h => ?_⟩)
      · exact P1988.lies_apart h1 h2 h
      · exact P1988.lies_apart h1 h3 h
  refine ⟨fun n hn => ?_, fun n hn u hu => ?_⟩
  · rcases off hn with B | B
    · exact (go B).1
    · exact .none (B.mono fun j h => ⟨fun p hp => h.1 hp.lies, fun p hp => h.2 hp.lies⟩)
  · rcases off (C.caller n hn) with B | B
    · exact (go B).2 hn u hu
    · exact .none C hn ((B.and (C.alive n hn)).mono fun j ⟨h, a⟩ => ⟨fun h' => h.1 (h'.lies a), fun h' => h.2 (h'.lies a)⟩)

end CriticalFK.P2017
