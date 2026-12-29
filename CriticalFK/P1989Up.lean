import CriticalFK.P1989Own

/-! P1989: the labels of a child seen from its parent, a reader. Copied from `P1649Tame`; of the child only its rim is used, so it may be a caller
which is kept whole. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address} {y : ℕ → ℤ}
  {t u : MosaicTime} {v v' : ℕ → ℕ} {s i : ℕ} {σ : F14.Side}

/-- A label of the child on the frame before the bridge. -/
theorem Cross.on_iff {j w : ℕ} (K : Cross c Q M X n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w) (τ : F14.Side) (g : ℕ) :
    On (X j) n (stp c Q M X n (.beforeJump i) j) τ g w ↔ τ = σ ∧ ∃ p : ℕ, Rim (X j) (child n s) p w ∧ (p : ℤ) < rimLen (X j) (child n s) ∧
      (g : ℤ) = if σ = .left then (sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ : ℤ) - 1 - p
        else sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 + p := by
  have hz := K.size
  constructor
  · intro ho
    obtain ⟨-, p, hp⟩ := (K.lies w hw).1 _ le_rfl (ho.bd H)
    obtain ⟨h1, h2⟩ := (K.rim _ _).1 hp
    obtain ⟨rfl, rfl⟩ := ho.uniq H h2
    refine ⟨rfl, p, hp, h1, ?_⟩
    split_ifs <;> omega
  · rintro ⟨rfl, p, hp, h1, h2⟩
    have h3 := ((K.rim _ _).1 hp).2
    convert h3 using 1
    split_ifs at h2 ⊢ <;> omega

theorem Cross.not_at {j w : ℕ} (K : Cross c Q M X n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w) :
    ¬ IsA (X j) n (stp c Q M X n (.beforeJump i) j) w ∧ ¬ IsT (X j) n (stp c Q M X n (.beforeJump i) j) w := by
  have : ∀ {A : Prop}, (A → Bd (X j) n (stp c Q M X n (.beforeJump i) j) w) → (∀ g, On (X j) n (stp c Q M X n (.beforeJump i) j) σ g w → ¬ A) → ¬ A :=
    fun a b q => by
      obtain ⟨-, p, hp⟩ := (K.lies w hw).1 _ le_rfl (a q)
      exact b _ ((K.rim _ _).1 hp).2 q
  exact ⟨this (fun q => q.bd H) fun g h => h.not_a H, this (fun q => q.bd H) fun g h => h.not_t H⟩

/-- At an earlier cut the label stands at the same place, if it is there. -/
theorem Cross.early {j w l : ℕ} (K : Cross c Q M X n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w)
    (hl : l < stp c Q M X n (.beforeJump i) j) (h0 : ∃ z, mosaicState (X j) n l = some z) (h1 : ∃ z, mosaicState (X j) n (stp c Q M X n (.beforeJump i) j) = some z) :
    ¬ IsA (X j) n l w ∧ ¬ IsT (X j) n l w ∧ ∀ τ g, On (X j) n l τ g w ↔ g < P965.low (X j) n l (stp c Q M X n (.beforeJump i) j) τ ∧
      On (X j) n (stp c Q M X n (.beforeJump i) j) τ g w := by
  obtain ⟨a1, a2⟩ := K.not_at H hw
  refine ⟨fun q => q.gone H hl ((K.lies w hw).1 _ hl.le (q.bd H)).1, fun q => a2 ((isT_iff H h0 h1).1 q), fun τ g => ⟨fun q => ?_, fun ⟨q1, q2⟩ => ?_⟩⟩
  · have b := ((K.lies w hw).1 _ hl.le (q.bd H)).1
    have c := ((q.later H hl h1).1.1 b).resolve_right a1
    exact ⟨c, q.new H hl.le h1 c⟩
  · exact (q2.old H hl.le h0).2 q1

/-- **A label of the child at the cut before the bridge.** -/
theorem RimLoc.up_before (C : Ctx c Q M X) (hn : readsTarget c n) (_ : child n s ∈ callers c) (h1 : IsCut c.key.requests n (.beforeJump i)) (h2 : IsCut c.key.requests n (.afterJump i))
    (K : ∀ᶠ j in atTop, Cross c Q M X n s i σ j) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) (L : RimLoc c Q M X (child n s) v) :
    Loc c Q M X n (.beforeJump i) v := by
  have A := (C.alive n hn).and (K.and hv)
  refine ⟨.inr (A.mono fun j ⟨a, b, l⟩ => (b.not_at a l).1), .inr (A.mono fun j ⟨a, b, l⟩ => (b.not_at a l).2), fun τ y H => ?_⟩
  by_cases hτ : τ = σ
  swap
  · exact .inr (A.mono fun j ⟨a, b, l⟩ ⟨g, _, d⟩ => hτ ((b.on_iff a l τ g).1 d).1)
  subst hτ
  have H' := Cross.pass K H
  have ha := Cross.pass K (seen_side (Q := Q) (M := M) (X := X) hn h2 τ)
  have hb := Cross.pass K (seen_side (Q := Q) (M := M) (X := X) hn h1 τ)
  cases τ with
  | left =>
    refine ((L _ (.inl (.rim _))).and (L _ (.inl (hb.sub H'))).not).congr (A.mono fun j ⟨a, b, l⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨⟨p, e1, e2⟩, e3⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      simp only [ite_true] at f2
      exact ⟨⟨p, f1, f0⟩, fun ⟨p', e1, e2⟩ => by have := rim_inj f0 e2; omega⟩
    · have := b.size
      refine ⟨sideLen (X j) n (stp c Q M X n (.beforeJump i) j) .left - 1 - p, ?_, (b.on_iff a l _ _).2 ⟨rfl, p, e2, e1, by simp only [ite_true]; omega⟩⟩
      by_contra hh
      exact e3 ⟨p, by omega, e2⟩
  | right =>
    refine (L _ (.inl (seen_add (H'.sub ha) (-2)))).congr (A.mono fun j ⟨a, b, l⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨p, e1, e2⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      simp only [reduceCtorEq, ite_false] at f2
      exact ⟨p, by omega, f0⟩
    · exact ⟨sideLen (X j) n (stp c Q M X n (.afterJump i) j) .right + 2 + p, by omega, (b.on_iff a l _ _).2 ⟨rfl, p, e2, rim_len e2, by
        simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- The order of two labels of the child at the cut before the bridge. -/
theorem RimPair.up_before (C : Ctx c Q M X) (hn : readsTarget c n) (_ : child n s ∈ callers c) (_ : IsCut c.key.requests n (.beforeJump i)) (_ : IsCut c.key.requests n (.afterJump i))
    (K : ∀ᶠ j in atTop, Cross c Q M X n s i σ j) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) (hv' : ∀ᶠ j in atTop, Lies (X j) (child n s) (v' j))
    (p1 : RimPair X (child n s) v v') (p2 : RimPair X (child n s) v' v) : Pair c Q M X n (.beforeJump i) v v' := by
  have A := (C.alive n hn).and (K.and (hv.and hv'))
  intro τ
  by_cases hτ : τ = σ
  swap
  · exact .inr (A.mono fun j ⟨a, b, l, _⟩ ⟨g, _, _, d, _⟩ => hτ ((b.on_iff a l τ g).1 d).1)
  subst hτ
  cases τ with
  | left =>
    refine p2.congr (A.mono fun j ⟨a, b, l, l'⟩ => ⟨fun ⟨g, g', e, d, d'⟩ => ?_, fun ⟨p', p, e, e1, e2⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      obtain ⟨-, p', f0', f1', f2'⟩ := (b.on_iff a l' _ g').1 d'
      simp only [ite_true] at f2 f2'
      exact ⟨p', p, by omega, f0', f0⟩
    · have hz := b.size
      have f1 := rim_len e1; have f2 := rim_len e2
      exact ⟨sideLen (X j) n (stp c Q M X n (.beforeJump i) j) .left - 1 - p, sideLen (X j) n (stp c Q M X n (.beforeJump i) j) .left - 1 - p', by omega,
        (b.on_iff a l _ _).2 ⟨rfl, p, e2, f2, by simp only [ite_true]; omega⟩, (b.on_iff a l' _ _).2 ⟨rfl, p', e1, f1, by simp only [ite_true]; omega⟩⟩
  | right =>
    refine p1.congr (A.mono fun j ⟨a, b, l, l'⟩ => ⟨fun ⟨g, g', e, d, d'⟩ => ?_, fun ⟨p, p', e, e1, e2⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      obtain ⟨-, p', f0', f1', f2'⟩ := (b.on_iff a l' _ g').1 d'
      simp only [reduceCtorEq, ite_false] at f2 f2'
      exact ⟨p, p', by omega, f0, f0'⟩
    · exact ⟨sideLen (X j) n (stp c Q M X n (.afterJump i) j) .right + 2 + p, sideLen (X j) n (stp c Q M X n (.afterJump i) j) .right + 2 + p', by omega,
        (b.on_iff a l _ _).2 ⟨rfl, p, e1, rim_len e1, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩,
        (b.on_iff a l' _ _).2 ⟨rfl, p', e2, rim_len e2, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- **From the child to all cuts of the parent.** -/
theorem RimLoc.up (C : Ctx c Q M X) (hn : readsTarget c n) (hs : child n s ∈ callers c) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j))
    (L : RimLoc c Q M X (child n s) v) (ht : IsCut c.key.requests n t) : Loc c Q M X n t v := by
  have A := C.alive n hn
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact .none A ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := RimLoc.up_before C hn hs h1 h2 K hv L
  rcases C.cases hn ht h1 with o | o | o
  · have B := (A.and (K.and hv)).and (o.and ((C.state hn ht).and (C.state hn h1)))
    refine ⟨.inr (B.mono fun j ⟨⟨a, b, l⟩, o, d, e⟩ => (b.early a l o d.2 e.2).1), .inr (B.mono fun j ⟨⟨a, b, l⟩, o, d, e⟩ => (b.early a l o d.2 e.2).2.1), fun τ y H => ?_⟩
    have hl := seen_low (Q := Q) (M := M) (X := X) hn ht h1 τ
    rcases C.lt (C.caller n hn) H hl with q | q
    · refine (L0.on τ y H).congr ((B.and q).mono fun j ⟨⟨⟨a, b, l⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a l o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, g1, (k g).2 ⟨by omega, g2⟩⟩⟩
    · refine (L0.on τ _ hl).congr ((B.and q).mono fun j ⟨⟨⟨a, b, l⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a l o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, by exact_mod_cast ((k g).1 g2).1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, by omega, (k g).2 ⟨by exact_mod_cast g1, g2⟩⟩⟩
  · exact ⟨L0.act.congr (o.mono fun j h => by rw [h]), L0.tgt.congr (o.mono fun j h => by rw [h]), fun τ y H => (L0.on τ y H).congr (o.mono fun j h => by rw [h])⟩
  · exact .none A ((K.and (hv.and o)).mono fun j ⟨a, b, l⟩ => (a.lies _ b).2 _ l)

theorem RimPair.up (C : Ctx c Q M X) (hn : readsTarget c n) (hs : child n s ∈ callers c) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j))
    (hv' : ∀ᶠ j in atTop, Lies (X j) (child n s) (v' j)) (L' : RimLoc c Q M X (child n s) v')
    (p1 : RimPair X (child n s) v v') (p2 : RimPair X (child n s) v' v) (ht : IsCut c.key.requests n t) : Pair c Q M X n t v v' := by
  have A := C.alive n hn
  have none : (∀ᶠ j in atTop, ¬ Bd (X j) n (stp c Q M X n t j) (v j)) → Pair c Q M X n t v v' := fun H _ =>
    .inr ((A.and H).mono fun _ a ⟨_, _, _, b, _⟩ => a.2 (b.bd a.1))
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact none ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := RimLoc.up_before C hn hs h1 h2 K hv' L'
  have P0 := RimPair.up_before C hn hs h1 h2 K hv hv' p1 p2
  rcases C.cases hn ht h1 with o | o | o
  · intro τ
    have hl := seen_low (Q := Q) (M := M) (X := X) hn ht h1 τ
    refine ((P0 τ).and (L0.on τ _ hl)).congr ?_
    filter_upwards [A, K, hv, hv', o, C.state hn ht, C.state hn h1] with j a b l l' o d e
    have k := (b.early a l o d.2 e.2).2.2 τ
    have k' := (b.early a l' o d.2 e.2).2.2 τ
    constructor
    · rintro ⟨g, g', q, q1, q2⟩
      exact ⟨⟨g, g', q, ((k g).1 q1).2, ((k' g').1 q2).2⟩, g', by exact_mod_cast ((k' g').1 q2).1, ((k' g').1 q2).2⟩
    · rintro ⟨⟨g, g', q, q1, q2⟩, g3, q3, q4⟩
      have := (q2.uniq a q4).2
      exact ⟨g, g', q, (k g).2 ⟨by omega, q1⟩, (k' g').2 ⟨by omega, q2⟩⟩
  · exact fun τ => (P0 τ).congr (o.mono fun j h => by rw [h])
  · exact none ((K.and (hv.and o)).mono fun j ⟨a, b, l⟩ => (a.lies _ b).2 _ l)

end CriticalFK.P1989
