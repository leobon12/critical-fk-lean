import CriticalFK.P2115Own

/-! P2115: the labels of a child seen from its parent, a reader. Copied from `P1649Tame`; of the child only its rim is used, so it may be a caller
which is kept whole. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd rim_of_bd)

variable {W : World} {n : W.ι → S12.Address} {y : W.ι → ℤ}
  {t u : W.ι → ℕ} {v v' : W.ι → ℕ} {s : W.ι → ℕ} {t1 t2 : W.ι → ℕ} {σ : F14.Side}

/-- The length of a side after a bridge, as a height before it. -/
theorem low_at (C : Ctx W) (hn : W.Rd n) (h1 : W.Cut n t1) (h2 : W.Cut n t2) (K : ∀ᶠ j in W.F, Cross W n s t1 t2 σ j) :
    W.HP n σ t1 fun j => (sideLen (W.x j) (n j) (t2 j) σ : ℤ) :=
  C.hp_congr (C.hp_low (s := σ) hn h1 h2 (K.mono fun j K => by rw [K.before, K.after]; omega)).1 (K.mono fun j K => by rw [K.low])

/-- A label of the child on the frame before the bridge. -/
theorem Cross.on_iff {j : W.ι} {w : ℕ} (K : Cross W n s t1 t2 σ j) (H : Alive (W.x j) (n j)) (hw : Lies (W.x j) (kid n s j) w) (τ : F14.Side) (g : ℕ) :
    On (W.x j) (n j) (t1 j) τ g w ↔ τ = σ ∧ ∃ p : ℕ, Rim (W.x j) (kid n s j) p w ∧ (p : ℤ) < rimLen (W.x j) (kid n s j) ∧
      (g : ℤ) = if σ = .left then (sideLen (W.x j) (n j) (t1 j) σ : ℤ) - 1 - p
        else sideLen (W.x j) (n j) (t2 j) σ + 2 + p := by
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

theorem Cross.not_at {j : W.ι} {w : ℕ} (K : Cross W n s t1 t2 σ j) (H : Alive (W.x j) (n j)) (hw : Lies (W.x j) (kid n s j) w) :
    ¬ IsA (W.x j) (n j) (t1 j) w ∧ ¬ IsT (W.x j) (n j) (t1 j) w := by
  have : ∀ {A : Prop}, (A → Bd (W.x j) (n j) (t1 j) w) → (∀ g, On (W.x j) (n j) (t1 j) σ g w → ¬ A) → ¬ A :=
    fun a b q => by
      obtain ⟨-, p, hp⟩ := (K.lies w hw).1 _ le_rfl (a q)
      exact b _ ((K.rim _ _).1 hp).2 q
  exact ⟨this (fun q => q.bd H) fun g h => h.not_a H, this (fun q => q.bd H) fun g h => h.not_t H⟩

/-- At an earlier cut the label stands at the same place, if it is there. -/
theorem Cross.early {j : W.ι} {w l : ℕ} (K : Cross W n s t1 t2 σ j) (H : Alive (W.x j) (n j)) (hw : Lies (W.x j) (kid n s j) w)
    (hl : l < t1 j) (h0 : ∃ z, mosaicState (W.x j) (n j) l = some z) (h1 : ∃ z, mosaicState (W.x j) (n j) (t1 j) = some z) :
    ¬ IsA (W.x j) (n j) l w ∧ ¬ IsT (W.x j) (n j) l w ∧ ∀ τ g, On (W.x j) (n j) l τ g w ↔ g < P965.low (W.x j) (n j) l (t1 j) τ ∧
      On (W.x j) (n j) (t1 j) τ g w := by
  obtain ⟨a1, a2⟩ := K.not_at H hw
  refine ⟨fun q => q.gone H hl ((K.lies w hw).1 _ hl.le (q.bd H)).1, fun q => a2 ((isT_iff H h0 h1).1 q), fun τ g => ⟨fun q => ?_, fun ⟨q1, q2⟩ => ?_⟩⟩
  · have b := ((K.lies w hw).1 _ hl.le (q.bd H)).1
    have c := ((q.later H hl h1).1.1 b).resolve_right a1
    exact ⟨c, q.new H hl.le h1 c⟩
  · exact (q2.old H hl.le h0).2 q1

/-- **A label of the child at the cut before the bridge.** -/
theorem RimLoc.up_before (C : Ctx W) (hn : W.Rd n) (hs : W.Cal (kid n s)) (h1 : W.Cut n t1) (h2 : W.Cut n t2)
    (K : ∀ᶠ j in W.F, Cross W n s t1 t2 σ j) (hv : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j)) (L : RimLoc W (kid n s) v) (P : Pass W n s t1 t2 σ) :
    Loc W n t1 v := by
  have A := (C.alive n hn).and (K.and hv)
  refine ⟨.inr (A.mono fun j ⟨a, b, l⟩ => (b.not_at a l).1), .inr (A.mono fun j ⟨a, b, l⟩ => (b.not_at a l).2), fun τ y H => ?_⟩
  by_cases hτ : τ = σ
  swap
  · exact .inr (A.mono fun j ⟨a, b, l⟩ ⟨g, _, d⟩ => hτ ((b.on_iff a l τ g).1 d).1)
  subst hτ
  have ha := low_at C hn h1 h2 K
  have hb := C.hp_side hn h1 τ
  -- all or nothing, or a place on the arc
  refine (C.hp_lt hn h1 H (C.hp_add ha 2)).cases (fun q => .inr ((A.and q).mono fun j ⟨⟨a, b, l⟩, q⟩ ⟨g, e, d⟩ => ?_)) fun q => ?_
  · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l τ g).1 d
    have := b.size
    split_ifs at f2 <;> omega
  refine (C.hp_lt hn h1 hb H).cases (fun q' => (L _ (C.rp_full hs)).congr ((A.and q').mono fun j ⟨⟨a, b, l⟩, q⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨p, e1, e2⟩ => ?_⟩)) fun q' => ?_
  · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l τ g).1 d
    exact ⟨p, f1, f0⟩
  · have h3 := ((b.rim p _).1 e2).2
    exact ⟨_, lt_trans (by exact_mod_cast h3.len) q, h3⟩
  have H' := P y H ((q.and q').mono fun j h => ⟨not_lt.1 h.1, not_lt.1 h.2⟩)
  cases τ with
  | left =>
    simp only [ite_true] at H'
    refine ((L _ (C.rp_full hs)).and (L _ (C.rp_add H' 1)).not).congr (A.mono fun j ⟨a, b, l⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨⟨p, e1, e2⟩, e3⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      simp only [ite_true] at f2
      exact ⟨⟨p, f1, f0⟩, fun ⟨p', e1, e2⟩ => by have := rim_inj f0 e2; omega⟩
    · have := b.size
      refine ⟨sideLen (W.x j) (n j) (t1 j) .left - 1 - p, ?_, (b.on_iff a l _ _).2 ⟨rfl, p, e2, e1, by simp only [ite_true]; omega⟩⟩
      by_contra hh
      exact e3 ⟨p, by omega, e2⟩
  | right =>
    simp only [reduceCtorEq, ite_false] at H'
    refine (L _ H').congr (A.mono fun j ⟨a, b, l⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨p, e1, e2⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      simp only [reduceCtorEq, ite_false] at f2
      exact ⟨p, by omega, f0⟩
    · exact ⟨sideLen (W.x j) (n j) (t2 j) .right + 2 + p, by omega, (b.on_iff a l _ _).2 ⟨rfl, p, e2, rim_len e2, by
        simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- The order of two labels of the child at the cut before the bridge. -/
theorem RimPair.up_before (C : Ctx W) (hn : W.Rd n) (_ : W.Cal (kid n s)) (_ : W.Cut n t1) (_ : W.Cut n t2)
    (K : ∀ᶠ j in W.F, Cross W n s t1 t2 σ j) (hv : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j)) (hv' : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v' j))
    (p1 : RimPair W (kid n s) v v') (p2 : RimPair W (kid n s) v' v) : Pair W n t1 v v' := by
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
      exact ⟨sideLen (W.x j) (n j) (t1 j) .left - 1 - p, sideLen (W.x j) (n j) (t1 j) .left - 1 - p', by omega,
        (b.on_iff a l _ _).2 ⟨rfl, p, e2, f2, by simp only [ite_true]; omega⟩, (b.on_iff a l' _ _).2 ⟨rfl, p', e1, f1, by simp only [ite_true]; omega⟩⟩
  | right =>
    refine p1.congr (A.mono fun j ⟨a, b, l, l'⟩ => ⟨fun ⟨g, g', e, d, d'⟩ => ?_, fun ⟨p, p', e, e1, e2⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a l _ g).1 d
      obtain ⟨-, p', f0', f1', f2'⟩ := (b.on_iff a l' _ g').1 d'
      simp only [reduceCtorEq, ite_false] at f2 f2'
      exact ⟨p, p', by omega, f0, f0'⟩
    · exact ⟨sideLen (W.x j) (n j) (t2 j) .right + 2 + p, sideLen (W.x j) (n j) (t2 j) .right + 2 + p', by omega,
        (b.on_iff a l _ _).2 ⟨rfl, p, e1, rim_len e1, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩,
        (b.on_iff a l' _ _).2 ⟨rfl, p', e2, rim_len e2, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- **From the child to all cuts of the parent.** -/
theorem RimLoc.up (C : Ctx W) (hn : W.Rd n) (hs : W.Cal (kid n s)) (hv : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j))
    (L : RimLoc W (kid n s) v) (ht : W.Cut n t) : Loc W n t v := by
  have A := C.alive n hn
  rcases C.cross hn hs with K | ⟨t1, t2, σ, h1, h2, K, P⟩
  · exact .none A ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := RimLoc.up_before C hn hs h1 h2 K hv L P
  rcases C.cases hn ht h1 with o | o | o
  · have B := (A.and (K.and hv)).and (o.and ((C.state hn ht).and (C.state hn h1)))
    refine ⟨.inr (B.mono fun j ⟨⟨a, b, l⟩, o, d, e⟩ => (b.early a l o d.2 e.2).1), .inr (B.mono fun j ⟨⟨a, b, l⟩, o, d, e⟩ => (b.early a l o d.2 e.2).2.1), fun τ y H => ?_⟩
    have o' := o.mono fun _ h => h.le
    have hl := C.hp_low (s := τ) hn ht h1 o'
    rcases C.hp_lt hn ht H hl.1 with q | q
    · refine (L0.on τ y (C.hp_stay hn ht h1 H ((q.and o').mono fun j h => by rw [min_eq_left h.2, max_eq_right h.2]; exact h.1.le))).congr ((B.and q).mono fun j ⟨⟨⟨a, b, l⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a l o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, g1, (k g).2 ⟨by omega, g2⟩⟩⟩
    · refine (L0.on τ _ hl.2).congr ((B.and q).mono fun j ⟨⟨⟨a, b, l⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a l o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, by exact_mod_cast ((k g).1 g2).1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, by omega, (k g).2 ⟨by exact_mod_cast g1, g2⟩⟩⟩
  · refine ⟨L0.act.congr (o.mono fun j h => by rw [h]), L0.tgt.congr (o.mono fun j h => by rw [h]), fun τ y H => ?_⟩
    refine (C.hp_le hn ht H (C.hp_side hn ht τ)).cases (fun q => (L0.on τ y (C.hp_stay hn ht h1 H ((q.and o).mono fun j h => by rw [← h.2, min_self, max_self, low_self]; exact h.1))).congr (o.mono fun j h => by rw [h])) fun q => ?_
    refine (L0.sideS C hn h1 τ).congr ((q.and o).mono fun j ⟨q, h⟩ => ?_)
    rw [← h]
    exact ⟨fun ⟨g, _, k⟩ => ⟨g, k⟩, fun ⟨g, k⟩ => ⟨g, by have := k.len; omega, k⟩⟩
  · exact .none A ((K.and (hv.and o)).mono fun j ⟨a, b, l⟩ => (a.lies _ b).2 _ l)

theorem RimPair.up (C : Ctx W) (hn : W.Rd n) (hs : W.Cal (kid n s)) (hv : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j))
    (hv' : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v' j)) (L' : RimLoc W (kid n s) v')
    (p1 : RimPair W (kid n s) v v') (p2 : RimPair W (kid n s) v' v) (ht : W.Cut n t) : Pair W n t v v' := by
  have A := C.alive n hn
  have none : (∀ᶠ j in W.F, ¬ Bd (W.x j) (n j) (t j) (v j)) → Pair W n t v v' := fun H _ =>
    .inr ((A.and H).mono fun _ a ⟨_, _, _, b, _⟩ => a.2 (b.bd a.1))
  rcases C.cross hn hs with K | ⟨t1, t2, σ, h1, h2, K, P⟩
  · exact none ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := RimLoc.up_before C hn hs h1 h2 K hv' L' P
  have P0 := RimPair.up_before C hn hs h1 h2 K hv hv' p1 p2
  rcases C.cases hn ht h1 with o | o | o
  · intro τ
    have hl := C.hp_low (s := τ) hn ht h1 (o.mono fun _ h => h.le)
    refine ((P0 τ).and (L0.on τ _ hl.2)).congr ?_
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

end CriticalFK.P2115
