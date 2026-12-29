import CriticalFK.P1649Arc

/-! P1649: the labels of a child seen from its parent, and the theorem that places and orders of all marked labels settle at
all cuts of all callers. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {y : ℕ → ℤ}
  {t u : MosaicTime} {v v' : ℕ → ℕ} {s i : ℕ} {σ : F14.Side}

/-- A label of the child on the frame before the bridge. -/
theorem Cross.on_iff {j w : ℕ} (K : Cross X P h m n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w) (τ : F14.Side) (g : ℕ) :
    On (X j) n (stp X P h m n (.beforeJump i) j) τ g w ↔ τ = σ ∧ ∃ p : ℕ, Rim (X j) (child n s) p w ∧ (p : ℤ) < rimLen (X j) (child n s) ∧
      (g : ℤ) = if σ = .left then (sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ : ℤ) - 1 - p
        else sideLen (X j) n (stp X P h m n (.afterJump i) j) σ + 2 + p := by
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

theorem Cross.not_at {j w : ℕ} (K : Cross X P h m n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w) :
    ¬ IsA (X j) n (stp X P h m n (.beforeJump i) j) w ∧ ¬ IsT (X j) n (stp X P h m n (.beforeJump i) j) w := by
  have : ∀ {Q : Prop}, (Q → Bd (X j) n (stp X P h m n (.beforeJump i) j) w) → (∀ g, On (X j) n (stp X P h m n (.beforeJump i) j) σ g w → ¬ Q) → ¬ Q :=
    fun a b q => by
      obtain ⟨-, p, hp⟩ := (K.lies w hw).1 _ le_rfl (a q)
      exact b _ ((K.rim _ _).1 hp).2 q
  exact ⟨this (fun q => q.bd H) fun g h => h.not_a H, this (fun q => q.bd H) fun g h => h.not_t H⟩

/-- At an earlier cut the label stands at the same place, if it is there. -/
theorem Cross.early {j w l : ℕ} (K : Cross X P h m n s i σ j) (H : Alive (X j) n) (hw : Lies (X j) (child n s) w)
    (hl : l < stp X P h m n (.beforeJump i) j) (h0 : ∃ z, mosaicState (X j) n l = some z) (h1 : ∃ z, mosaicState (X j) n (stp X P h m n (.beforeJump i) j) = some z) :
    ¬ IsA (X j) n l w ∧ ¬ IsT (X j) n l w ∧ ∀ τ g, On (X j) n l τ g w ↔ g < P965.low (X j) n l (stp X P h m n (.beforeJump i) j) τ ∧
      On (X j) n (stp X P h m n (.beforeJump i) j) τ g w := by
  obtain ⟨a1, a2⟩ := K.not_at H hw
  refine ⟨fun q => q.gone H hl ((K.lies w hw).1 _ hl.le (q.bd H)).1, fun q => a2 ((isT_iff H h0 h1).1 q), fun τ g => ⟨fun q => ?_, fun ⟨q1, q2⟩ => ?_⟩⟩
  · have b := ((K.lies w hw).1 _ hl.le (q.bd H)).1
    have c := ((q.later H hl h1).1.1 b).resolve_right a1
    exact ⟨c, q.new H hl.le h1 c⟩
  · exact (q2.old H hl.le h0).2 q1

/-- The marks at the two ends of the rim of a child. -/
theorem Cross.arc (C : Ctx X P h m N) (hn : n ∈ N) (h1 : IsCut h n (.beforeJump i)) (h2 : IsCut h n (.afterJump i))
    (K : ∀ᶠ j in atTop, Cross X P h m n s i σ j) : RimM X P h m (child n s) (fun _ => 0) ∧ RimM X P h m (child n s) (fun j => rimLen (X j) (child n s)) := by
  have ta := C.large n hn _ _ h2 h2 (.of_forall fun _ => le_rfl) σ
  have tb := C.large n hn _ _ h1 h1 (.of_forall fun _ => le_rfl) σ
  have ea : ∀ j, lowAt X P h m n (.afterJump i) (.afterJump i) σ j = sideLen (X j) n (stp X P h m n (.afterJump i) j) σ := fun j => by
    rw [lowAt, P965.low_self]
  have eb : ∀ j, lowAt X P h m n (.beforeJump i) (.beforeJump i) σ j = sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ := fun j => by
    rw [lowAt, P965.low_self]
  have hR : ∀ j, 0 ≤ rimLen (X j) (child n s) := fun j => by unfold rimLen; cases mosaicCaller (X j) (child n s) <;> simp
  have Ia := fun d : ℤ => Cross.image h1 K (K := |d| + 2) ((C.side hn h2 σ).add d) (tendsto_atTop_add_const_right _ d (ta.congr ea))
    (.of_forall fun j => by have := neg_abs_le d; omega) (K.mono fun j K => by have := K.size; have := hR j; have := le_abs_self d; omega)
  have Ib := fun d : ℤ => Cross.image h1 K (K := |d| + 2) ((C.side hn h1 σ).add d) (tendsto_atTop_add_const_right _ d (tb.congr eb))
    (K.mono fun j K => by have := K.size; have := hR j; have := neg_abs_le d; omega) (.of_forall fun j => by have := le_abs_self d; omega)
  cases σ with
  | left => exact ⟨(Ib (-1)).congr (.of_forall fun j => by simp only [ite_true]; ring), (Ia 1).congr (K.mono fun j K => by
      have := K.size; simp only [ite_true]; omega)⟩
  | right => exact ⟨(Ia 2).congr (.of_forall fun j => by simp only [reduceCtorEq, ite_false]; ring), (Ib 0).congr (K.mono fun j K => by
      have := K.size; simp only [reduceCtorEq, ite_false]; omega)⟩

theorem rimZ_of {x : PalmSample} {a : S12.Address} {p w : ℕ} {z : ℤ} (hp : (p : ℤ) < rimLen x a) (hz : z = p) : RimZ x a z w ↔ Rim x a p w := by
  have e : z % rimLen x a = p := by rw [hz]; exact Int.emod_eq_of_lt (by omega) hp
  exact ⟨fun ⟨q, h1, h2⟩ => by rw [e] at h1; rwa [show p = q by omega], fun h => ⟨p, e.symm, h⟩⟩

/-- **A label of the child at the cut before the bridge.** -/
theorem Loc.up_before (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) (h1 : IsCut h n (.beforeJump i)) (h2 : IsCut h n (.afterJump i))
    (K : ∀ᶠ j in atTop, Cross X P h m n s i σ j) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) (L : Loc X P h m (child n s) .start v) :
    Loc X P h m n (.beforeJump i) v := by
  have A := (C.alive n hn).and (K.and hv)
  refine ⟨.inr (A.mono fun j ⟨a, b, c⟩ => (b.not_at a c).1), .inr (A.mono fun j ⟨a, b, c⟩ => (b.not_at a c).2), fun τ y H => ?_⟩
  by_cases hτ : τ = σ
  swap
  · exact .inr (A.mono fun j ⟨a, b, c⟩ ⟨g, _, d⟩ => hτ ((b.on_iff a c τ g).1 d).1)
  subst hτ
  have ea : ∀ j, lowAt X P h m n (.afterJump i) (.afterJump i) τ j = sideLen (X j) n (stp X P h m n (.afterJump i) j) τ := fun j => by
    rw [lowAt, P965.low_self]
  obtain ⟨m0, mR⟩ := Cross.arc C hn h1 h2 K
  rcases ((C.side hn h2 τ).add 2).lt C H with q | q
  swap
  · refine .inr ((A.and q).mono fun j ⟨⟨a, b, c⟩, q⟩ ⟨g, e, d⟩ => ?_)
    obtain ⟨-, p, -, f1, f2⟩ := (b.on_iff a c τ g).1 d
    have := b.size
    split_ifs at f2 <;> omega
  rcases H.lt C (C.side hn h1 τ) with q' | q'
  swap
  · refine (L.bd C hs isCut_start).congr ((A.and q').mono fun j ⟨⟨a, b, c⟩, q⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun e => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a c τ g).1 d; exact f0.bd
    · obtain ⟨w, hw, e⟩ := e
      obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 e
      obtain ⟨d, hd⟩ : ∃ d, mosaicCaller (X j) (child n s) = some d := by
        obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hw; exact ⟨d, hd⟩
      cases (P874.requestState_zero hd).symm.trans hw
      have k := ((b.rim p _).1 ⟨d, hd, hp⟩).2
      exact ⟨_, by have := k.len; omega, k⟩
  -- a height strictly inside
  have hy : Tendsto y atTop atTop := tendsto_atTop_mono' _ (q.mono fun j h => by omega) (Tendsto.congr ea (C.large n hn _ _ h2 h2 (.of_forall fun _ => le_rfl) τ))
  have I := Cross.image h1 K H hy (K := 0) (q.mono fun j h => by omega) (q'.mono fun j h => by omega)
  cases τ with
  | left =>
    have Q : Arc X P h m (child n s) (fun j => sideLen (X j) n (stp X P h m n (.beforeJump i) j) .left - y j) (fun j => rimLen (X j) (child n s)) :=
      ⟨(I.add 1).congr (.of_forall fun j => by simp only [ite_true]; ring), mR, (q'.mono fun j q => ⟨by omega, by omega, by omega, .inl le_rfl⟩)⟩
    refine (Q.mem C hs L).congr (A.mono fun j ⟨a, b, c⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨z, e1, e2, e⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a c _ g).1 d
      simp only [ite_true] at f2
      exact ⟨p, by omega, f1, (rimZ_of f1 rfl).2 f0⟩
    · obtain ⟨p, e3, e4⟩ := e
      have f1 := ((b.rim _ _).1 e4).1
      have hz := b.size
      by_cases hz0 : 0 ≤ z
      · rw [Int.emod_eq_of_lt hz0 e2] at e3
        exact ⟨sideLen (X j) n (stp X P h m n (.beforeJump i) j) .left - 1 - p, by omega, (b.on_iff a c _ _).2 ⟨rfl, p, e4, f1, by simp only [ite_true]; omega⟩⟩
      · obtain ⟨-, k⟩ := (b.rim _ _).1 e4
        simp only [ite_true] at k
        exact ⟨_, by have := k.len; omega, k⟩
  | right =>
    have Q : Arc X P h m (child n s) (fun _ => 0) (fun j => y j - (sideLen (X j) n (stp X P h m n (.afterJump i) j) .right + 2)) :=
      ⟨m0, I.congr (.of_forall fun j => by simp only [reduceCtorEq, ite_false]), (q'.and K).mono fun j ⟨q, k⟩ => by
        have := k.size; exact ⟨le_rfl, by omega, by omega, .inl (by omega)⟩⟩
    refine (Q.mem C hs L).congr ((A.and q').mono fun j ⟨⟨a, b, c⟩, q⟩ => ⟨fun ⟨g, e, d⟩ => ?_, fun ⟨z, e1, e2, e⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a c _ g).1 d
      simp only [reduceCtorEq, ite_false] at f2
      exact ⟨p, by omega, by omega, (rimZ_of f1 rfl).2 f0⟩
    · obtain ⟨p, e3, e4⟩ := e
      have f1 := ((b.rim _ _).1 e4).1
      have hz := b.size
      rw [Int.emod_eq_of_lt e1 (by omega)] at e3
      exact ⟨sideLen (X j) n (stp X P h m n (.afterJump i) j) .right + 2 + p, by omega, (b.on_iff a c _ _).2 ⟨rfl, p, e4, f1, by
        simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- The order of two labels of the child at the cut before the bridge. -/
theorem Pair.up_before (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) (h1 : IsCut h n (.beforeJump i)) (h2 : IsCut h n (.afterJump i))
    (K : ∀ᶠ j in atTop, Cross X P h m n s i σ j) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) (hv' : ∀ᶠ j in atTop, Lies (X j) (child n s) (v' j))
    (L : Loc X P h m (child n s) .start v) (L' : Loc X P h m (child n s) .start v')
    (p1 : Pair X P h m (child n s) .start v v') (p2 : Pair X P h m (child n s) .start v' v) : Pair X P h m n (.beforeJump i) v v' := by
  have A := (C.alive n hn).and (K.and (hv.and hv'))
  intro τ
  by_cases hτ : τ = σ
  swap
  · exact .inr (A.mono fun j ⟨a, b, c, _⟩ ⟨g, _, _, d, _⟩ => hτ ((b.on_iff a c τ g).1 d).1)
  subst hτ
  obtain ⟨m0, mR⟩ := Cross.arc C hn h1 h2 K
  have Q : Arc X P h m (child n s) (fun _ => 0) (fun j => rimLen (X j) (child n s)) := ⟨m0, mR, .of_forall fun j => ⟨le_rfl, by omega, by omega, .inl le_rfl⟩⟩
  cases τ with
  | left =>
    refine (Q.order C hs L' L p2 p1).congr (A.mono fun j ⟨a, b, c, c'⟩ => ⟨fun ⟨g, g', e, d, d'⟩ => ?_, fun ⟨z, z', e1, e2, e3, e4, e5, e6, e7⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a c _ g).1 d
      obtain ⟨-, p', f0', f1', f2'⟩ := (b.on_iff a c' _ g').1 d'
      simp only [ite_true] at f2 f2'
      exact ⟨p', p, by omega, f1', by omega, f1, by omega, (rimZ_of f1' rfl).2 f0', (rimZ_of f1 rfl).2 f0⟩
    · obtain ⟨p', f1, f2⟩ := e6; obtain ⟨p, f1', f2'⟩ := e7
      rw [Int.emod_eq_of_lt e1 e2] at f1; rw [Int.emod_eq_of_lt e3 e4] at f1'
      have hz := b.size
      exact ⟨sideLen (X j) n (stp X P h m n (.beforeJump i) j) .left - 1 - p, sideLen (X j) n (stp X P h m n (.beforeJump i) j) .left - 1 - p', by omega,
        (b.on_iff a c _ _).2 ⟨rfl, p, f2', by omega, by simp only [ite_true]; omega⟩, (b.on_iff a c' _ _).2 ⟨rfl, p', f2, by omega, by simp only [ite_true]; omega⟩⟩
  | right =>
    refine (Q.order C hs L L' p1 p2).congr (A.mono fun j ⟨a, b, c, c'⟩ => ⟨fun ⟨g, g', e, d, d'⟩ => ?_, fun ⟨z, z', e1, e2, e3, e4, e5, e6, e7⟩ => ?_⟩)
    · obtain ⟨-, p, f0, f1, f2⟩ := (b.on_iff a c _ g).1 d
      obtain ⟨-, p', f0', f1', f2'⟩ := (b.on_iff a c' _ g').1 d'
      simp only [reduceCtorEq, ite_false] at f2 f2'
      exact ⟨p, p', by omega, f1, by omega, f1', by omega, (rimZ_of f1 rfl).2 f0, (rimZ_of f1' rfl).2 f0'⟩
    · obtain ⟨p, f1, f2⟩ := e6; obtain ⟨p', f1', f2'⟩ := e7
      rw [Int.emod_eq_of_lt e1 e2] at f1; rw [Int.emod_eq_of_lt e3 e4] at f1'
      exact ⟨sideLen (X j) n (stp X P h m n (.afterJump i) j) .right + 2 + p, sideLen (X j) n (stp X P h m n (.afterJump i) j) .right + 2 + p', by omega,
        (b.on_iff a c _ _).2 ⟨rfl, p, f2, by omega, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩,
        (b.on_iff a c' _ _).2 ⟨rfl, p', f2', by omega, by simp only [reduceCtorEq, ite_false]; push_cast; ring⟩⟩

/-- **From the child to all cuts of the parent.** -/
theorem Loc.up (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j))
    (L : Loc X P h m (child n s) .start v) (ht : IsCut h n t) : Loc X P h m n t v := by
  have A := C.alive n hn
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact .none A ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := Loc.up_before C hn hs h1 h2 K hv L
  rcases C.cases hn ht h1 with o | o | o
  · have B := (A.and (K.and hv)).and (o.and ((C.state hn ht).and (C.state hn h1)))
    refine ⟨.inr (B.mono fun j ⟨⟨a, b, c⟩, o, d, e⟩ => (b.early a c o d.2 e.2).1), .inr (B.mono fun j ⟨⟨a, b, c⟩, o, d, e⟩ => (b.early a c o d.2 e.2).2.1), fun τ y H => ?_⟩
    have hl := C.low hn ht h1 (o.mono fun _ h => h.le) τ
    rcases H.lt C hl with q | q
    · refine (L0.on τ y H).congr ((B.and q).mono fun j ⟨⟨⟨a, b, c⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a c o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, g1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, g1, (k g).2 ⟨by omega, g2⟩⟩⟩
    · refine (L0.on τ _ hl).congr ((B.and q).mono fun j ⟨⟨⟨a, b, c⟩, o, d, e⟩, q⟩ => ?_)
      have k := (b.early a c o d.2 e.2).2.2 τ
      exact ⟨fun ⟨g, g1, g2⟩ => ⟨g, by exact_mod_cast ((k g).1 g2).1, ((k g).1 g2).2⟩, fun ⟨g, g1, g2⟩ => ⟨g, by omega, (k g).2 ⟨by exact_mod_cast g1, g2⟩⟩⟩
  · exact ⟨L0.act.congr (o.mono fun j h => by rw [h]), L0.tgt.congr (o.mono fun j h => by rw [h]), fun τ y H => (L0.on τ y H).congr (o.mono fun j h => by rw [h])⟩
  · exact .none A ((K.and (hv.and o)).mono fun j ⟨a, b, c⟩ => (a.lies _ b).2 _ c)

theorem Pair.up (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) (hv : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j))
    (hv' : ∀ᶠ j in atTop, Lies (X j) (child n s) (v' j)) (L : Loc X P h m (child n s) .start v) (L' : Loc X P h m (child n s) .start v')
    (p1 : Pair X P h m (child n s) .start v v') (p2 : Pair X P h m (child n s) .start v' v) (ht : IsCut h n t) : Pair X P h m n t v v' := by
  have A := C.alive n hn
  have none : (∀ᶠ j in atTop, ¬ Bd (X j) n (stp X P h m n t j) (v j)) → Pair X P h m n t v v' := fun H _ =>
    .inr ((A.and H).mono fun _ a ⟨_, _, _, b, _⟩ => a.2 (b.bd a.1))
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact none ((K.and hv).mono fun j h k => h.1 _ _ h.2 k)
  have L0 := Loc.up_before C hn hs h1 h2 K hv' L'
  have P0 := Pair.up_before C hn hs h1 h2 K hv hv' L L' p1 p2
  rcases C.cases hn ht h1 with o | o | o
  · intro τ
    have hl := C.low hn ht h1 (o.mono fun _ h => h.le) τ
    refine ((P0 τ).and (L0.on τ _ hl)).congr ?_
    filter_upwards [A, K, hv, hv', o, C.state hn ht, C.state hn h1] with j a b c c' o d e
    have k := (b.early a c o d.2 e.2).2.2 τ
    have k' := (b.early a c' o d.2 e.2).2.2 τ
    constructor
    · rintro ⟨g, g', q, q1, q2⟩
      exact ⟨⟨g, g', q, ((k g).1 q1).2, ((k' g').1 q2).2⟩, g', by exact_mod_cast ((k' g').1 q2).1, ((k' g').1 q2).2⟩
    · rintro ⟨⟨g, g', q, q1, q2⟩, g3, q3, q4⟩
      have := (q2.uniq a q4).2
      exact ⟨g, g', q, (k g).2 ⟨by omega, q1⟩, (k' g').2 ⟨by omega, q2⟩⟩
  · exact fun τ => (P0 τ).congr (o.mono fun j h => by rw [h])
  · exact none ((K.and (hv.and o)).mono fun j ⟨a, b, c⟩ => (a.lies _ b).2 _ c)

end CriticalFK.P1649
