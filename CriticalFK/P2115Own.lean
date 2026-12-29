import CriticalFK.P2115Rim
import CriticalFK.P1989Own

/-! P2115: labels which belong to a caller (`Own`, `Stand`, `Mine`), and what a child sees of them. Mostly copied from `P1649Own`; the children may be
callers which are kept whole. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd rim_of_bd)

variable (W : World)

/-- `v` is a label of the reader `n`: it is on the boundary at one cut, and has a marked place at every cut. -/
def Own (n : W.ι → S12.Address) (v : W.ι → ℕ) : Prop :=
  (∃ t, W.Cut n t ∧ ∀ᶠ j in W.F, Bd (W.x j) (n j) (t j) (v j)) ∧ ∀ t, W.Cut n t → Home W n t v

/-- `v` is no label in the disk of the caller. -/
def Gone (n : W.ι → S12.Address) (v : W.ι → ℕ) : Prop := ∀ᶠ j in W.F, ¬ Lies (W.x j) (n j) (v j)

/-- `v` stands at a marked place of the rim. -/
def Stand (n : W.ι → S12.Address) (v : W.ι → ℕ) : Prop := ∃ y, W.RP n y ∧ ∀ᶠ j in W.F, ∃ p : ℕ, (p : ℤ) = y j ∧ Rim (W.x j) (n j) p (v j)

/-- `v` is a label of the caller `n`, which is a reader or is kept whole. -/
def Mine (n : W.ι → S12.Address) (v : W.ι → ℕ) : Prop := (W.Rd n ∧ Own W n v) ∨ ((W.Cal n ∧ ¬ W.Rd n) ∧ Stand W n v)

variable {W} {n : W.ι → S12.Address} {y y' : W.ι → ℤ} {t u : W.ι → ℕ} {v v' : W.ι → ℕ} {s : W.ι → ℕ}

theorem Own.of_home (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (H : Home W n t v)
    (hb : ∀ᶠ j in W.F, Bd (W.x j) (n j) (t j) (v j)) : Own W n v :=
  ⟨⟨t, ht, hb⟩, fun _ hu => H.move C hn ht hu hb⟩

theorem Loc.none (H : ∀ᶠ j in W.F, Alive (W.x j) (n j)) (hv : ∀ᶠ j in W.F, ¬ Bd (W.x j) (n j) (t j) (v j)) : Loc W n t v :=
  ⟨.inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)), .inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)),
    fun _ _ _ => .inr ((H.and hv).mono fun _ h ⟨_, _, k⟩ => h.2 (k.bd h.1))⟩

theorem Gone.loc (C : Ctx W) (hn : W.Rd n) (hv : Gone W n v) : Loc W n t v :=
  .none (C.alive n hn) ((hv.and (C.alive n hn)).mono fun _ h k => h.1 (k.lies h.2))

theorem Home.loc (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (H : Home W n t v) : Loc W n t v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact .none A H
  · exact ⟨.inl H, .inr ((H.and A).mono fun _ h => h.1.not_t h.2), fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨.inr ((H.and A).mono fun _ h k => k.not_t h.2 h.1), .inl H, fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨.inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_a h'), .inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_t h'), fun s' y' H' => ?_⟩
    by_cases hs : s = s'
    · subst hs
      refine (C.hp_lt hn ht H H').congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun ⟨g', h4, h5⟩ => ?_, fun h4 => ⟨g, by omega, h2⟩⟩)
      have := (h2.uniq h3 h5).2; omega
    · exact .inr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ ⟨g', _, h5⟩ => hs (h2.uniq h3 h5).1)

theorem Loc.bd (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (L : Loc W n t v) :
    Settles W.F fun j => Bd (W.x j) (n j) (t j) (v j) := by
  refine (L.act.or (L.tgt.or ((L.sideS C hn ht .left).or (L.sideS C hn ht .right)))).congr ((C.alive n hn).mono fun j h => ?_)
  rw [bd_iff h]
  refine or_congr_right (or_congr_right ⟨fun ⟨s, h⟩ => ?_, fun h => ?_⟩)
  · cases s
    · exact .inl h
    · exact .inr h
  · rcases h with h | h <;> exact ⟨_, h⟩

/-- **A label with a marked place against any other label.** -/
theorem Home.pair (C : Ctx W) (hn : W.Rd n) (ht : W.Cut n t) (H : Home W n t v) (L : Loc W n t v') :
    Pair W n t v v' ∧ Pair W n t v' v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => h.1 (k.bd h.2)), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => h.1 (k.bd h.2))⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_a h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_t h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨fun s' => ?_, fun s' => ?_⟩ <;> by_cases hs : s = s'
    · subst hs
      refine ((L.sideS C hn ht s).and (L.on s _ (C.hp_add H 1)).not).congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨?_, ?_⟩)
      · rintro ⟨g1, g2, h4, h5, h6⟩
        have := (h2.uniq h3 h5).2
        exact ⟨⟨g2, h6⟩, fun ⟨g3, h7, h8⟩ => by have := (h6.uniq h3 h8).2; omega⟩
      · rintro ⟨⟨g2, h6⟩, h7⟩
        exact ⟨g, g2, by by_contra h8; exact h7 ⟨g2, by omega, h6⟩, h2, h6⟩
    · exact .inr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ ⟨_, _, _, h5, _⟩ => hs (h2.uniq h3 h5).1)
    · subst hs
      refine (L.on s _ H).congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨?_, ?_⟩)
      · rintro ⟨g1, g2, h4, h5, h6⟩
        have := (h2.uniq h3 h6).2
        exact ⟨g1, by omega, h5⟩
      · rintro ⟨g1, h4, h5⟩; exact ⟨g1, g, by omega, h5, h2⟩
    · exact .inr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ ⟨_, _, _, _, h5⟩ => hs (h2.uniq h3 h5).1)

theorem Gone.pair (C : Ctx W) (hn : W.Rd n) (H : Gone W n v) : Pair W n t v v' ∧ Pair W n t v' v :=
  have A := (C.alive n hn).and H
  ⟨fun _ => .inr (A.mono fun _ h ⟨_, _, _, k, _⟩ => h.2 ((k.bd h.1).lies h.1)), fun _ => .inr (A.mono fun _ h ⟨_, _, _, _, k⟩ => h.2 ((k.bd h.1).lies h.1))⟩

/-! From a caller to its children. -/

theorem Ctx.kids (C : Ctx W) (hs : W.Cal (kid n s)) : ∀ᶠ j in W.F, ∃ d, mosaicCaller (W.x j) (kid n s j) = some d :=
  C.known _ hs

theorem Gone.down (C : Ctx W) (hs : W.Cal (kid n s)) (H : Gone W n v) : Gone W (kid n s) v :=
  (H.and (C.kids hs)).mono fun _ h k => h.1 (k.up h.2)

/-- What is used of a bridge at a designated jump. -/
structure Cross (W : World) (n : W.ι → S12.Address) (s : W.ι → ℕ) (t1 t2 : W.ι → ℕ) (σ : F14.Side) (j : W.ι) : Prop where
  before : t1 j = birthStep (W.x j) (n j) (s j)
  after : t2 j = birthStep (W.x j) (n j) (s j) + 1
  /-- the length of the rim of the child -/
  size : sideLen (W.x j) (n j) (t1 j) σ = sideLen (W.x j) (n j) (t2 j) σ + 2 + rimLen (W.x j) (kid n s j)
  rim : ∀ p v, Rim (W.x j) (kid n s j) p v ↔ (p : ℤ) < rimLen (W.x j) (kid n s j) ∧ On (W.x j) (n j) (t1 j) σ
    (if σ = .left then sideLen (W.x j) (n j) (t1 j) σ - 1 - p else sideLen (W.x j) (n j) (t2 j) σ + 2 + p) v
  lies : ∀ v, Lies (W.x j) (kid n s j) v → (∀ l ≤ t1 j, Bd (W.x j) (n j) l v →
    Bd (W.x j) (n j) (t1 j) v ∧ ∃ p, Rim (W.x j) (kid n s j) p v) ∧
      ∀ l, t1 j < l → ¬ Bd (W.x j) (n j) l v
  low : P965.low (W.x j) (n j) (t1 j) (t2 j) σ = sideLen (W.x j) (n j) (t2 j) σ

/-- Marked heights of the parent on the arc which is cut off are marked places of the rim of the child. -/
def Pass (W : World) (n : W.ι → S12.Address) (s : W.ι → ℕ) (t1 t2 : W.ι → ℕ) (σ : F14.Side) : Prop :=
  ∀ y, W.HP n σ t1 y → (∀ᶠ j in W.F, (sideLen (W.x j) (n j) (t2 j) σ : ℤ) + 2 ≤ y j ∧ y j ≤ sideLen (W.x j) (n j) (t1 j) σ) →
    W.RP (kid n s) fun j => if σ = .left then sideLen (W.x j) (n j) (t1 j) σ - 1 - y j else y j - (sideLen (W.x j) (n j) (t2 j) σ + 2)

theorem low_step {x : PalmSample} {n : S12.Address} {l : ℕ} {σ : F14.Side} (h : sideLen x n (l + 1) σ ≤ sideLen x n l σ) : P965.low x n l (l + 1) σ = sideLen x n (l + 1) σ := by
  refine le_antisymm (low_le (Nat.le_succ l) le_rfl σ) (le_csInf ⟨_, l, le_rfl, Nat.le_succ l, rfl⟩ ?_)
  rintro k ⟨i, h1, h2, rfl⟩
  rcases (by omega : i = l ∨ i = l + 1) with rfl | rfl
  · exact h
  · exact le_rfl

theorem Ctx.cross (C : Ctx W) (hn : W.Rd n) (hs : W.Cal (kid n s)) :
    (∀ᶠ j in W.F, ∀ l v, Lies (W.x j) (kid n s j) v → ¬ Bd (W.x j) (n j) l v) ∨
    ∃ t1 t2 σ, W.Cut n t1 ∧ W.Cut n t2 ∧ (∀ᶠ j in W.F, Cross W n s t1 t2 σ j) ∧ Pass W n s t1 t2 σ := by
  rcases C.births n hn s hs with H | ⟨t1, t2, σ, h1, h2, H, P⟩
  · refine .inl ?_
    filter_upwards [H, C.alive n hn, C.kids hs] with j ⟨e, σ, r, h1, h2⟩ h3 h4 l v
    obtain ⟨e', h5, -, h6, -⟩ := child_rel h3 h4
    cases h1.symm.trans h5
    exact h6 σ r h2 l v
  · refine .inr ⟨t1, t2, σ, h1, h2, ?_, P⟩
    filter_upwards [H, C.alive n hn, C.kids hs] with j ⟨a1, a2, e, k, a3, a4⟩ h3 h4
    obtain ⟨e', h5, h6, -, h7⟩ := child_rel h3 h4
    cases a3.symm.trans h5
    obtain ⟨b1, b2, b3, b4⟩ := h7 σ k a4
    obtain ⟨d, hd⟩ := h4
    have hk : rimLen (W.x j) (kid n s j) = k := by
      have hd' : mosaicCaller (W.x j) (kid n s j) = some d := hd
      rw [rimLen, hd']; exact congrArg _ (b3 d hd)
    refine ⟨a1, a2, ?_, fun p v => ?_, ?_, ?_⟩
    · rw [a1, a2, b2, hk]; omega
    · rw [kid, b4, a1, a2, b2, ← kid, hk]
      have : ((p : ℤ) < k) ↔ p < k := by omega
      rw [this]
      refine and_congr_right fun _ => ?_
      split_ifs
      · exact .rfl
      · rw [show sideLen (W.x j) (n j) (birthStep (W.x j) (n j) (s j)) σ - k - 2 + 2 = sideLen (W.x j) (n j) (birthStep (W.x j) (n j) (s j)) σ - k by omega]
    · rw [a1]; exact h6
    · rw [a1, a2]; exact low_step (by omega)

/-- **A label at a marked place of the rim** of a reader has a marked place in the first frame. -/
theorem Stand.home (C : Ctx W) (hn : W.Rd n) (H : Stand W n v) : Home W n (fun _ => 0) v := by
  obtain ⟨y, hy, hv⟩ := H
  have hk := C.caller n hn
  have F := C.first hn
  have hT := C.rp_tgt hn
  have h0 : W.Cut n fun _ => 0 := C.start n hn
  have hL := C.hp_side hn h0 .left
  have b : ∀ᶠ j in W.F, 0 ≤ y j ∧ y j < rimLen (W.x j) (n j) := hv.mono fun j ⟨p, e, h⟩ => ⟨by omega, e ▸ rim_len h⟩
  rcases C.rp_eq hk hy hT with q | q
  · refine .inr (.inr (.inl ((q.and (F.and hv)).mono fun j ⟨q, ⟨H, R, T, S, F⟩, p, e, h⟩ => (F.tgt _).2 ?_)))
    dsimp only at q; rw [F.tgt_eq] at q; rwa [show T = p by omega]
  rcases C.rp_eq hk hy (C.rp_src hn) with q1 | q1
  · refine .inr (.inl ((q1.and (F.and hv)).mono fun j ⟨q, ⟨H, R, T, S, F⟩, p, e, h⟩ => (F.act _).2 ?_))
    dsimp only at q; rw [F.src_eq] at q; rwa [show S = p by omega]
  -- the four cases of a place on a side
  have fin : ∀ (σ : F14.Side) (z : W.ι → ℤ), W.HP n σ (fun _ => 0) z → (∀ᶠ j in W.F, ∀ (R T S p g : ℕ), rimLen (W.x j) (n j) = R → targetAt (W.x j) (n j) = T → R = sideLen (W.x j) (n j) 0 .left + sideLen (W.x j) (n j) 0 .right + 2 → (p : ℤ) = y j → p < R →
      ((g < sideLen (W.x j) (n j) 0 .left ∧ (p < T ∧ g + p + 1 = T ∨ T < p ∧ g + p + 1 = R + T)) → σ = .left ∧ (g : ℤ) = z j) ∧
      ((g < sideLen (W.x j) (n j) 0 .right ∧ (T < p ∧ p = T + 1 + g ∨ p < T ∧ p + R = T + 1 + g)) → σ = .right ∧ (g : ℤ) = z j)) → Home W n (fun _ => 0) v := by
    intro σ z hz e
    refine .inr (.inr (.inr ⟨σ, z, hz, ?_⟩))
    filter_upwards [e, q, q1, F, hv] with j e q q1 ⟨H, R, T, S, F⟩ ⟨p, a, h⟩
    rw [F.tgt_eq] at q; rw [F.src_eq] at q1
    have e := fun g => e R T S p g F.rim_eq F.tgt_eq F.len a (F.lt h)
    rcases F.place h with ⟨a', b⟩ | ⟨a', b⟩ | ⟨g, a', b, d⟩ | ⟨g, a', b, d⟩
    · omega
    · omega
    · obtain ⟨hσ, e⟩ := (e g).1 ⟨b, d⟩; exact ⟨g, e, hσ ▸ a'⟩
    · obtain ⟨hσ, e⟩ := (e g).2 ⟨b, d⟩; exact ⟨g, e, hσ ▸ a'⟩
  rcases C.rp_lt hk hy hT with h1 | h1
  · have hz := C.hp_left hn hy ((h1.and b).mono fun j h => ⟨h.2.1, h.1⟩)
    rcases C.hp_lt hn h0 hz hL with h2 | h2
    · refine fin .left _ hz ((h1.and h2).mono fun j ⟨h1, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => ⟨rfl, by omega⟩, fun h => by omega⟩
    · refine fin .right _ (C.hp_right' hn hy ((h1.and b).mono fun j h => ⟨h.2.1, h.1⟩)) ((h1.and h2).mono fun j ⟨h1, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => by omega, fun h => ⟨rfl, by omega⟩⟩
  · have h3 : ∀ᶠ j in W.F, targetAt (W.x j) (n j) < y j ∧ y j < rimLen (W.x j) (n j) := (h1.and (q.and b)).mono fun j ⟨h1, q, h⟩ => ⟨by omega, h.2⟩
    have hz := C.hp_left' hn hy h3
    rcases C.hp_lt hn h0 hz hL with h2 | h2
    · refine fin .left _ hz ((h1.and (q.and h2)).mono fun j ⟨h1, q, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => ⟨rfl, by omega⟩, fun h => by omega⟩
    · refine fin .right _ (C.hp_right hn hy (h3.mono fun j h => ⟨h.1, h.2.le⟩)) ((h1.and (q.and h2)).mono fun j ⟨h1, q, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => by omega, fun h => ⟨rfl, by omega⟩⟩

theorem Stand.mine (C : Ctx W) (hn : W.Cal n) (H : Stand W n v) : Mine W n v := by
  by_cases hr : W.Rd n
  · obtain ⟨y, _, hv⟩ := id H
    exact .inl ⟨hr, .of_home C hr (C.start n hr) (H.home C hr) (hv.mono fun j ⟨p, _, h⟩ => rim_bd h)⟩
  · exact .inr ⟨⟨hn, hr⟩, H⟩

/-- **The labels of a reader at a child**: labels of the child, or not there at all. -/
theorem Own.down (C : Ctx W) (hn : W.Rd n) (hs : W.Cal (kid n s)) (H : Own W n v) :
    Mine W (kid n s) v ∨ Gone W (kid n s) v := by
  obtain ⟨⟨t, ht, hb⟩, H⟩ := H
  rcases C.cross hn hs with K | ⟨t1, t2, σ, h1, h2, K, P⟩
  · exact .inr ((K.and hb).mono fun j h k => h.1 _ _ k h.2)
  have A := C.alive n hn
  rcases C.order n hn _ _ h1 ht with o | o
  · exact .inr ((K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => (h.lies _ k).2 _ o hb)
  have B : ∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j) → ∃ p, Rim (W.x j) (kid n s j) p (v j) :=
    (K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => ((h.lies _ k).1 _ (not_lt.1 o) hb).2
  have bad : (∀ᶠ j in W.F, ∀ g, ¬ On (W.x j) (n j) (t1 j) σ g (v j)) → Gone W (kid n s) v := fun hh =>
    (hh.and (B.and K)).mono fun j ⟨a, b, c⟩ k => by
      obtain ⟨p, hp⟩ := b k
      exact a _ ((c.rim _ _).1 hp).2
  rcases H _ h1 with G | G | G | ⟨σ', y, G, G1⟩
  · exact .inr (bad ((G.and A).mono fun j h g k => h.1 (k.bd h.2)))
  · exact .inr (bad ((G.and A).mono fun j h g k => k.not_a h.2 h.1))
  · exact .inr (bad ((G.and A).mono fun j h g k => k.not_t h.2 h.1))
  by_cases hσ : σ' = σ
  swap
  · exact .inr (bad ((G1.and A).mono fun j ⟨⟨g, _, h⟩, h'⟩ g' k => hσ (h.uniq h' k).1))
  subst hσ
  have ha : W.HP n σ' t1 fun j => (sideLen (W.x j) (n j) (t2 j) σ' : ℤ) :=
    C.hp_congr (C.hp_low (s := σ') hn h1 h2 (K.mono fun j K => by rw [K.before, K.after]; omega)).1 (K.mono fun j K => by rw [K.low])
  rcases C.hp_lt hn h1 G (C.hp_add ha 2) with q | q
  · refine .inr ?_
    filter_upwards [q, G1, B, K, A] with j q ⟨g, a, b⟩ B K A k
    obtain ⟨p, hp⟩ := B k
    obtain ⟨h3, h4⟩ := (K.rim _ _).1 hp
    have h5 := (b.uniq A h4).2
    have h6 := K.size
    split_ifs at h5 <;> omega
  · refine .inl (Stand.mine C hs ⟨_, P y G ?_, ?_⟩)
    · filter_upwards [G1, q] with j ⟨g, a, b⟩ q
      have := b.len; omega
    · filter_upwards [G1, K, q] with j ⟨g, a, b⟩ K q
      have hl := b.len
      have hz := K.size
      split_ifs with hh
      · refine ⟨sideLen (W.x j) (n j) (t1 j) σ' - 1 - g, by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_left hh, show sideLen (W.x j) (n j) (t1 j) σ' - 1 - (sideLen (W.x j) (n j) (t1 j) σ' - 1 - g) = g by omega]
        exact b
      · refine ⟨g - (sideLen (W.x j) (n j) (t2 j) σ' + 2), by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_right hh, show sideLen (W.x j) (n j) (t2 j) σ' + 2 + (g - (sideLen (W.x j) (n j) (t2 j) σ' + 2)) = g by omega]
        exact b

end CriticalFK.P2115
