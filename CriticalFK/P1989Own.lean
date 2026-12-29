import CriticalFK.P1989Rim

/-! P1989: labels which belong to a caller (`Own`, `Stand`, `Mine`), and what a child sees of them. Mostly copied from `P1649Own`; the children may be
callers which are kept whole. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

variable (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample)

/-- `v` is a label of the reader `n`: it is on the boundary at one cut, and has a marked place at every cut. -/
def Own (n : S12.Address) (v : ℕ → ℕ) : Prop :=
  (∃ t, IsCut c.key.requests n t ∧ ∀ᶠ j in atTop, Bd (X j) n (stp c Q M X n t j) (v j)) ∧ ∀ t, IsCut c.key.requests n t → Home c Q M X n t v

/-- `v` is no label in the disk of the caller. -/
def Gone (X : ℕ → PalmSample) (n : S12.Address) (v : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, ¬ Lies (X j) n (v j)

/-- `v` stands at a marked place of the rim. -/
def Stand (n : S12.Address) (v : ℕ → ℕ) : Prop := ∃ y, RP c Q M X n y ∧ ∀ᶠ j in atTop, ∃ p : ℕ, (p : ℤ) = y j ∧ Rim (X j) n p (v j)

/-- `v` is a label of the caller `n`, which is a reader or is kept whole. -/
def Mine (n : S12.Address) (v : ℕ → ℕ) : Prop := (readsTarget c n ∧ Own c Q M X n v) ∨ ((n ∈ callers c ∧ ¬ readsTarget c n) ∧ Stand c Q M X n v)

variable {c Q M X} {n : S12.Address} {y y' : ℕ → ℤ} {t u : MosaicTime} {v v' : ℕ → ℕ} {s : ℕ}

theorem Own.of_home (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (H : Home c Q M X n t v)
    (hb : ∀ᶠ j in atTop, Bd (X j) n (stp c Q M X n t j) (v j)) : Own c Q M X n v :=
  ⟨⟨t, ht, hb⟩, fun _ hu => H.move C hn ht hu hb⟩

theorem Loc.none (H : ∀ᶠ j in atTop, Alive (X j) n) (hv : ∀ᶠ j in atTop, ¬ Bd (X j) n (stp c Q M X n t j) (v j)) : Loc c Q M X n t v :=
  ⟨.inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)), .inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)),
    fun _ _ _ => .inr ((H.and hv).mono fun _ h ⟨_, _, k⟩ => h.2 (k.bd h.1))⟩

theorem Gone.loc (C : Ctx c Q M X) (hn : readsTarget c n) (hv : Gone X n v) : Loc c Q M X n t v :=
  .none (C.alive n hn) ((hv.and (C.alive n hn)).mono fun _ h k => h.1 (k.lies h.2))

theorem Home.loc (C : Ctx c Q M X) (hn : readsTarget c n) (H : Home c Q M X n t v) : Loc c Q M X n t v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact .none A H
  · exact ⟨.inl H, .inr ((H.and A).mono fun _ h => h.1.not_t h.2), fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨.inr ((H.and A).mono fun _ h k => k.not_t h.2 h.1), .inl H, fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨.inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_a h'), .inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_t h'), fun s' y' H' => ?_⟩
    by_cases hs : s = s'
    · subst hs
      refine (C.lt (C.caller n hn) H H').congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun ⟨g', h4, h5⟩ => ?_, fun h4 => ⟨g, by omega, h2⟩⟩)
      have := (h2.uniq h3 h5).2; omega
    · exact .inr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ ⟨g', _, h5⟩ => hs (h2.uniq h3 h5).1)

theorem Loc.bd (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (L : Loc c Q M X n t v) :
    Settles fun j => Bd (X j) n (stp c Q M X n t j) (v j) := by
  refine (L.act.or (L.tgt.or ((L.sideS C hn ht .left).or (L.sideS C hn ht .right)))).congr ((C.alive n hn).mono fun j h => ?_)
  rw [bd_iff h]
  refine or_congr_right (or_congr_right ⟨fun ⟨s, h⟩ => ?_, fun h => ?_⟩)
  · cases s
    · exact .inl h
    · exact .inr h
  · rcases h with h | h <;> exact ⟨_, h⟩

/-- **A label with a marked place against any other label.** -/
theorem Home.pair (C : Ctx c Q M X) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) (H : Home c Q M X n t v) (L : Loc c Q M X n t v') :
    Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => h.1 (k.bd h.2)), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => h.1 (k.bd h.2))⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_a h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_t h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨fun s' => ?_, fun s' => ?_⟩ <;> by_cases hs : s = s'
    · subst hs
      refine ((L.sideS C hn ht s).and (L.on s _ (seen_add H 1)).not).congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨?_, ?_⟩)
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

theorem Gone.pair (C : Ctx c Q M X) (hn : readsTarget c n) (H : Gone X n v) : Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v :=
  have A := (C.alive n hn).and H
  ⟨fun _ => .inr (A.mono fun _ h ⟨_, _, _, k, _⟩ => h.2 ((k.bd h.1).lies h.1)), fun _ => .inr (A.mono fun _ h ⟨_, _, _, _, k⟩ => h.2 ((k.bd h.1).lies h.1))⟩

/-! From a caller to its children. -/

theorem Ctx.kid (C : Ctx c Q M X) (hs : child n s ∈ callers c) : ∀ᶠ j in atTop, ∃ d, mosaicCaller (X j) (child n s) = some d :=
  C.known _ hs

theorem Gone.down (C : Ctx c Q M X) (hs : child n s ∈ callers c) (H : Gone X n v) : Gone X (child n s) v :=
  (H.and (C.kid hs)).mono fun _ h k => h.1 (k.up h.2)

/-- What is used of a bridge at a designated jump. -/
structure Cross (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) (s i : ℕ) (σ : F14.Side) (j : ℕ) : Prop where
  before : stp c Q M X n (.beforeJump i) j = birthStep (X j) n s
  after : stp c Q M X n (.afterJump i) j = birthStep (X j) n s + 1
  /-- the length of the rim of the child -/
  size : sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ = sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 +
    rimLen (X j) (child n s)
  rim : ∀ p v, Rim (X j) (child n s) p v ↔ (p : ℤ) < rimLen (X j) (child n s) ∧ On (X j) n (stp c Q M X n (.beforeJump i) j) σ
    (if σ = .left then sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ - 1 - p
      else sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2 + p) v
  lies : ∀ v, Lies (X j) (child n s) v → (∀ l ≤ stp c Q M X n (.beforeJump i) j, Bd (X j) n l v →
    Bd (X j) n (stp c Q M X n (.beforeJump i) j) v ∧ ∃ p, Rim (X j) (child n s) p v) ∧
      ∀ l, stp c Q M X n (.beforeJump i) j < l → ¬ Bd (X j) n l v
  born : ∃ z e k, BornAt (X j) (Q j) c.key.requests (M j) n (child n s) i z e ∧ e.step = .bridge σ k ∧
    (σ = .right → k = sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ - (sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ + 2)) ∧
    (z.frame.sideList σ).length = sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ

theorem Ctx.cross (C : Ctx c Q M X) (hn : readsTarget c n) (hs : child n s ∈ callers c) :
    (∀ᶠ j in atTop, ∀ l v, Lies (X j) (child n s) v → ¬ Bd (X j) n l v) ∨
    ∃ i σ, IsCut c.key.requests n (.beforeJump i) ∧ IsCut c.key.requests n (.afterJump i) ∧ ∀ᶠ j in atTop, Cross c Q M X n s i σ j := by
  rcases C.births n hn s hs with H | ⟨i, σ, h1, h2, H⟩
  · refine .inl ?_
    filter_upwards [H, C.alive n hn, C.kid hs] with j ⟨e, σ, r, h1, h2⟩ h3 h4 l v
    obtain ⟨e', h5, -, h6, -⟩ := child_rel h3 h4
    cases h1.symm.trans h5
    exact h6 σ r h2 l v
  · refine .inr ⟨i, σ, h1, h2, ?_⟩
    filter_upwards [H, C.alive n hn, C.kid hs] with j ⟨a1, a2, z, e, k, a3, a4⟩ h3 h4
    obtain ⟨e', h5, h6, -, h7⟩ := child_rel h3 h4
    have h8 := a3.1.2
    rw [show requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n (.beforeJump i) = birthStep (X j) n s from a1] at h8
    cases h8.symm.trans h5
    obtain ⟨b1, b2, b3, b4⟩ := h7 σ k a4
    obtain ⟨d, hd⟩ := h4
    have hk : rimLen (X j) (child n s) = k := by simp [rimLen, hd, b3 d hd]
    have hz := a3.1.1
    refine ⟨a1, a2, ?_, fun p v => ?_, ?_, z, e, k, a3, a4, fun _ => ?_, ?_⟩
    · rw [a1, a2, b2, hk]; omega
    · rw [b4, a1, a2, b2, hk]
      have : ((p : ℤ) < k) ↔ p < k := by omega
      rw [this]
      refine and_congr_right fun _ => ?_
      split_ifs
      · exact .rfl
      · rw [show sideLen (X j) n (birthStep (X j) n s) σ - k - 2 + 2 = sideLen (X j) n (birthStep (X j) n s) σ - k by omega]
    · rw [a1]; exact h6
    · rw [a1, a2, b2]; omega
    · exact (sideLen_eq hz σ).symm

/-- Readings of the parent are readings of a child which is cut off by a bridge. -/
theorem Cross.pass {i : ℕ} {σ : F14.Side} (K : ∀ᶠ j in atTop, Cross c Q M X n s i σ j) (H : Seen c Q M X n y) : Seen c Q M X (child n s) y :=
  .up (i := i) H (K.mono fun j K => by obtain ⟨z, e, k, h1, h2, -⟩ := K.born; exact ⟨z, e, σ, k, h1, h2⟩)

theorem rim_bd {x : PalmSample} {n : S12.Address} {p w : ℕ} (H : Rim x n p w) : Bd x n 0 w := by
  obtain ⟨c, hc, h⟩ := H
  exact ⟨_, P874.requestState_zero hc, List.mem_of_getElem? h⟩

theorem rim_of_bd {x : PalmSample} {n : S12.Address} {w : ℕ} (H : Bd x n 0 w) : ∃ p, Rim x n p w := by
  obtain ⟨z, hw, e⟩ := H
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 e
  obtain ⟨d, hd⟩ : ∃ d, mosaicCaller x n = some d := by
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hw; exact ⟨d, hd⟩
  cases (P874.requestState_zero hd).symm.trans hw
  exact ⟨p, d, hd, hp⟩

/-- **A label at a marked place of the rim** of a reader has a marked place in the first frame. -/
theorem Stand.home (C : Ctx c Q M X) (hn : readsTarget c n) (H : Stand c Q M X n v) : Home c Q M X n .start v := by
  obtain ⟨y, hy, hv⟩ := H
  have hy := hy.seen hn
  have hk := C.caller n hn
  have F := C.start hn
  have hT := C.target hn
  have hR : Seen c Q M X n fun j => rimLen (X j) n := .rim n
  have hL : Seen c Q M X n fun j => (sideLen (X j) n 0 .left : ℤ) := seen_side hn isCut_start .left
  rcases C.eq hk hy hT with q | q
  · refine .inr (.inr (.inl ((q.and (F.and hv)).mono fun j ⟨q, ⟨H, R, T, S, F⟩, p, e, h⟩ => (F.tgt _).2 ?_)))
    dsimp only at q; rw [F.tgt_eq] at q; rwa [show T = p by omega]
  rcases C.eq hk hy (.source hn) with q1 | q1
  · refine .inr (.inl ((q1.and (F.and hv)).mono fun j ⟨q, ⟨H, R, T, S, F⟩, p, e, h⟩ => (F.act _).2 ?_))
    dsimp only at q; rw [F.src_eq] at q; rwa [show S = p by omega]
  -- the four cases of a place on a side
  have fin : ∀ (σ : F14.Side) (z : ℕ → ℤ), Seen c Q M X n z → (∀ᶠ j in atTop, ∀ (R T S p g : ℕ), rimLen (X j) n = R → targetAt (X j) n = T → R = sideLen (X j) n 0 .left + sideLen (X j) n 0 .right + 2 → (p : ℤ) = y j → p < R →
      ((g < sideLen (X j) n 0 .left ∧ (p < T ∧ g + p + 1 = T ∨ T < p ∧ g + p + 1 = R + T)) → σ = .left ∧ (g : ℤ) = z j) ∧
      ((g < sideLen (X j) n 0 .right ∧ (T < p ∧ p = T + 1 + g ∨ p < T ∧ p + R = T + 1 + g)) → σ = .right ∧ (g : ℤ) = z j)) → Home c Q M X n .start v := by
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
  rcases C.lt hk hy hT with h1 | h1
  · have hz := seen_add (hT.sub hy) (-1)
    rcases C.lt hk hz hL with h2 | h2
    · refine fin .left _ hz ((h1.and h2).mono fun j ⟨h1, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => ⟨rfl, by omega⟩, fun h => by omega⟩
    · refine fin .right _ (seen_add (hR.sub (hT.sub hy)) (-1)) ((h1.and h2).mono fun j ⟨h1, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => by omega, fun h => ⟨rfl, by omega⟩⟩
  · have hz := seen_add ((seen_plus hR hT).sub hy) (-1)
    rcases C.lt hk hz hL with h2 | h2
    · refine fin .left _ hz ((h1.and (q.and h2)).mono fun j ⟨h1, q, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => ⟨rfl, by omega⟩, fun h => by omega⟩
    · refine fin .right _ (seen_add (hy.sub hT) (-1)) ((h1.and (q.and h2)).mono fun j ⟨h1, q, h2⟩ R T S p g e1 e2 e3 e4 e5 => ?_)
      exact ⟨fun h => by omega, fun h => ⟨rfl, by omega⟩⟩

theorem Stand.mine (C : Ctx c Q M X) (hn : n ∈ callers c) (H : Stand c Q M X n v) : Mine c Q M X n v := by
  by_cases hr : readsTarget c n
  · obtain ⟨y, _, hv⟩ := id H
    exact .inl ⟨hr, .of_home C hr isCut_start (H.home C hr) (hv.mono fun j ⟨p, _, h⟩ => rim_bd h)⟩
  · exact .inr ⟨⟨hn, hr⟩, H⟩

/-- **The labels of a reader at a child**: labels of the child, or not there at all. -/
theorem Own.down (C : Ctx c Q M X) (hn : readsTarget c n) (hs : child n s ∈ callers c) (H : Own c Q M X n v) :
    Mine c Q M X (child n s) v ∨ Gone X (child n s) v := by
  obtain ⟨⟨t, ht, hb⟩, H⟩ := H
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact .inr ((K.and hb).mono fun j h k => h.1 _ _ k h.2)
  have A := C.alive n hn
  rcases C.order n hn _ _ h1 ht with o | o
  · exact .inr ((K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => (h.lies _ k).2 _ o hb)
  have B : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j) → ∃ p, Rim (X j) (child n s) p (v j) :=
    (K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => ((h.lies _ k).1 _ (not_lt.1 o) hb).2
  have bad : (∀ᶠ j in atTop, ∀ g, ¬ On (X j) n (stp c Q M X n (.beforeJump i) j) σ g (v j)) → Gone X (child n s) v := fun hh =>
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
  have ha := seen_side (Q := Q) (M := M) (X := X) hn h2 σ'
  have hb := seen_side (Q := Q) (M := M) (X := X) hn h1 σ'
  rcases C.lt (C.caller n hn) G (seen_add ha 2) with q | q
  · refine .inr ?_
    filter_upwards [q, G1, B, K, A] with j q ⟨g, a, b⟩ B K A k
    obtain ⟨p, hp⟩ := B k
    obtain ⟨h3, h4⟩ := (K.rim _ _).1 hp
    have h5 := (b.uniq A h4).2
    have h6 := K.size
    split_ifs at h5 <;> omega
  · refine .inl (Stand.mine C hs ⟨fun j => if σ' = .left then sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ' - 1 - y j
        else y j - (sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ' + 2), .inl ?_, ?_⟩)
    · refine Cross.pass K ?_
      by_cases hh : σ' = .left
      · exact seen_of (seen_add (hb.sub G) (-1)) (.of_forall fun j => by simp only [hh, ite_true]; ring)
      · exact seen_of (seen_add (G.sub ha) (-2)) (.of_forall fun j => by simp only [hh, ite_false]; ring)
    · filter_upwards [G1, K, q] with j ⟨g, a, b⟩ K q
      have hl := b.len
      have hz := K.size
      split_ifs with hh
      · refine ⟨sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ' - 1 - g, by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_left hh, show sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ' - 1 - (sideLen (X j) n (stp c Q M X n (.beforeJump i) j) σ' - 1 - g) = g by omega]
        exact b
      · refine ⟨g - (sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ' + 2), by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_right hh, show sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ' + 2 + (g - (sideLen (X j) n (stp c Q M X n (.afterJump i) j) σ' + 2)) = g by omega]
        exact b

end CriticalFK.P1989
