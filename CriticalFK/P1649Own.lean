import CriticalFK.P1649Loc

/-! P1649: labels which belong to a caller, and what a child sees of them. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

variable (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks)

/-- `v` is a label of the caller `n`: it is on the boundary at one cut, and has a marked place at every cut. -/
def Own (n : S12.Address) (v : ℕ → ℕ) : Prop :=
  (∃ t, IsCut h n t ∧ ∀ᶠ j in atTop, Bd (X j) n (stp X P h m n t j) (v j)) ∧ ∀ t, IsCut h n t → Home X P h m n t v

/-- `v` is no label in the disk of the caller. -/
def Gone (n : S12.Address) (v : ℕ → ℕ) : Prop := ∀ᶠ j in atTop, ¬ Lies (X j) n (v j)

/-- What settles for a label at a cut, whether its own place is marked or not. -/
structure Loc (n : S12.Address) (t : MosaicTime) (v : ℕ → ℕ) : Prop where
  act : Settles fun j => IsA (X j) n (stp X P h m n t j) (v j)
  tgt : Settles fun j => IsT (X j) n (stp X P h m n t j) (v j)
  on : ∀ s y, Hgt X P h m n s y → Settles fun j => ∃ g : ℕ, (g : ℤ) < y j ∧ On (X j) n (stp X P h m n t j) s g (v j)

/-- The order of two labels on each side settles. -/
def Pair (n : S12.Address) (t : MosaicTime) (v v' : ℕ → ℕ) : Prop := ∀ s, Settles fun j =>
  ∃ g g', g < g' ∧ On (X j) n (stp X P h m n t j) s g (v j) ∧ On (X j) n (stp X P h m n t j) s g' (v' j)

variable {X P h m} {N : Set S12.Address} {n : S12.Address} {y y' : ℕ → ℤ} {t u : MosaicTime} {v v' : ℕ → ℕ} {s : ℕ}

theorem Own.of_home (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (H : Home X P h m n t v)
    (hb : ∀ᶠ j in atTop, Bd (X j) n (stp X P h m n t j) (v j)) : Own X P h m n v :=
  ⟨⟨t, ht, hb⟩, fun _ hu => H.move C hn ht hu hb⟩

theorem Loc.none (H : ∀ᶠ j in atTop, Alive (X j) n) (hv : ∀ᶠ j in atTop, ¬ Bd (X j) n (stp X P h m n t j) (v j)) : Loc X P h m n t v :=
  ⟨.inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)), .inr ((H.and hv).mono fun _ h k => h.2 (k.bd h.1)),
    fun _ _ _ => .inr ((H.and hv).mono fun _ h ⟨_, _, k⟩ => h.2 (k.bd h.1))⟩

theorem Gone.loc (C : Ctx X P h m N) (hn : n ∈ N) (hv : Gone X n v) : Loc X P h m n t v :=
  .none (C.alive n hn) ((hv.and (C.alive n hn)).mono fun _ h k => h.1 (k.lies h.2))

theorem Home.loc (C : Ctx X P h m N) (hn : n ∈ N) (H : Home X P h m n t v) : Loc X P h m n t v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact .none A H
  · exact ⟨.inl H, .inr ((H.and A).mono fun _ h => h.1.not_t h.2), fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨.inr ((H.and A).mono fun _ h k => k.not_t h.2 h.1), .inl H, fun _ _ _ => .inr ((H.and A).mono fun _ h ⟨_, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨.inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_a h'), .inr ((H1.and A).mono fun _ ⟨⟨_, _, h⟩, h'⟩ => h.not_t h'), fun s' y' H' => ?_⟩
    by_cases hs : s = s'
    · subst hs
      refine (H.lt C H').congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun ⟨g', h4, h5⟩ => ?_, fun h4 => ⟨g, by omega, h2⟩⟩)
      have := (h2.uniq h3 h5).2; omega
    · exact .inr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ ⟨g', _, h5⟩ => hs (h2.uniq h3 h5).1)

/-- Whether a label is on a side settles. -/
theorem Loc.side (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (L : Loc X P h m n t v) (s : F14.Side) :
    Settles fun j => ∃ g, On (X j) n (stp X P h m n t j) s g (v j) :=
  (L.on s _ (C.side hn ht s)).congr (.of_forall fun j => ⟨fun ⟨g, h⟩ => ⟨g, by exact_mod_cast h.len, h⟩, fun ⟨g, _, h⟩ => ⟨g, h⟩⟩)

theorem Loc.bd (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (L : Loc X P h m n t v) :
    Settles fun j => Bd (X j) n (stp X P h m n t j) (v j) := by
  refine (L.act.or (L.tgt.or ((L.side C hn ht .left).or (L.side C hn ht .right)))).congr ((C.alive n hn).mono fun j h => ?_)
  rw [bd_iff h]
  refine or_congr_right (or_congr_right ⟨fun ⟨s, h⟩ => ?_, fun h => ?_⟩)
  · cases s
    · exact .inl h
    · exact .inr h
  · rcases h with h | h <;> exact ⟨_, h⟩

/-- **A label with a marked place against any other label.** -/
theorem Home.pair (C : Ctx X P h m N) (hn : n ∈ N) (ht : IsCut h n t) (H : Home X P h m n t v) (L : Loc X P h m n t v') :
    Pair X P h m n t v v' ∧ Pair X P h m n t v' v := by
  have A := C.alive n hn
  rcases H with H | H | H | ⟨s, y, H, H1⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => h.1 (k.bd h.2)), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => h.1 (k.bd h.2))⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_a h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_a h.2 h.1)⟩
  · exact ⟨fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, k, _⟩ => k.not_t h.2 h.1), fun _ => .inr ((H.and A).mono fun _ h ⟨_, _, _, _, k⟩ => k.not_t h.2 h.1)⟩
  · refine ⟨fun s' => ?_, fun s' => ?_⟩ <;> by_cases hs : s = s'
    · subst hs
      refine ((L.side C hn ht s).and (L.on s _ (H.add 1)).not).congr ((H1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨?_, ?_⟩)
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

theorem Gone.pair (C : Ctx X P h m N) (hn : n ∈ N) (H : Gone X n v) : Pair X P h m n t v v' ∧ Pair X P h m n t v' v :=
  have A := (C.alive n hn).and H
  ⟨fun _ => .inr (A.mono fun _ h ⟨_, _, _, k, _⟩ => h.2 ((k.bd h.1).lies h.1)), fun _ => .inr (A.mono fun _ h ⟨_, _, _, _, k⟩ => h.2 ((k.bd h.1).lies h.1))⟩

/-! From a caller to its children. -/

theorem Ctx.kid (C : Ctx X P h m N) (hs : child n s ∈ N) : ∀ᶠ j in atTop, ∃ d, mosaicCaller (X j) (child n s) = some d :=
  (C.alive _ hs).mono fun _ h => h.1

theorem Gone.down (C : Ctx X P h m N) (hs : child n s ∈ N) (H : Gone X n v) : Gone X (child n s) v :=
  (H.and (C.kid hs)).mono fun _ h k => h.1 (k.up h.2)

/-- What is used of a bridge at a designated jump. -/
structure Cross (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s i : ℕ) (σ : F14.Side) (j : ℕ) : Prop where
  before : stp X P h m n (.beforeJump i) j = birthStep (X j) n s
  after : stp X P h m n (.afterJump i) j = birthStep (X j) n s + 1
  /-- the length of the rim of the child -/
  size : sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ = sideLen (X j) n (stp X P h m n (.afterJump i) j) σ + 2 +
    rimLen (X j) (child n s)
  rim : ∀ p v, Rim (X j) (child n s) p v ↔ (p : ℤ) < rimLen (X j) (child n s) ∧ On (X j) n (stp X P h m n (.beforeJump i) j) σ
    (if σ = .left then sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ - 1 - p
      else sideLen (X j) n (stp X P h m n (.afterJump i) j) σ + 2 + p) v
  lies : ∀ v, Lies (X j) (child n s) v → (∀ l ≤ stp X P h m n (.beforeJump i) j, Bd (X j) n l v →
    Bd (X j) n (stp X P h m n (.beforeJump i) j) v ∧ ∃ p, Rim (X j) (child n s) p v) ∧
      ∀ l, stp X P h m n (.beforeJump i) j < l → ¬ Bd (X j) n l v
  born : ∃ z e k, BornAt (X j) (P j) h m n (child n s) i z e ∧ e.step = .bridge σ k ∧
    (σ = .right → k = sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ - (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ + 2)) ∧
    (z.frame.sideList σ).length = sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ

theorem Ctx.cross (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) :
    (∀ᶠ j in atTop, ∀ l v, Lies (X j) (child n s) v → ¬ Bd (X j) n l v) ∨
    ∃ i σ, IsCut h n (.beforeJump i) ∧ IsCut h n (.afterJump i) ∧ ∀ᶠ j in atTop, Cross X P h m n s i σ j := by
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
    rw [show requestStep (X j) (P j) (mosaicRequests h) m n (.beforeJump i) = birthStep (X j) n s from a1] at h8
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

/-- **Marked heights become marked places of the rim of the child.** -/
theorem Cross.image {i : ℕ} {σ : F14.Side} (hi : IsCut h n (.beforeJump i)) (hC : ∀ᶠ j in atTop, Cross X P h m n s i σ j) (H : Hgt X P h m n σ y) (hy : Tendsto y atTop atTop)
    {K : ℤ} (h1 : ∀ᶠ j in atTop, (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ : ℤ) - K ≤ y j)
    (h2 : ∀ᶠ j in atTop, y j ≤ sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ + K) :
    RimM X P h m (child n s) fun j => if σ = .left then sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ - 1 - y j
      else y j - (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ + 2) := by
  obtain ⟨y0, c, h3, h4⟩ : ∃ y0 c, Mark X P h m n (some σ) y0 ∧ ∀ᶠ j in atTop, y j = y0 j + c := by
    rcases H with ⟨a, H⟩ | ⟨-, y0, c, h3, h4⟩
    · obtain ⟨j, h5, h6⟩ := (H.and (hy.eventually_gt_atTop a)).exists
      exact absurd h5 h6.ne'
    · exact ⟨y0, c, h3, h4⟩
  cases σ with
  | left =>
    refine ⟨_, -c, .born_left (i := i) (b := fun j => sideLen (X j) n (stp X P h m n (.beforeJump i) j) .left) hi h3
      (hC.mono fun j K => ?_), h4.mono fun j h => ?_, |K| + 2, ?_⟩
    · obtain ⟨z, e, k, b1, b2, -, b3⟩ := K.born
      exact ⟨z, e, k, b1, b2, b3.symm⟩
    · simp only [ite_true]; rw [h]; ring
    · filter_upwards [h1, h2, hC] with j a b c
      have := c.size; have := le_abs_self K; have := neg_abs_le K
      simp only [ite_true]; constructor <;> omega
  | right =>
    refine ⟨_, c, .born_right (i := i) (b := fun j => sideLen (X j) n (stp X P h m n (.beforeJump i) j) .right)
      (k := fun j => sideLen (X j) n (stp X P h m n (.beforeJump i) j) .right - (sideLen (X j) n (stp X P h m n (.afterJump i) j) .right + 2)) hi h3
      (hC.mono fun j K => ?_), (h4.and hC).mono fun j ⟨h, K⟩ => ?_, |K| + 2, ?_⟩
    · obtain ⟨z, e, k, b1, b2, b4, b3⟩ := K.born
      exact ⟨z, e, b1, by rw [← b4 rfl]; exact b2, b3.symm⟩
    · have := K.size
      have : 0 ≤ rimLen (X j) (child n s) := by unfold rimLen; cases mosaicCaller (X j) (child n s) <;> simp
      simp only [reduceCtorEq, ite_false]; rw [h]; omega
    · filter_upwards [h1, h2, hC] with j a b c
      have := c.size; have := le_abs_self K; have := neg_abs_le K
      simp only [reduceCtorEq, ite_false]; constructor <;> omega

theorem Rim.bd {x : PalmSample} {n : S12.Address} {p w : ℕ} (H : Rim x n p w) : Bd x n 0 w := by
  obtain ⟨c, hc, h⟩ := H
  exact ⟨_, P874.requestState_zero hc, List.mem_of_getElem? h⟩

/-- **The labels of a caller at a child**: labels of the child, or not there at all. -/
theorem Own.down (C : Ctx X P h m N) (hn : n ∈ N) (hs : child n s ∈ N) (H : Own X P h m n v) :
    Own X P h m (child n s) v ∨ Gone X (child n s) v := by
  obtain ⟨⟨t, ht, hb⟩, H⟩ := H
  rcases C.cross hn hs with K | ⟨i, σ, h1, h2, K⟩
  · exact .inr ((K.and hb).mono fun j h k => h.1 _ _ k h.2)
  have A := C.alive n hn
  rcases C.order n hn _ _ h1 ht with o | o
  · exact .inr ((K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => (h.lies _ k).2 _ o hb)
  have B : ∀ᶠ j in atTop, Lies (X j) (child n s) (v j) → ∃ p, Rim (X j) (child n s) p (v j) :=
    (K.and (o.and hb)).mono fun j ⟨h, o, hb⟩ k => ((h.lies _ k).1 _ (not_lt.1 o) hb).2
  have bad : (∀ᶠ j in atTop, ∀ g, ¬ On (X j) n (stp X P h m n (.beforeJump i) j) σ g (v j)) → Gone X (child n s) v := fun hh =>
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
  have hlow := (C.side hn h2 σ').add 2
  rcases G.lt C hlow with q | q
  · refine .inr ?_
    filter_upwards [q, G1, B, K, A] with j q ⟨g, a, b⟩ B K A k
    obtain ⟨p, hp⟩ := B k
    obtain ⟨h3, h4⟩ := (K.rim _ _).1 hp
    have h5 := (b.uniq A h4).2
    have h6 := K.size
    split_ifs at h5 <;> omega
  · refine .inl ?_
    have hy : Tendsto y atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (C.large n hn _ _ h2 h2 (.of_forall fun _ => le_rfl) σ')
      exact q.mono fun j hq => by
        rw [lowAt, P965.low_self]; change ((sideLen (X j) n (stp X P h m n (.afterJump i) j) σ' : ℕ) : ℤ) ≤ y j; omega
    have R := Cross.image h1 K G hy (K := 0) (q.mono fun j h => by omega) (G1.mono fun j ⟨g, a, b⟩ => by have := b.len; omega)
    have hrim : ∀ᶠ j in atTop, ∃ p : ℕ, (p : ℤ) = (if σ' = .left then sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ' - 1 - y j
        else y j - (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ' + 2)) ∧ Rim (X j) (child n s) p (v j) := by
      filter_upwards [G1, K, q] with j ⟨g, a, b⟩ K q
      have hl := b.len
      have hz := K.size
      split_ifs with hh
      · refine ⟨sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ' - 1 - g, by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_left hh, show sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ' - 1 - (sideLen (X j) n (stp X P h m n (.beforeJump i) j) σ' - 1 - g) = g by omega]
        exact b
      · refine ⟨g - (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ' + 2), by omega, (K.rim _ _).2 ⟨by omega, ?_⟩⟩
        rw [ite_eq_right hh, show sideLen (X j) n (stp X P h m n (.afterJump i) j) σ' + 2 + (g - (sideLen (X j) n (stp X P h m n (.afterJump i) j) σ' + 2)) = g by omega]
        exact b
    exact .of_home C hs isCut_start (R.home C hs hrim) (hrim.mono fun j ⟨p, _, h⟩ => h.bd)

end CriticalFK.P1649
