import CriticalFK.P2115Up

/-! P2115: **places and orders of all marked labels settle**, at all cuts of all readers and on the rims of all callers (`tame_loc`, `tame_pair`).
After `P1649All`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P2115
open I01 S08 P965 P873 P1514 P1649
open P1989 (rim_inj rim_val rim_len rim_nonneg rim_ex rim_bd rim_of_bd)

/-- `a` is `n` or below it; every caller above another one is a reader. -/
inductive Below (W : World) : (W.ι → S12.Address) → (W.ι → S12.Address) → Prop
  | refl {n} : W.Cal n → Below W n n
  | head {n s a} : W.Rd n → W.Cal (kid n s) → Below W (kid n s) a → Below W n a

variable {W : World} {n a a' b : W.ι → S12.Address}
  {t u : W.ι → ℕ} {v v' : W.ι → ℕ} {s : W.ι → ℕ} {y : W.ι → ℤ}

theorem Below.right (H : Below W n a) : W.Cal a := by induction H <;> assumption

theorem Below.tail (H : Below W n b) (hr : W.Rd b) (hs : W.Cal (kid b s)) : Below W n (kid b s) := by
  induction H with
  | refl h => exact .head hr hs (.refl hs)
  | head h1 h2 _ ih => exact .head h1 h2 (ih hr hs)

theorem Below.lies (C : Ctx W) (H : Below W n a) (hv : ∀ᶠ j in W.F, Lies (W.x j) (a j) (v j)) : ∀ᶠ j in W.F, Lies (W.x j) (n j) (v j) := by
  induction H with
  | refl _ => exact hv
  | head _ h2 _ ih => exact ((ih hv).and (C.known _ h2)).mono fun _ h => h.1.up h.2

theorem Below.darts (C : Ctx W) (H : Below W n a) : ∀ᶠ j in W.F, nameDarts (W.x j) (a j) ⊆ nameDarts (W.x j) (n j) := by
  induction H with
  | refl _ => exact .of_forall fun _ => subset_rfl
  | @head n s a _ h2 _ ih =>
    filter_upwards [ih, C.known _ h2] with j h1 ⟨d, hd⟩
    obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
    exact h1.trans (h3 ▸ h4.trans ((P872.at_sub _).trans (P872.st_sub hc _)))

/-- Children which are born at different steps have no common dart. -/
theorem siblings (C : Ctx W) (hn : W.Rd n) {s s' : W.ι → ℕ} (hs : W.Cal (kid n s)) (hs' : W.Cal (kid n s')) (hne : s ≠ s') :
    ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (kid n s j)) (nameDarts (W.x j) (kid n s' j)) := by
  have : ∀ᶠ j in W.F, birthStep (W.x j) (n j) (s j) ≠ birthStep (W.x j) (n j) (s' j) :=
    (C.sib n hn s s' hs hs' hne).elim (fun h => h.mono fun _ h => h.ne) fun h => h.mono fun _ h => h.ne'
  filter_upwards [this, C.known _ hs, C.known _ hs'] with j h1 ⟨d, hd⟩ ⟨d', hd'⟩
  obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
  obtain ⟨e', c', hc', -, -, h3', h4', -⟩ := birth_data hd'
  change Disjoint (nameDarts _ (child _ _)) (nameDarts _ (child _ _))
  rw [h3, h3']
  exact (P872.at_disj hc h1).mono h4 h4'

/-- **Two names**: one is below the other, or they have no common dart. -/
theorem nested (C : Ctx W) (ha : W.Cal a) (hn : W.Cal n) :
    Below W n a ∨ Below W a n ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (n j)) := by
  obtain ⟨j₀⟩ : Nonempty W.ι := W.F.nonempty_of_neBot
  suffices key : ∀ k (a n : W.ι → S12.Address), (a j₀).length + (n j₀).length < k → W.Cal a → W.Cal n →
      Below W n a ∨ Below W a n ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (n j)) from key _ a n (Nat.lt_succ_self _) ha hn
  have hlen : ∀ b s, (b j₀).length < (kid b s j₀).length := fun b s => by
    unfold kid
    rcases b j₀ with _ | ⟨i, b⟩ <;> simp [child]
  -- a root on one side, a name with a parent on the other
  have step : ∀ (a b : W.ι → S12.Address) (s : W.ι → ℕ), W.Cal (kid b s) → W.Rd b →
      (Below W b a ∨ Below W a b ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (b j))) →
      Below W (kid b s) a ∨ Below W a (kid b s) ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (kid b s j)) := by
    intro a b s hs hb hh
    rcases hh with hh | hh | hh
    · cases hh with
      | refl _ => exact .inr (.inl (.head hb hs (.refl hs)))
      | @head _ s' _ _ h2 h3 =>
        by_cases he : s' = s
        · subst he; exact .inl h3
        · refine .inr (.inr ?_)
          filter_upwards [siblings C hb h2 hs he, h3.darts C] with j a1 a2 using a1.mono_left a2
    · exact .inr (.inl (hh.tail hb hs))
    · refine .inr (.inr ?_)
      filter_upwards [hh, (Below.head hb hs (.refl hs)).darts C] with j a1 a2 using a1.mono_right a2
  have flip : ∀ {a n : W.ι → S12.Address}, (Below W n a ∨ Below W a n ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (a j)) (nameDarts (W.x j) (n j))) →
      Below W a n ∨ Below W n a ∨ ∀ᶠ j in W.F, Disjoint (nameDarts (W.x j) (n j)) (nameDarts (W.x j) (a j)) := fun h => by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (h.mono fun _ h => h.symm))
  intro k
  induction k with
  | zero => intro a n hk; omega
  | succ k ih =>
    intro a n hk ha hn
    rcases C.parent n hn with rfl | rfl | ⟨b, hb, s, rfl⟩
    · rcases C.parent a ha with rfl | rfl | ⟨b, hb, s, rfl⟩
      · exact .inl (.refl ha)
      · exact .inr (.inr (C.roots.mono fun _ h => h.symm))
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; dsimp only at hk ⊢; omega) hn (C.caller _ hb)))
    · rcases C.parent a ha with rfl | rfl | ⟨b, hb, s, rfl⟩
      · exact .inr (.inr C.roots)
      · exact .inl (.refl ha)
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; dsimp only at hk ⊢; omega) hn (C.caller _ hb)))
    · exact step _ b s hn hb (ih _ _ (by have := hlen b s; omega) ha (C.caller _ hb))

theorem Mine.lies (C : Ctx W) (H : Mine W n v) : ∀ᶠ j in W.F, Lies (W.x j) (n j) (v j) := by
  rcases H with ⟨hn, ⟨t, -, H⟩, -⟩ | ⟨-, y, -, H⟩
  · exact (H.and (C.alive n hn)).mono fun _ h => h.1.lies h.2
  · exact H.mono fun j ⟨p, _, h⟩ => h.lies

theorem Below.down (C : Ctx W) (B : Below W a n) (H : Mine W a v) : Mine W n v ∨ Gone W n v := by
  have gone : ∀ {a n}, Below W a n → Gone W a v → Gone W n v := by
    intro a n B
    induction B with
    | refl _ => exact id
    | head _ h2 _ ih => exact fun G => ih (G.down C h2)
  induction B with
  | refl _ => exact .inl H
  | head h1 h2 h3 ih =>
    rcases H with ⟨-, H⟩ | ⟨h, -⟩
    · rcases H.down C h1 h2 with G | G
      · exact ih G
      · exact .inr (gone h3 G)
    · exact absurd h1 h.2

/-! One caller. -/

theorem RimLoc.ex (C : Ctx W) (hn : W.Cal n) (L : RimLoc W n v) : Settles W.F fun j => ∃ p, Rim (W.x j) (n j) p (v j) :=
  (L _ (C.rp_full hn)).congr (.of_forall fun _ => ⟨fun ⟨p, h⟩ => ⟨p, rim_len h, h⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩)

theorem Stand.loc (C : Ctx W) (hn : W.Cal n) (H : Stand W n v) : RimLoc W n v := by
  obtain ⟨y0, h0, h⟩ := H
  intro y hy
  exact (C.rp_lt hn h0 hy).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨p', h1, h2⟩ => by rw [← e, rim_inj h h2]; exact h1, fun h1 => ⟨p, by omega, h⟩⟩)

theorem Stand.pair (C : Ctx W) (hn : W.Cal n) (H : Stand W n v) (L : RimLoc W n v') : RimPair W n v v' ∧ RimPair W n v' v := by
  obtain ⟨y0, h0, h⟩ := H
  refine ⟨((L.ex C hn).and (L _ (C.rp_add h0 1)).not).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨r, r', h1, h2, h3⟩ => ⟨⟨r', h3⟩, fun ⟨r2, h4, h5⟩ => ?_⟩, fun ⟨⟨p', h1⟩, h2⟩ => ⟨p, p', ?_, h, h1⟩⟩),
    (L _ h0).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨r, r', h1, h2, h3⟩ => ⟨r, ?_, h2⟩, fun ⟨p', h1, h2⟩ => ⟨p', p, by omega, h2, h⟩⟩)⟩
  · have := rim_inj h h2; have := rim_inj h3 h5; omega
  · by_contra hh; exact h2 ⟨p', by omega, h1⟩
  · have := rim_inj h h3; omega

theorem Gone.rimLoc (H : Gone W n v) : RimLoc W n v := fun _ _ => .inr (H.mono fun _ h ⟨_, _, k⟩ => h k.lies)

theorem Below.loc (C : Ctx W) (B : Below W n a) (H : Mine W a v) :
    RimLoc W n v ∧ (W.Rd n → ∀ t, W.Cut n t → Loc W n t v) := by
  have rd : ∀ {n}, W.Rd n → (∀ t, W.Cut n t → Loc W n t v) → RimLoc W n v ∧ (W.Rd n → ∀ t, W.Cut n t → Loc W n t v) :=
    fun hn h => ⟨(h _ (C.start _ hn)).rim C hn, fun _ => h⟩
  induction B with
  | refl h1 =>
    rcases H with ⟨hn, H⟩ | ⟨hn, H⟩
    · exact rd hn fun t ht => (H.2 t ht).loc C hn ht
    · exact ⟨H.loc C h1, fun h => absurd h hn.2⟩
  | head h1 h2 h3 ih => exact rd h1 fun t ht => RimLoc.up C h1 h2 (h3.lies C (H.lies C)) (ih H).1 ht

/-- **The place of a marked label at every caller settles.** -/
theorem at_caller (C : Ctx W) (H : Mine W a v) (hn : W.Cal n) : (∃ a, Below W n a ∧ Mine W a v) ∨ Gone W n v := by
  have ha : W.Cal a := H.elim (fun h => C.caller _ h.1) fun h => h.1.1
  rcases nested C ha hn with B | B | B
  · exact .inl ⟨a, B, H⟩
  · exact (B.down C H).imp_left fun G => ⟨n, .refl hn, G⟩
  · exact .inr ((B.and (H.lies C)).mono fun j ⟨h1, d, h2, h3⟩ ⟨d', h4, h5⟩ =>
      Set.disjoint_left.1 h1 h2 (P656.sideNumber_injective (h3.trans h5.symm) ▸ h4))

theorem Below.pair (C : Ctx W) (B : Below W n a) (H : Mine W a v) (B' : Below W n a') (H' : Mine W a' v') :
    (RimPair W n v v' ∧ RimPair W n v' v) ∧ (W.Rd n → ∀ t, W.Cut n t → Pair W n t v v' ∧ Pair W n t v' v) := by
  have rd : ∀ {n a a'}, W.Rd n → Below W n a → Mine W a v → Below W n a' → Mine W a' v' →
      (∀ t, W.Cut n t → Pair W n t v v' ∧ Pair W n t v' v) →
      (RimPair W n v v' ∧ RimPair W n v' v) ∧ (W.Rd n → ∀ t, W.Cut n t → Pair W n t v v' ∧ Pair W n t v' v) :=
    fun hn B H B' H' h => by
      have l := (B.loc C H).2 hn _ (C.start _ hn)
      have l' := (B'.loc C H').2 hn _ (C.start _ hn)
      obtain ⟨p1, p2⟩ := h _ (C.start _ hn)
      exact ⟨⟨p1.rim C hn l l' p2, p2.rim C hn l' l p1⟩, fun _ => h⟩
  induction B with
  | refl h1 =>
    rcases H with ⟨hn, H⟩ | ⟨hn, H⟩
    · exact rd hn (.refl h1) (.inl ⟨hn, H⟩) B' H' fun t ht => (H.2 t ht).pair C hn ht ((B'.loc C H').2 hn t ht)
    · exact ⟨H.pair C h1 (B'.loc C H').1, fun h => absurd h hn.2⟩
  | @head n s a h1 h2 h3 ih =>
    have L := fun t ht => ((Below.head h1 h2 h3).loc C H).2 h1 t ht
    refine rd h1 (.head h1 h2 h3) H B' H' fun t ht => ?_
    cases B' with
    | refl _ =>
      rcases H' with ⟨-, H'⟩ | ⟨hn, -⟩
      · exact ((H'.2 t ht).pair C h1 ht (L t ht)).symm
      · exact absurd h1 hn.2
    | @head _ s' _ _ h2' h3' =>
      have l1 := h3.lies C (H.lies C)
      have l2 := h3'.lies C (H'.lies C)
      by_cases hs : s = s'
      · subst hs
        obtain ⟨p1, p2⟩ := (ih H h3').1
        have L1 := (h3.loc C H).1
        have L2 := (h3'.loc C H').1
        exact ⟨RimPair.up C h1 h2 l1 l2 L2 p1 p2 ht, RimPair.up C h1 h2 l2 l1 L1 p2 p1 ht⟩
      · have L' := ((Below.head h1 h2' h3').loc C H').2 h1 t ht
        have L := L t ht
        -- the child which is born first has the higher labels
        have key : ∀ {s s' : W.ι → ℕ} {v v' : W.ι → ℕ}, W.Cal (kid n s) → W.Cal (kid n s') → (∀ᶠ j in W.F, Lies (W.x j) (kid n s j) (v j)) →
            (∀ᶠ j in W.F, Lies (W.x j) (kid n s' j) (v' j)) → (∀ᶠ j in W.F, birthStep (W.x j) (n j) (s j) < birthStep (W.x j) (n j) (s' j)) →
            Loc W n t v → Loc W n t v' → Pair W n t v v' ∧ Pair W n t v' v := by
          intro s s' v v' hs hs' l1 l2 o L L'
          have M' : ∀ᶠ j in W.F, ∀ τ g g', On (W.x j) (n j) (t j) τ g (v j) → On (W.x j) (n j) (t j) τ g' (v' j) → g' < g := by
            filter_upwards [C.alive n h1, C.known _ hs, C.known _ hs', l1, l2, o] with j a b b' l l' o τ g g' q q'
            obtain ⟨e, he, e1, -⟩ := child_rel a b
            obtain ⟨e', he', e1', -⟩ := child_rel a b'
            have k1 : t j ≤ birthStep (W.x j) (n j) (s j) := by
              by_contra hh; exact (e1 _ l).2 _ (not_le.1 hh) (q.bd a)
            have k2 := ((e1' _ l').1 _ (k1.trans o.le) (q'.bd a)).1
            have hl := (List.getElem?_eq_some_iff.1 he).1
            exact q.order a (u := birthStep (W.x j) (n j) (s j) + 1) (by omega) (state_some a (by omega)) q' ((e1 _ l).2 _ (by omega))
              (Bd.mid a (by omega) (by omega) (q'.bd a) k2)
          refine ⟨fun τ => .inr (M'.mono fun j M' ⟨g, g', q, q1, q2⟩ => by have := M' τ _ _ q1 q2; omega), fun τ => ?_⟩
          refine ((L.sideS C h1 ht τ).and (L'.sideS C h1 ht τ)).congr (M'.mono fun j M' => ⟨fun ⟨g, g', _, q1, q2⟩ => ⟨⟨g', q2⟩, g, q1⟩, fun ⟨⟨g, q1⟩, g', q2⟩ => ⟨g', g, M' τ _ _ q1 q2, q2, q1⟩⟩)
        rcases C.sib n h1 s s' h2 h2' hs with o | o
        · exact key h2 h2' l1 l2 o L L'
        · exact (key h2' h2 l2 l1 o L' L).symm

variable (W) in
/-- A label with a marked place somewhere. -/
def Tame (v : W.ι → ℕ) : Prop := ∃ a, Mine W a v

theorem tame_rim (C : Ctx W) (H : Tame W v) (hn : W.Cal n) : RimLoc W n v := by
  obtain ⟨a, H⟩ := H
  rcases at_caller C H hn with ⟨a, B, H⟩ | G
  · exact (B.loc C H).1
  · exact G.rimLoc

theorem tame_loc (C : Ctx W) (H : Tame W v) (hn : W.Rd n) (ht : W.Cut n t) : Loc W n t v := by
  obtain ⟨a, H⟩ := H
  rcases at_caller C H (C.caller n hn) with ⟨a, B, H⟩ | G
  · exact (B.loc C H).2 hn t ht
  · exact G.loc C hn

theorem tame_rimPair (C : Ctx W) (H : Tame W v) (H' : Tame W v') (hn : W.Cal n) : RimPair W n v v' := by
  obtain ⟨a, H⟩ := H; obtain ⟨a', H'⟩ := H'
  rcases at_caller C H hn with ⟨a, B, H⟩ | G
  · rcases at_caller C H' hn with ⟨a', B', H'⟩ | G
    · exact (B.pair C H B' H').1.1
    · exact .inr (G.mono fun _ h ⟨_, _, _, _, k⟩ => h k.lies)
  · exact .inr (G.mono fun _ h ⟨_, _, _, k, _⟩ => h k.lies)

/-- **The order of two marked labels at every cut of every reader settles.** -/
theorem tame_pair (C : Ctx W) (H : Tame W v) (H' : Tame W v') (hn : W.Rd n) (ht : W.Cut n t) :
    Pair W n t v v' := by
  obtain ⟨a, H⟩ := H; obtain ⟨a', H'⟩ := H'
  rcases at_caller C H (C.caller n hn) with ⟨a, B, H⟩ | G
  · rcases at_caller C H' (C.caller n hn) with ⟨a', B', H'⟩ | G
    · exact ((B.pair C H B' H').2 hn t ht).1
    · exact (G.pair C hn).2
  · exact (G.pair C hn).1

/-- **Whether two marked labels are equal settles.** -/
theorem Tame.eq (C : Ctx W) (H : Tame W v) (H' : Tame W v') : Settles W.F fun j => v j = v' j := by
  obtain ⟨a, ⟨ha, H⟩ | ⟨ha, y, hy, h⟩⟩ := H
  · obtain ⟨⟨t, ht, hb⟩, H0⟩ := H
    have L := tame_loc C H' ha ht
    have A := C.alive a ha
    rcases H0 t ht with G | G | G | ⟨σ, y, G, G1⟩
    · obtain ⟨j, h1, h2⟩ := (G.and hb).exists; exact absurd h2 h1
    · exact L.act.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
    · exact L.tgt.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
    · refine ((L.on σ _ (C.hp_add G 1)).and (L.on σ _ G).not).congr ((G1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun e => ?_, ?_⟩)
      · rw [← e]; exact ⟨⟨g, by omega, h2⟩, fun ⟨g', q, q'⟩ => by have := (h2.uniq h3 q').2; omega⟩
      · rintro ⟨⟨g', q1, q2⟩, q3⟩
        have : g' = g := by
          by_contra hh; exact q3 ⟨g', by omega, q2⟩
        subst this; exact h2.val q2
  · have L := tame_rim C H' ha.1
    refine ((L _ (C.rp_add hy 1)).and (L _ hy).not).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun e' => ?_, ?_⟩)
    · rw [← e']; exact ⟨⟨p, by omega, h⟩, fun ⟨p', q, q'⟩ => by have := rim_inj h q'; omega⟩
    · rintro ⟨⟨p', q1, q2⟩, q3⟩
      have : p' = p := by
        by_contra hh; exact q3 ⟨p', by omega, q2⟩
      subst this; exact rim_val h q2

end CriticalFK.P2115
