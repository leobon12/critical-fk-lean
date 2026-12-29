import CriticalFK.P1989Up

/-! P1989: **places and orders of all marked labels settle**, at all cuts of all readers and on the rims of all callers (`tame_loc`, `tame_pair`).
After `P1649All`. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1989
open I01 S08 P965 P873 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)

/-- `a` is `n` or below it; every caller above another one is a reader. -/
inductive Below (c : FiniteChartCode) : S12.Address → S12.Address → Prop
  | refl {n} : n ∈ callers c → Below c n n
  | head {n s a} : readsTarget c n → child n s ∈ callers c → Below c (child n s) a → Below c n a

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n a a' b : S12.Address}
  {t u : MosaicTime} {v v' : ℕ → ℕ} {s : ℕ} {y : ℕ → ℤ}

theorem Below.right (H : Below c n a) : a ∈ callers c := by induction H <;> assumption

theorem Below.tail (H : Below c n b) (hr : readsTarget c b) (hs : child b s ∈ callers c) : Below c n (child b s) := by
  induction H with
  | refl h => exact .head hr hs (.refl hs)
  | head h1 h2 _ ih => exact .head h1 h2 (ih hr hs)

theorem Below.lies (C : Ctx c Q M X) (H : Below c n a) (hv : ∀ᶠ j in atTop, Lies (X j) a (v j)) : ∀ᶠ j in atTop, Lies (X j) n (v j) := by
  induction H with
  | refl _ => exact hv
  | head _ h2 _ ih => exact ((ih hv).and (C.known _ h2)).mono fun _ h => h.1.up h.2

theorem Below.darts (C : Ctx c Q M X) (H : Below c n a) : ∀ᶠ j in atTop, nameDarts (X j) a ⊆ nameDarts (X j) n := by
  induction H with
  | refl _ => exact .of_forall fun _ => subset_rfl
  | @head n s a _ h2 _ ih =>
    filter_upwards [ih, C.known _ h2] with j h1 ⟨d, hd⟩
    obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
    exact h1.trans (h3 ▸ h4.trans ((P872.at_sub _).trans (P872.st_sub hc _)))

/-- Children which are born at different steps have no common dart. -/
theorem siblings (C : Ctx c Q M X) (hn : readsTarget c n) {s s' : ℕ} (hs : child n s ∈ callers c) (hs' : child n s' ∈ callers c) (hne : s ≠ s') :
    ∀ᶠ j in atTop, Disjoint (nameDarts (X j) (child n s)) (nameDarts (X j) (child n s')) := by
  have : ∀ᶠ j in atTop, birthStep (X j) n s ≠ birthStep (X j) n s' :=
    (C.sib n hn s s' hs hs' hne).elim (fun h => h.mono fun _ h => h.ne) fun h => h.mono fun _ h => h.ne'
  filter_upwards [this, C.known _ hs, C.known _ hs'] with j h1 ⟨d, hd⟩ ⟨d', hd'⟩
  obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
  obtain ⟨e', c', hc', -, -, h3', h4', -⟩ := birth_data hd'
  rw [h3, h3']
  exact (P872.at_disj hc h1).mono h4 h4'

/-- **Two names**: one is below the other, or they have no common dart. -/
theorem nested (C : Ctx c Q M X) (ha : a ∈ callers c) (hn : n ∈ callers c) :
    Below c n a ∨ Below c a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n) := by
  suffices key : ∀ k (a n : S12.Address), a.length + n.length ≤ k → a ∈ callers c → n ∈ callers c →
      Below c n a ∨ Below c a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n) from key _ a n le_rfl ha hn
  have hlen : ∀ b s, b.length < (child b s).length := fun b s => by
    rcases b with _ | ⟨i, b⟩ <;> simp [child]
  -- a root on one side, a name with a parent on the other
  have step : ∀ (a b : S12.Address) (s : ℕ), child b s ∈ callers c → readsTarget c b →
      (Below c b a ∨ Below c a b ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) b)) →
      Below c (child b s) a ∨ Below c a (child b s) ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) (child b s)) := by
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
  have flip : ∀ {a n : S12.Address}, (Below c n a ∨ Below c a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n)) →
      Below c a n ∨ Below c n a ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) n) (nameDarts (X j) a) := fun h => by
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (h.mono fun _ h => h.symm))
  intro k
  induction k with
  | zero =>
    intro a n hk ha hn
    obtain rfl : a = [] := List.length_eq_zero_iff.1 (by omega)
    obtain rfl : n = [] := List.length_eq_zero_iff.1 (by omega)
    exact .inl (.refl ha)
  | succ k ih =>
    intro a n hk ha hn
    rcases C.parent n hn with rfl | rfl | ⟨b, hb, s, rfl⟩
    · rcases C.parent a ha with rfl | rfl | ⟨b, hb, s, rfl⟩
      · exact .inl (.refl ha)
      · exact .inr (.inr (C.roots.mono fun _ h => h.symm))
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; omega) hn (C.caller _ hb)))
    · rcases C.parent a ha with rfl | rfl | ⟨b, hb, s, rfl⟩
      · exact .inr (.inr C.roots)
      · exact .inl (.refl ha)
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; omega) hn (C.caller _ hb)))
    · exact step _ b s hn hb (ih _ _ (by have := hlen b s; omega) ha (C.caller _ hb))

theorem Mine.lies (C : Ctx c Q M X) (H : Mine c Q M X n v) : ∀ᶠ j in atTop, Lies (X j) n (v j) := by
  rcases H with ⟨hn, ⟨t, -, H⟩, -⟩ | ⟨-, y, -, H⟩
  · exact (H.and (C.alive n hn)).mono fun _ h => h.1.lies h.2
  · exact H.mono fun j ⟨p, _, h⟩ => h.lies

theorem Below.down (C : Ctx c Q M X) (B : Below c a n) (H : Mine c Q M X a v) : Mine c Q M X n v ∨ Gone X n v := by
  have gone : ∀ {a n}, Below c a n → Gone X a v → Gone X n v := by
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

theorem RimLoc.ex (L : RimLoc c Q M X n v) : Settles fun j => ∃ p, Rim (X j) n p (v j) :=
  (L _ (.inl (.rim n))).congr (.of_forall fun _ => ⟨fun ⟨p, h⟩ => ⟨p, rim_len h, h⟩, fun ⟨p, _, h⟩ => ⟨p, h⟩⟩)

theorem Stand.loc (C : Ctx c Q M X) (hn : n ∈ callers c) (H : Stand c Q M X n v) : RimLoc c Q M X n v := by
  obtain ⟨y0, h0, h⟩ := H
  intro y hy
  exact (h0.lt C hn hy).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨p', h1, h2⟩ => by rw [← e, rim_inj h h2]; exact h1, fun h1 => ⟨p, by omega, h⟩⟩)

theorem Stand.pair (H : Stand c Q M X n v) (L : RimLoc c Q M X n v') : RimPair X n v v' ∧ RimPair X n v' v := by
  obtain ⟨y0, h0, h⟩ := H
  refine ⟨(L.ex.and (L _ (h0.add 1)).not).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨r, r', h1, h2, h3⟩ => ⟨⟨r', h3⟩, fun ⟨r2, h4, h5⟩ => ?_⟩, fun ⟨⟨p', h1⟩, h2⟩ => ⟨p, p', ?_, h, h1⟩⟩),
    (L _ h0).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun ⟨r, r', h1, h2, h3⟩ => ⟨r, ?_, h2⟩, fun ⟨p', h1, h2⟩ => ⟨p', p, by omega, h2, h⟩⟩)⟩
  · have := rim_inj h h2; have := rim_inj h3 h5; omega
  · by_contra hh; exact h2 ⟨p', by omega, h1⟩
  · have := rim_inj h h3; omega

theorem Gone.rimLoc (H : Gone X n v) : RimLoc c Q M X n v := fun _ _ => .inr (H.mono fun _ h ⟨_, _, k⟩ => h k.lies)

theorem Below.loc (C : Ctx c Q M X) (B : Below c n a) (H : Mine c Q M X a v) :
    RimLoc c Q M X n v ∧ (readsTarget c n → ∀ t, IsCut c.key.requests n t → Loc c Q M X n t v) := by
  have rd : ∀ {n}, readsTarget c n → (∀ t, IsCut c.key.requests n t → Loc c Q M X n t v) → RimLoc c Q M X n v ∧ (readsTarget c n → ∀ t, IsCut c.key.requests n t → Loc c Q M X n t v) :=
    fun hn h => ⟨(h _ isCut_start).rim C hn, fun _ => h⟩
  induction B with
  | refl h1 =>
    rcases H with ⟨hn, H⟩ | ⟨hn, H⟩
    · exact rd hn fun t ht => (H.2 t ht).loc C hn
    · exact ⟨H.loc C h1, fun h => absurd h hn.2⟩
  | head h1 h2 h3 ih => exact rd h1 fun t ht => RimLoc.up C h1 h2 (h3.lies C (H.lies C)) (ih H).1 ht

/-- **The place of a marked label at every caller settles.** -/
theorem at_caller (C : Ctx c Q M X) (H : Mine c Q M X a v) (hn : n ∈ callers c) : (∃ a, Below c n a ∧ Mine c Q M X a v) ∨ Gone X n v := by
  have ha : a ∈ callers c := H.elim (fun h => C.caller _ h.1) fun h => h.1.1
  rcases nested C ha hn with B | B | B
  · exact .inl ⟨a, B, H⟩
  · exact (B.down C H).imp_left fun G => ⟨n, .refl hn, G⟩
  · exact .inr ((B.and (H.lies C)).mono fun j ⟨h1, d, h2, h3⟩ ⟨d', h4, h5⟩ =>
      Set.disjoint_left.1 h1 h2 (P656.sideNumber_injective (h3.trans h5.symm) ▸ h4))

theorem Below.pair (C : Ctx c Q M X) (B : Below c n a) (H : Mine c Q M X a v) (B' : Below c n a') (H' : Mine c Q M X a' v') :
    (RimPair X n v v' ∧ RimPair X n v' v) ∧ (readsTarget c n → ∀ t, IsCut c.key.requests n t → Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v) := by
  have rd : ∀ {n a a'}, readsTarget c n → Below c n a → Mine c Q M X a v → Below c n a' → Mine c Q M X a' v' →
      (∀ t, IsCut c.key.requests n t → Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v) →
      (RimPair X n v v' ∧ RimPair X n v' v) ∧ (readsTarget c n → ∀ t, IsCut c.key.requests n t → Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v) :=
    fun hn B H B' H' h => by
      have l := (B.loc C H).2 hn _ isCut_start
      have l' := (B'.loc C H').2 hn _ isCut_start
      obtain ⟨p1, p2⟩ := h _ isCut_start
      exact ⟨⟨p1.rim C hn l l' p2, p2.rim C hn l' l p1⟩, fun _ => h⟩
  induction B with
  | refl h1 =>
    rcases H with ⟨hn, H⟩ | ⟨hn, H⟩
    · exact rd hn (.refl h1) (.inl ⟨hn, H⟩) B' H' fun t ht => (H.2 t ht).pair C hn ht ((B'.loc C H').2 hn t ht)
    · exact ⟨H.pair (B'.loc C H').1, fun h => absurd h hn.2⟩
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
        have key : ∀ {s s' : ℕ} {v v' : ℕ → ℕ}, child n s ∈ callers c → child n s' ∈ callers c → (∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) →
            (∀ᶠ j in atTop, Lies (X j) (child n s') (v' j)) → (∀ᶠ j in atTop, birthStep (X j) n s < birthStep (X j) n s') →
            Loc c Q M X n t v → Loc c Q M X n t v' → Pair c Q M X n t v v' ∧ Pair c Q M X n t v' v := by
          intro s s' v v' hs hs' l1 l2 o L L'
          have M' : ∀ᶠ j in atTop, ∀ τ g g', On (X j) n (stp c Q M X n t j) τ g (v j) → On (X j) n (stp c Q M X n t j) τ g' (v' j) → g' < g := by
            filter_upwards [C.alive n h1, C.known _ hs, C.known _ hs', l1, l2, o] with j a b b' l l' o τ g g' q q'
            obtain ⟨e, he, e1, -⟩ := child_rel a b
            obtain ⟨e', he', e1', -⟩ := child_rel a b'
            have k1 : stp c Q M X n t j ≤ birthStep (X j) n s := by
              by_contra hh; exact (e1 _ l).2 _ (not_le.1 hh) (q.bd a)
            have k2 := ((e1' _ l').1 _ (k1.trans o.le) (q'.bd a)).1
            have hl := (List.getElem?_eq_some_iff.1 he).1
            exact q.order a (u := birthStep (X j) n s + 1) (by omega) (state_some a (by omega)) q' ((e1 _ l).2 _ (by omega))
              (Bd.mid a (by omega) (by omega) (q'.bd a) k2)
          refine ⟨fun τ => .inr (M'.mono fun j M' ⟨g, g', q, q1, q2⟩ => by have := M' τ _ _ q1 q2; omega), fun τ => ?_⟩
          refine ((L.sideS C h1 ht τ).and (L'.sideS C h1 ht τ)).congr (M'.mono fun j M' => ⟨fun ⟨g, g', _, q1, q2⟩ => ⟨⟨g', q2⟩, g, q1⟩, fun ⟨⟨g, q1⟩, g', q2⟩ => ⟨g', g, M' τ _ _ q1 q2, q2, q1⟩⟩)
        rcases C.sib n h1 s s' h2 h2' hs with o | o
        · exact key h2 h2' l1 l2 o L L'
        · exact (key h2' h2 l2 l1 o L' L).symm

variable (c Q M X) in
/-- A label with a marked place somewhere. -/
def Tame (v : ℕ → ℕ) : Prop := ∃ a, Mine c Q M X a v

theorem tame_rim (C : Ctx c Q M X) (H : Tame c Q M X v) (hn : n ∈ callers c) : RimLoc c Q M X n v := by
  obtain ⟨a, H⟩ := H
  rcases at_caller C H hn with ⟨a, B, H⟩ | G
  · exact (B.loc C H).1
  · exact G.rimLoc

theorem tame_loc (C : Ctx c Q M X) (H : Tame c Q M X v) (hn : readsTarget c n) (ht : IsCut c.key.requests n t) : Loc c Q M X n t v := by
  obtain ⟨a, H⟩ := H
  rcases at_caller C H (C.caller n hn) with ⟨a, B, H⟩ | G
  · exact (B.loc C H).2 hn t ht
  · exact G.loc C hn

theorem tame_rimPair (C : Ctx c Q M X) (H : Tame c Q M X v) (H' : Tame c Q M X v') (hn : n ∈ callers c) : RimPair X n v v' := by
  obtain ⟨a, H⟩ := H; obtain ⟨a', H'⟩ := H'
  rcases at_caller C H hn with ⟨a, B, H⟩ | G
  · rcases at_caller C H' hn with ⟨a', B', H'⟩ | G
    · exact (B.pair C H B' H').1.1
    · exact .inr (G.mono fun _ h ⟨_, _, _, _, k⟩ => h k.lies)
  · exact .inr (G.mono fun _ h ⟨_, _, _, k, _⟩ => h k.lies)

/-- **The order of two marked labels at every cut of every reader settles.** -/
theorem tame_pair (C : Ctx c Q M X) (H : Tame c Q M X v) (H' : Tame c Q M X v') (hn : readsTarget c n) (ht : IsCut c.key.requests n t) :
    Pair c Q M X n t v v' := by
  obtain ⟨a, H⟩ := H; obtain ⟨a', H'⟩ := H'
  rcases at_caller C H (C.caller n hn) with ⟨a, B, H⟩ | G
  · rcases at_caller C H' (C.caller n hn) with ⟨a', B', H'⟩ | G
    · exact ((B.pair C H B' H').2 hn t ht).1
    · exact (G.pair C hn).2
  · exact (G.pair C hn).1

/-- **Whether two marked labels are equal settles.** -/
theorem Tame.eq (C : Ctx c Q M X) (H : Tame c Q M X v) (H' : Tame c Q M X v') : Settles fun j => v j = v' j := by
  obtain ⟨a, ⟨ha, H⟩ | ⟨ha, y, hy, h⟩⟩ := H
  · obtain ⟨⟨t, ht, hb⟩, H0⟩ := H
    have L := tame_loc C H' ha ht
    have A := C.alive a ha
    rcases H0 t ht with G | G | G | ⟨σ, y, G, G1⟩
    · obtain ⟨j, h1, h2⟩ := (G.and hb).exists; exact absurd h2 h1
    · exact L.act.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
    · exact L.tgt.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
    · refine ((L.on σ _ (seen_add G 1)).and (L.on σ _ G).not).congr ((G1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun e => ?_, ?_⟩)
      · rw [← e]; exact ⟨⟨g, by omega, h2⟩, fun ⟨g', q, q'⟩ => by have := (h2.uniq h3 q').2; omega⟩
      · rintro ⟨⟨g', q1, q2⟩, q3⟩
        have : g' = g := by
          by_contra hh; exact q3 ⟨g', by omega, q2⟩
        subst this; exact h2.val q2
  · have L := tame_rim C H' ha.1
    refine ((L _ (hy.add 1)).and (L _ hy).not).congr (h.mono fun j ⟨p, e, h⟩ => ⟨fun e' => ?_, ?_⟩)
    · rw [← e']; exact ⟨⟨p, by omega, h⟩, fun ⟨p', q, q'⟩ => by have := rim_inj h q'; omega⟩
    · rintro ⟨⟨p', q1, q2⟩, q3⟩
      have : p' = p := by
        by_contra hh; exact q3 ⟨p', by omega, q2⟩
      subst this; exact rim_val h q2

end CriticalFK.P1989
