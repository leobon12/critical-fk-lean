import CriticalFK.P1649Tame

/-! P1649: **places and orders of all marked labels settle at all cuts of all callers** (`tame_loc`, `tame_pair`). -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

/-- `a` is `n` or below it, along names of `N`. -/
inductive Below (N : Set S12.Address) : S12.Address → S12.Address → Prop
  | refl {n} : n ∈ N → Below N n n
  | head {n s a} : n ∈ N → child n s ∈ N → Below N (child n s) a → Below N n a

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n a a' b : S12.Address}
  {t u : MosaicTime} {v v' : ℕ → ℕ} {s : ℕ}

theorem Below.left (H : Below N n a) : n ∈ N := by cases H <;> assumption
theorem Below.right (H : Below N n a) : a ∈ N := by induction H <;> assumption

theorem Below.tail (H : Below N n b) (hs : child b s ∈ N) : Below N n (child b s) := by
  induction H with
  | refl h => exact .head h hs (.refl hs)
  | head h1 h2 _ ih => exact .head h1 h2 (ih hs)

theorem Below.lies (C : Ctx X P h m N) (H : Below N n a) (hv : ∀ᶠ j in atTop, Lies (X j) a (v j)) : ∀ᶠ j in atTop, Lies (X j) n (v j) := by
  induction H with
  | refl _ => exact hv
  | head _ h2 _ ih => exact ((ih hv).and (C.kid h2)).mono fun _ h => h.1.up h.2

theorem Below.darts (C : Ctx X P h m N) (H : Below N n a) : ∀ᶠ j in atTop, nameDarts (X j) a ⊆ nameDarts (X j) n := by
  induction H with
  | refl _ => exact .of_forall fun _ => subset_rfl
  | @head n s a _ h2 _ ih =>
    filter_upwards [ih, C.kid h2] with j h1 ⟨d, hd⟩
    obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
    exact h1.trans (h3 ▸ h4.trans ((P872.at_sub _).trans (P872.st_sub hc _)))

/-- Children which are born at different steps have no common dart. -/
theorem siblings (C : Ctx X P h m N) (hn : n ∈ N) {s s' : ℕ} (hs : child n s ∈ N) (hs' : child n s' ∈ N) (hne : s ≠ s') :
    ∀ᶠ j in atTop, Disjoint (nameDarts (X j) (child n s)) (nameDarts (X j) (child n s')) := by
  have : ∀ᶠ j in atTop, birthStep (X j) n s ≠ birthStep (X j) n s' :=
    (C.sib n hn s s' hs hs' hne).elim (fun h => h.mono fun _ h => h.ne) fun h => h.mono fun _ h => h.ne'
  filter_upwards [this, C.kid hs, C.kid hs'] with j h1 ⟨d, hd⟩ ⟨d', hd'⟩
  obtain ⟨e, c, hc, -, -, h3, h4, -⟩ := birth_data hd
  obtain ⟨e', c', hc', -, -, h3', h4', -⟩ := birth_data hd'
  rw [h3, h3']
  exact (P872.at_disj hc h1).mono h4 h4'

/-- **Two names**: one is below the other, or they have no common dart. -/
theorem nested (C : Ctx X P h m N) (ha : a ∈ N) (hn : n ∈ N) :
    Below N n a ∨ Below N a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n) := by
  suffices key : ∀ k (a n : S12.Address), a.length + n.length ≤ k → a ∈ N → n ∈ N →
      Below N n a ∨ Below N a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n) from key _ a n le_rfl ha hn
  have hlen : ∀ b s, b.length < (child b s).length := fun b s => by
    rcases b with _ | ⟨i, b⟩ <;> simp [child]
  -- a root on one side, a name with a parent on the other
  have step : ∀ (a b : S12.Address) (s : ℕ), child b s ∈ N → b ∈ N →
      (Below N b a ∨ Below N a b ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) b)) →
      Below N (child b s) a ∨ Below N a (child b s) ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) (child b s)) := by
    intro a b s hs hb hh
    rcases hh with hh | hh | hh
    · cases hh with
      | refl _ => exact .inr (.inl (.head hb hs (.refl hs)))
      | @head _ s' _ _ h2 h3 =>
        by_cases he : s' = s
        · subst he; exact .inl h3
        · refine .inr (.inr ?_)
          filter_upwards [siblings C hb h2 hs he, h3.darts C] with j a1 a2 using a1.mono_left a2
    · exact .inr (.inl (hh.tail hs))
    · refine .inr (.inr ?_)
      filter_upwards [hh, (Below.head hb hs (.refl hs)).darts C] with j a1 a2 using a1.mono_right a2
  have flip : ∀ {a n : S12.Address}, (Below N n a ∨ Below N a n ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) a) (nameDarts (X j) n)) →
      Below N a n ∨ Below N n a ∨ ∀ᶠ j in atTop, Disjoint (nameDarts (X j) n) (nameDarts (X j) a) := fun h => by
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
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; omega) hn hb))
    · rcases C.parent a ha with rfl | rfl | ⟨b, hb, s, rfl⟩
      · exact .inr (.inr C.roots)
      · exact .inl (.refl ha)
      · exact flip (step _ b s ha hb (ih _ _ (by have := hlen b s; omega) hn hb))
    · exact step _ b s hn hb (ih _ _ (by have := hlen b s; omega) ha hb)

theorem Own.lies (C : Ctx X P h m N) (hn : n ∈ N) (H : Own X P h m n v) : ∀ᶠ j in atTop, Lies (X j) n (v j) := by
  obtain ⟨⟨t, -, H⟩, -⟩ := H
  exact (H.and (C.alive n hn)).mono fun _ h => h.1.lies h.2

theorem Below.down (C : Ctx X P h m N) (B : Below N a n) (H : Own X P h m a v) : Own X P h m n v ∨ Gone X n v := by
  have gone : ∀ {a n}, Below N a n → Gone X a v → Gone X n v := by
    intro a n B
    induction B with
    | refl _ => exact id
    | head _ h2 _ ih => exact fun G => ih (G.down C h2)
  induction B with
  | refl _ => exact .inl H
  | head h1 h2 h3 ih =>
    rcases H.down C h1 h2 with G | G
    · exact ih G
    · exact .inr (gone h3 G)

theorem Own.loc (C : Ctx X P h m N) (hn : n ∈ N) (H : Own X P h m n v) (ht : IsCut h n t) : Loc X P h m n t v := (H.2 t ht).loc C hn

theorem Below.loc (C : Ctx X P h m N) (B : Below N n a) (H : Own X P h m a v) (ht : IsCut h n t) : Loc X P h m n t v := by
  induction B generalizing t with
  | refl h1 => exact H.loc C h1 ht
  | head h1 h2 h3 ih => exact .up C h1 h2 (h3.lies C (H.lies C h3.right)) (ih H isCut_start) ht

/-- **The place of a marked label at every cut of every caller settles.** -/
theorem tame_loc (C : Ctx X P h m N) (ha : a ∈ N) (H : Own X P h m a v) (hn : n ∈ N) (ht : IsCut h n t) : Loc X P h m n t v := by
  rcases nested C ha hn with B | B | B
  · exact B.loc C H ht
  · rcases B.down C H with G | G
    · exact G.loc C hn ht
    · exact G.loc C hn
  · exact Gone.loc C hn ((B.and (H.lies C ha)).mono fun j ⟨h1, d, h2, h3⟩ ⟨d', h4, h5⟩ =>
      Set.disjoint_left.1 h1 h2 (P656.sideNumber_injective (h3.trans h5.symm) ▸ h4))

theorem Below.pair (C : Ctx X P h m N) (B : Below N n a) (H : Own X P h m a v) (B' : Below N n a') (H' : Own X P h m a' v') (ht : IsCut h n t) :
    Pair X P h m n t v v' ∧ Pair X P h m n t v' v := by
  induction B generalizing t with
  | refl h1 => exact (H.2 t ht).pair C h1 ht (B'.loc C H' ht)
  | @head n s a h1 h2 h3 ih =>
    have L := (Below.head h1 h2 h3).loc C H ht
    cases B' with
    | refl _ => exact ((H'.2 t ht).pair C h1 ht L).symm
    | @head _ s' _ _ h2' h3' =>
      by_cases hs : s = s'
      · subst hs
        obtain ⟨p1, p2⟩ := ih H h3' isCut_start
        have l1 := h3.lies C (H.lies C h3.right)
        have l2 := h3'.lies C (H'.lies C h3'.right)
        have L1 := h3.loc C H isCut_start
        have L2 := h3'.loc C H' isCut_start
        exact ⟨.up C h1 h2 l1 l2 L1 L2 p1 p2 ht, .up C h1 h2 l2 l1 L2 L1 p2 p1 ht⟩
      · have L' := (Below.head h1 h2' h3').loc C H' ht
        -- the child which is born first has the higher labels
        have key : ∀ {s s' : ℕ} {v v' : ℕ → ℕ}, child n s ∈ N → child n s' ∈ N → (∀ᶠ j in atTop, Lies (X j) (child n s) (v j)) →
            (∀ᶠ j in atTop, Lies (X j) (child n s') (v' j)) → (∀ᶠ j in atTop, birthStep (X j) n s < birthStep (X j) n s') →
            Loc X P h m n t v → Loc X P h m n t v' → Pair X P h m n t v v' ∧ Pair X P h m n t v' v := by
          intro s s' v v' hs hs' l1 l2 o L L'
          have M : ∀ᶠ j in atTop, ∀ τ g g', On (X j) n (stp X P h m n t j) τ g (v j) → On (X j) n (stp X P h m n t j) τ g' (v' j) → g' < g := by
            filter_upwards [C.alive n h1, C.kid hs, C.kid hs', l1, l2, o] with j a b b' c c' o τ g g' q q'
            obtain ⟨e, he, e1, -⟩ := child_rel a b
            obtain ⟨e', he', e1', -⟩ := child_rel a b'
            have k1 : stp X P h m n t j ≤ birthStep (X j) n s := by
              by_contra hh; exact (e1 _ c).2 _ (not_le.1 hh) (q.bd a)
            have k2 := ((e1' _ c').1 _ (k1.trans o.le) (q'.bd a)).1
            have hl := (List.getElem?_eq_some_iff.1 he).1
            exact q.order a (u := birthStep (X j) n s + 1) (by omega) (state_some a (by omega)) q' ((e1 _ c).2 _ (by omega))
              (Bd.mid a (by omega) (by omega) (q'.bd a) k2)
          refine ⟨fun τ => .inr (M.mono fun j M ⟨g, g', q, q1, q2⟩ => by have := M τ _ _ q1 q2; omega), fun τ => ?_⟩
          refine ((L.side C h1 ht τ).and (L'.side C h1 ht τ)).congr (M.mono fun j M => ⟨fun ⟨g, g', _, q1, q2⟩ => ⟨⟨g', q2⟩, g, q1⟩, fun ⟨⟨g, q1⟩, g', q2⟩ => ⟨g', g, M τ _ _ q1 q2, q2, q1⟩⟩)
        have l1 := h3.lies C (H.lies C h3.right)
        have l2 := h3'.lies C (H'.lies C h3'.right)
        rcases C.sib n h1 s s' h2 h2' hs with o | o
        · exact key h2 h2' l1 l2 o L L'
        · exact (key h2' h2 l2 l1 o L' L).symm

/-- **The order of two marked labels at every cut of every caller settles.** -/
theorem tame_pair (C : Ctx X P h m N) (ha : a ∈ N) (H : Own X P h m a v) (ha' : a' ∈ N) (H' : Own X P h m a' v') (hn : n ∈ N) (ht : IsCut h n t) :
    Pair X P h m n t v v' := by
  have cl : ∀ {a v}, a ∈ N → Own X P h m a v → Below N n a ∨ Own X P h m n v ∨ Gone X n v := by
    intro a v ha H
    rcases nested C ha hn with B | B | B
    · exact .inl B
    · exact .inr (B.down C H)
    · exact .inr (.inr ((B.and (H.lies C ha)).mono fun j ⟨h1, d, h2, h3⟩ ⟨d', h4, h5⟩ =>
        Set.disjoint_left.1 h1 h2 (P656.sideNumber_injective (h3.trans h5.symm) ▸ h4)))
  have L := tame_loc C ha H hn ht
  have L' := tame_loc C ha' H' hn ht
  rcases cl ha H with B | G | G
  · rcases cl ha' H' with B' | G' | G'
    · exact (B.pair C H B' H' ht).1
    · exact ((G'.2 t ht).pair C hn ht L).2
    · exact (G'.pair C hn).2
  · exact ((G.2 t ht).pair C hn ht L').1
  · exact (G.pair C hn).1

/-- A label with a marked place somewhere. -/
def Tame (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) (N : Set S12.Address) (v : ℕ → ℕ) : Prop := ∃ a ∈ N, Own X P h m a v

/-- **Whether two marked labels are equal settles.** -/
theorem Tame.eq (C : Ctx X P h m N) (H : Tame X P h m N v) (H' : Tame X P h m N v') : Settles fun j => v j = v' j := by
  obtain ⟨a, ha, H⟩ := H; obtain ⟨a', ha', H'⟩ := H'
  obtain ⟨⟨t, ht, hb⟩, H0⟩ := H
  have L := tame_loc C ha' H' ha ht
  have A := C.alive a ha
  rcases H0 t ht with G | G | G | ⟨σ, y, G, G1⟩
  · obtain ⟨j, h1, h2⟩ := (G.and hb).exists; exact absurd h2 h1
  · exact L.act.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
  · exact L.tgt.congr (G.mono fun j h => ⟨fun e => e ▸ h, fun e => h.val e⟩)
  · refine ((L.on σ _ (G.add 1)).and (L.on σ _ G).not).congr ((G1.and A).mono fun j ⟨⟨g, h1, h2⟩, h3⟩ => ⟨fun e => ?_, ?_⟩)
    · rw [← e]; exact ⟨⟨g, by omega, h2⟩, fun ⟨g', q, q'⟩ => by have := (h2.uniq h3 q').2; omega⟩
    · rintro ⟨⟨g', q1, q2⟩, q3⟩
      have : g' = g := by
        by_contra hh; exact q3 ⟨g', by omega, q2⟩
      subst this; exact h2.val q2

end CriticalFK.P1649
