import CriticalFK.P1885Defs
import CriticalFK.P1884

/-! P1933: the slots of one source come together and go down one line (`P1885.Joint`). This file: a slot which lies below a caller and was on its boundary passes through all rims
between (`pass`); the caller from which all slots of a source come (`Home`, `home`). One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1933
open I01 S08 P1649 P872 P873 P1514 P1801 P1884 P1885
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen)
open P1800 (labels labels_mem port_mem)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump Under Occurs)

variable {c : FiniteChartCode} {A : Smp c} {v w δ k : ℕ} {n a b h : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

theorem alive_child {u : ℕ} {d} (hd : mosaicCaller x (child n u) = some d) : Alive x n := by
  obtain ⟨e, _, _, he, -⟩ := birth_data hd
  exact P1793.alive_step he

theorem rim_caller (hv : v ∈ rim x n) : (∃ d, mosaicCaller x n = some d) ∧ Lies x n v := by
  obtain ⟨p, hp⟩ := P1805.place_rim hv
  exact ⟨hp.imp fun _ h => h.1, hp.lies⟩

theorem lies_up {d} (hu : Under n a) (hd : mosaicCaller x a = some d) (hL : Lies x a v) : Lies x n v :=
  hL.imp fun _ h => ⟨(P865.under_some hu hd).choose_spec.2 h.1, h.2⟩

theorem lies_disj (h1 : Lies x n v) (h2 : Lies x a v) : ¬ Disjoint (nameDarts x n) (nameDarts x a) := by
  obtain ⟨d, h3, h4⟩ := h1
  obtain ⟨d', h5, h6⟩ := h2
  obtain rfl := P656.sideNumber_injective (h4.trans h6.symm)
  exact fun h => Set.disjoint_left.1 h h3 h5

/-- A slot which a caller meets is on its rim, or the caller has a step. -/
theorem liv_cases (hS : Steady c) (A : Smp c) (hL : Liv c A.x A.P A.m n w) :
    w ∈ rim A.x n ∨ Alive A.x n ∧ ∃ i r, Work c A.x i r n ∧ Bd A.x n (A.T i) w := by
  rcases hL with h | ⟨i, r, h, hb⟩
  · exact .inl h
  rcases Nat.eq_zero_or_pos (A.T i) with h0 | h0
  · left
    obtain ⟨z, hz, hv⟩ := hb
    change mosaicState A.x n (A.T i) = some z at hz
    rw [h0] at hz
    obtain ⟨d, hd⟩ : ∃ d, mosaicCaller A.x n = some d := by
      cases h : mosaicCaller A.x n with
      | none => simp [mosaicState, h] at hz
      | some d => exact ⟨d, rfl⟩
    cases hz.symm.trans (P874.requestState_zero hd)
    rw [P1804.rim_eq hd]; exact hv
  · exact .inr ⟨alive_pos hS h h0, i, r, h, hb⟩

theorem liv_lies (hS : Steady c) (A : Smp c) (hL : Liv c A.x A.P A.m n w) : (∃ d, mosaicCaller A.x n = some d) ∧ Lies A.x n w := by
  rcases liv_cases hS A hL with h | ⟨H, i, r, -, h⟩
  · exact rim_caller h
  · exact ⟨H.1, h.lies H⟩

theorem liv_bd (hL : Liv c A.x A.P A.m n w) : ∃ j, Bd A.x n j w := by
  rcases hL with h | ⟨i, r, -, h⟩
  · exact ⟨0, P1805.rim_bd h⟩
  · exact ⟨_, h⟩

/-- **From the boundary of a caller down to a caller which has the slot: it is on the rim there.** -/
theorem pass (hu : Under h a) {d} (hd : mosaicCaller x a = some d) (hL : Lies x a w) (hb : ∃ j, Bd x h j w) : a = h ∨ w ∈ rim x a := by
  induction hu generalizing d with
  | refl => exact .inl rfl
  | @tail u v hu hv ih =>
    obtain ⟨q, rfl⟩ := hv
    have h1 : Under u (child u q) := .single ⟨q, rfl⟩
    obtain ⟨d', hd', -⟩ := P865.under_some h1 hd
    obtain ⟨j, hj⟩ : ∃ j, Bd x u j w := by
      rcases ih hd' (lies_up h1 hd hL) with rfl | h2
      · exact hb
      · exact ⟨0, P1805.rim_bd h2⟩
    exact .inr (P1793.rim_below (alive_child hd) hj .refl hd hL)

/-- The same, strictly below. -/
theorem pass_child {u : ℕ} (hu : Under (child n u) a) {d} (hd : mosaicCaller x a = some d) (hL : Lies x a w) (hb : ∃ j, Bd x n j w) : w ∈ rim x (child n u) := by
  obtain ⟨d', hd', -⟩ := P865.under_some hu hd
  obtain ⟨j, hj⟩ := hb
  exact P1793.rim_below (alive_child hd') hj hu hd hL

/-- **The slots of the source `s` come from the caller `h`.** -/
structure Home (A : Smp c) (s : BoundaryPort) (h : S12.Address) : Prop where
  all : (∀ w ∈ A.L s, w ∈ rim A.x h) ∨ ∃ i r, Op c h i r ∧ ∀ w ∈ A.L s, ¬ Bd A.x h (A.T i) w ∧ Bd A.x h (A.U i) w
  under : ∀ w ∈ A.L s, ∀ a, Occurs (P865.reqs c) a → Liv c A.x A.P A.m a w → Under h a

theorem Home.bd (H : Home A s h) (hw : w ∈ A.L s) : ∃ j, Bd A.x h j w := by
  rcases H.all with h1 | ⟨i, r, -, h1⟩
  · exact ⟨0, P1805.rim_bd (h1 w hw)⟩
  · exact ⟨_, (h1 w hw).2⟩

/-- An operation which makes a slot: everything which has this slot lies below. -/
theorem under_op (hS : Steady c) (A : Smp c) (hop : Op c n i r) (h1 : ¬ Bd A.x n (A.T i) w) (h2 : Bd A.x n (A.U i) w) (ha : Occurs (P865.reqs c) a)
    (hL : Liv c A.x A.P A.m a w) : Under n a := by
  obtain ⟨H, hlt, sT, -⟩ := hop.states A
  obtain ⟨⟨d, hd⟩, hl⟩ := liv_lies hS A hL
  obtain ⟨d', hd'⟩ := H.1
  rcases P865.nest A.adm.unique hop.occ ha hd' hd with h3 | h3 | h3
  · exact h3
  · rcases under_strict h3 with rfl | ⟨u, hu⟩
    · exact .refl
    · exact (off_new H hlt.le sT h2 h1 _ (P1804.prefix_of_under hu) (pass_child hu hd' (h2.lies H) (liv_bd hL))).elim
  · exact (lies_disj (h2.lies H) hl h3).elim

/-- An inner slot of a ring: everything which has it lies below the disk behind the ring. -/
theorem under_inner (hS : Steady c) (A : Smp c) (hn : Occurs (P865.reqs c) n) {l : ℕ} {z e} (hz : mosaicState A.x n l = some z) (he : (mosaicTrace A.x n)[l]? = some e)
    (hv : w ∈ e.child.boundary) (ho : w ∉ z.disk.boundary) (ha : Occurs (P865.reqs c) a) (hL : Liv c A.x A.P A.m a w) :
    ∃ u, Under (child n u) a ∧ rim A.x (child n u) = e.child.boundary := by
  have H := P1793.alive_step he
  obtain ⟨c1, hc1⟩ := H.1
  obtain ⟨g, g1, g2⟩ := P1647.slot_of hv
  have hln : Lies A.x n w := ⟨g, st_sub hc1 _ (at_sub _ (child_at hc1 he g1)), g2⟩
  obtain ⟨off, -, -⟩ := inner_off hz he hv ho
  obtain ⟨⟨d, hd⟩, hl⟩ := liv_lies hS A hL
  have up : ¬ Under a n := fun h3 => by
    have h4 := P1804.prefix_of_under h3
    rcases liv_cases hS A hL with h5 | ⟨H', _, _, -, h5⟩
    · exact off _ h4 h5
    · exact P1793.inner_no A.adm ha hn H' h5 (fun a' h6 => off _ (h6.trans h4)) hz he ho hv
  rcases P865.nest A.adm.unique hn ha hc1 hd with h3 | h3 | h3
  · rcases under_strict h3 with rfl | ⟨u, hu⟩
    · exact (up .refl).elim
    · refine ⟨u, hu, ?_⟩
      obtain ⟨d', hd', hsub⟩ := P865.under_some hu hd
      obtain ⟨e2, c3, hc3, he2, hdisk, h5, h6, -⟩ := birth_data hd'
      obtain ⟨g', g3, g4⟩ := hl
      obtain rfl := P656.sideNumber_injective (g2.trans g4.symm)
      have hb : birthStep A.x n u = l := by
        by_contra hne
        exact Set.disjoint_left.1 (at_disj hc1 hne) (h6 (h5 ▸ hsub g3)) (child_at hc1 he g1)
      rw [hb, he] at he2
      cases he2
      rw [P1804.rim_eq hd', hdisk]
  · exact (up h3).elim
  · exact (lies_disj hln hl h3).elim

/-- **Every source which a caller meets has a home.** -/
theorem home (hS : Steady c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s) (hb : Occurs (P865.reqs c) b) (hL : Liv c A.x A.P A.m b v) : ∃ h, Home A s h := by
  obtain ⟨⟨d0, hd0⟩, hl0⟩ := liv_lies hS A hL
  have hk := (port_shape hs).2
  obtain ⟨j, o, k⟩ := s
  obtain rfl : o = true := ho
  obtain ⟨r, hj⟩ : ∃ r, (P865.reqs c)[j]? = some r := ⟨_, List.getElem?_eq_getElem (port_shape hs).1⟩
  dsimp only at hk
  have root : ∀ {ρ ρ' : S12.Address}, (∀ a, Under ρ a ∨ Under ρ' a) → Disjoint (nameDarts A.x ρ) (nameDarts A.x ρ') → (∀ w ∈ A.L (j, true, k), w ∈ rim A.x ρ) → ∃ h, Home A (j, true, k) h := by
    intro ρ ρ' h1 h2 h3
    refine ⟨ρ, .inl h3, fun w hw a _ hLa => (h1 a).resolve_right fun h4 => ?_⟩
    obtain ⟨⟨d, hd⟩, hl⟩ := liv_lies hS A hLa
    exact lies_disj (rim_caller (h3 w hw)).2 (lies_up h4 hd hl) h2
  by_cases hc : ∃ t u, r = .central t u
  · obtain ⟨t, u, rfl⟩ := hc
    obtain ⟨g1, g2⟩ := central_slot A (P865.cut_of hd0) hj
    have hr := P1804.roots_disjoint hd0
    rcases hk with rfl | rfl
    · exact root P865.under_root hr fun w hw => by obtain ⟨δ, hδ⟩ := unlab hw; exact (g1 _ _ hδ).mem
    · exact root (fun a => (P865.under_root a).symm) hr.symm fun w hw => by obtain ⟨δ, hδ⟩ := unlab hw; exact (g2 _ _ hδ).mem
  by_cases hi : isRing r = true ∧ k = 1
  · obtain ⟨hr, rfl⟩ := hi
    have hop : Op c r.address j r := ⟨hj, rfl, .inr (ring_jump hr).1⟩
    obtain ⟨z, e, _, _, k1, k2, -, k4, k5⟩ := inner_slot A hj hr
    have mem : ∀ w ∈ A.L (j, true, 1), w ∈ e.child.boundary := fun w hw => by obtain ⟨δ, hδ⟩ := unlab hw; exact (k5 _ _ hδ).mem
    obtain ⟨u, h1, h2⟩ := under_inner hS A hop.occ k1 k2 (mem v hv) (k4 _ (mem v hv)) hb hL
    refine ⟨child r.address u, .inl fun w hw => h2 ▸ mem w hw, fun w hw a ha hLa => ?_⟩
    obtain ⟨u', h3, h4⟩ := under_inner hS A hop.occ k1 k2 (mem w hw) (k4 _ (mem w hw)) ha hLa
    by_cases hu : u = u'
    · rw [hu]; exact h3
    · obtain ⟨⟨d1, hd1⟩, l1⟩ := rim_caller (h2 ▸ mem w hw : w ∈ rim A.x (child r.address u))
      obtain ⟨⟨d2, hd2⟩, l2⟩ := rim_caller (h4 ▸ mem w hw : w ∈ rim A.x (child r.address u'))
      exact (lies_disj l1 l2 (P865.child_apart A.adm.unique hu (hb.up h1) (ha.up h3) hd1 hd2)).elim
  have key : ∀ w ∈ A.L (j, true, k), ∃ n, Op c n j r ∧ ¬ Bd A.x n (A.T j) w ∧ Bd A.x n (A.U j) w := by
    intro w hw
    obtain ⟨δ, hδ⟩ := unlab hw
    rcases source_cases A hs rfl hδ with ⟨t, u, h1⟩ | ⟨n, r', h1, h2⟩ | ⟨r', h1, h2, h3⟩
    · exact (hc ⟨t, u, Option.some.inj (hj.symm.trans h1)⟩).elim
    · cases hj.symm.trans h1.1; exact ⟨n, h1, h2⟩
    · cases hj.symm.trans h1; exact (hi ⟨h2, h3⟩).elim
  obtain ⟨n, hop, -⟩ := key v hv
  have key : ∀ w ∈ A.L (j, true, k), ¬ Bd A.x n (A.T j) w ∧ Bd A.x n (A.U j) w := fun w hw => by
    obtain ⟨n', h1, h2⟩ := key w hw
    obtain rfl : n' = n := h1.2.1.symm.trans hop.2.1
    exact h2
  exact ⟨n, .inr ⟨j, r, hop, key⟩, fun w hw a ha hLa => under_op hS A hop (key w hw).1 (key w hw).2 ha hLa⟩

/-- A slot of the source which lies in a caller below the home was on the boundary of this caller, on its rim if it is strictly below. -/
theorem Home.below (H : Home A s h) (hw : w ∈ A.L s) (hu : Under h a) {d} (hd : mosaicCaller A.x a = some d) (hL : Lies A.x a w) :
    (a = h ∨ w ∈ rim A.x a) ∧ ∃ j, Bd A.x a j w := by
  have h1 := pass hu hd hL (H.bd hw)
  refine ⟨h1, ?_⟩
  rcases h1 with rfl | h1
  · exact H.bd hw
  · exact ⟨0, P1805.rim_bd h1⟩

/-! ### The clauses `same`, `down`, `line` -/

theorem same_of (hS : Steady c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s) (hw : w ∈ A.L s) (h : Work c A.x i r n) (h' : Work c A.x j r' n)
    (hle : A.T i ≤ A.T j) (hbv : Bd A.x n (A.T i) v) (hbw : Bd A.x n (A.T j) w) : Bd A.x n (A.T i) w := by
  rcases hle.eq_or_lt with h0 | h0
  · rw [h0]; exact hbw
  have H := alive_pos hS h' (by omega)
  obtain ⟨d, hd⟩ := H.1
  have hLv : Liv c A.x A.P A.m n v := .inr ⟨i, r, h, hbv⟩
  obtain ⟨g, G⟩ := home hS A hs ho hv (Work.occ h) hLv
  have hu := G.under v hv n (Work.occ h) hLv
  rcases (G.below hw hu hd (hbw.lies H)).1 with rfl | h1
  · rcases G.all with h1 | ⟨i0, r0, hop, h1⟩
    · exact Bd.mid H (Nat.zero_le _) hle (P1805.rim_bd (h1 w hw)) hbw
    · obtain ⟨a1, a2⟩ := h1 v hv
      have h2 : A.T i0 < A.T i := by
        by_contra h3
        exact a1 (Bd.mid H (not_lt.1 h3) (op_lt A hop).le hbv a2)
      exact Bd.mid H (last_le A hop h h2) hle (h1 w hw).2 hbw
  · exact Bd.mid H (Nat.zero_le _) hle (P1805.rim_bd h1) hbw

theorem down_of (hS : Steady c) (A : Smp c) (hs : s ∈ prts c) (ho : s.2.1 = true) (hv : v ∈ A.L s) (hw : w ∈ A.L s) {u : ℕ} (hb : Occurs (P865.reqs c) b)
    (hu : Under (child a u) b) (hLv : Liv c A.x A.P A.m a v) (hLw : Liv c A.x A.P A.m b w) : w ∈ rim A.x (child a u) := by
  have hab : Under a b := .head ⟨u, rfl⟩ hu
  obtain ⟨g, G⟩ := home hS A hs ho hv (hb.up hab) hLv
  have h1 := G.under v hv a (hb.up hab) hLv
  obtain ⟨⟨d, hd⟩, hl⟩ := liv_lies hS A hLw
  obtain ⟨d', hd', -⟩ := P865.under_some hab hd
  exact pass_child hu hd hl (G.below hw h1 hd' (lies_up hab hd hl)).2

theorem line_of (hS : Steady c) (A : Smp c) (ha : Occurs (P865.reqs c) a ∨ a = [] ∨ a = [0]) (hb : Occurs (P865.reqs c) b)
    (hLa : Liv c A.x A.P A.m a w) (hLb : Liv c A.x A.P A.m b w) : Under a b ∨ Under b a := by
  obtain ⟨⟨d, hd⟩, hl⟩ := liv_lies hS A hLa
  obtain ⟨⟨d', hd'⟩, hl'⟩ := liv_lies hS A hLb
  have hr := P1804.roots_disjoint hd
  rcases ha with ha | rfl | rfl
  · rcases P865.nest A.adm.unique ha hb hd hd' with h | h | h
    · exact .inl h
    · exact .inr h
    · exact (lies_disj hl hl' h).elim
  · exact .inl ((P865.under_root b).resolve_right fun h => lies_disj hl (lies_up h hd' hl') hr)
  · exact .inl ((P865.under_root b).resolve_left fun h => lies_disj (lies_up h hd' hl') hl hr)

end CriticalFK.P1933
