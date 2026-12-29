import CriticalFK.P2259Read
import CriticalFK.P2176Hue

/-! P2259, part 4 (deterministic, two inputs): the condition `Tips` is the same for partners. The birth of the child of a jump has a partner, the birth of the child of the other jump (`born_bridge`, `born_slice`), so has the end of the passage (`P2148.near_in`),
and a place of a route has only one partner (`P2148.Near.only`). The side of the ring and the ends of the slice are the same by `SamePart`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2259
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148 P2153 P2176
open P598 (BornAt nodeAt KidMatch SamePassage SameEnd)
open P1996 (span)
open P2067 (Alive)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' b b' : S12.Address} {i i' j n n' : ℕ} {P P' Q Q' : Part} {τ τ' τ₁ : ℝ≥0} {k k₁ : Fin 2}

/-- Two children of one caller which are cut off at a point of W, with the same cell in W, are one child. -/
theorem same_kid (F : Fine (tt r) V) (hb : BornAt r.1.1 a i k τ) (hx : point (tt r) V a τ ∈ onSphere W)
    (hc : K13.core r.1.1 (P598.kid a i) ∩ onSphere W = K13.core r.1.1 (P598.kid a j) ∩ onSphere W) : i = j := by
  have G := F.good
  by_contra hne
  have h1 := point_core F hb
  rw [show K13.core r.1.1 (P598.kid a i) = _ from G.core _] at h1
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 h1 _ (P223.open_on W) hx
  have z3 : z ∈ K13.core r.1.1 (P598.kid a i) := by rw [show K13.core r.1.1 (P598.kid a i) = _ from G.core _]; exact subset_closure z2
  have z4 := (hc.subset ⟨z3, z1⟩).1
  rw [show K13.core r.1.1 (P598.kid a j) = _ from G.core _] at z4
  exact disjoint_left.1 ((G.nest.apart a i j hne).closure_right (G.nest.opens _)) z2 z4

/-- The birth of the child n of b corresponds to that of the child n' of b'. -/
def Births (W : Window) (r r' : Full) (b : S12.Address) (n : ℕ) (b' : S12.Address) (n' : ℕ) : Prop :=
  ∃ k τ τ', BornAt r.1.1 b n k τ ∧ BornAt r'.1.1 b' n' k τ' ∧ Near W r.1.1 r'.1.1 b τ b' τ'

/-- **Partner bridges** (`P2176.near_bridge` with the births). -/
theorem born_bridge (L : Link W (tt r) (tt r') V V') (hS : SamePart (points W) r r' (.bridge b n) (.bridge b' n')) (hin : body r (.bridge b n) ⊆ onSphere W) : Births W r r' b n b' n' := by
  obtain ⟨⟨k, τ, τ₁, b1, b2, b3⟩, hb⟩ := hS
  have al := born_alive b1
  have al' := born_alive b2
  have t1 := bridge_body L.one.tree b1
  have t2 := bridge_body L.two.tree b2
  rw [turn_point L.one al.1 al.2] at t1
  rw [turn_point L.two al'.1 al'.2] at t2
  have e : point (tt r) V b τ = point (tt r') V' b' τ₁ := singleton_injective (t1.symm.trans (hb.trans t2))
  have hx : point (tt r) V b τ ∈ onSphere W := hin (t1.symm ▸ mem_singleton _)
  obtain ⟨d, τ₂, N⟩ := near_of_mem L al.1 al.2 hx
  obtain ⟨j, c1, c2⟩ := N.born b1
  have hc := b3.2.2.1.symm.trans c2.2.2.1
  obtain rfl : b' = d := same_cut (W := W) L.two b2 c1 (e.symm.trans (N.point_eq L)) (e ▸ hx) hc
  obtain rfl : n' = j := same_kid (W := W) L.two b2 (e ▸ hx) hc
  exact ⟨k, τ, τ₂, b1, c1, N⟩

/-- **Partner slices with an end at the root of the ring.** -/
theorem born_slice (L : Link W (tt r) (tt r') V V') {c d c' d' : Cut} (hP : Proper r.1.1 (.slice b n c d)) (hS : SamePart (points W) r r' (.slice b n c d) (.slice b' n' c' d')) (hin : body r (.slice b n c d) ⊆ onSphere W)
    (h : c = .start ∨ d = .stop) : Births W r r' b n b' n' := by
  have R := ring_of_slice L hP hS hin
  have hin : arc r (P598.kid b n) c.pos d.pos ⊆ onSphere W := hin
  rw [arc_eq L.one.good] at hin
  have hle := hP.2.2.2.le
  have hb : base (tt r) (V (P598.kid b n)) ∈ onSphere W := by
    rcases h with rfl | rfl
    · rw [← (ring_zero L.one.good R.pos).1]; exact hin (mem_image_of_mem _ (left_mem_Icc.2 hle))
    · rw [← (ring_zero L.one.good R.pos).2]; exact hin (mem_image_of_mem _ (right_mem_Icc.2 hle))
  obtain ⟨k, τ, a₁, i₁, τ₁, e, h1, h2, N, -⟩ := R.birth L hb
  obtain ⟨rfl, rfl⟩ := kid_two e
  exact ⟨k, τ, τ₁, h1, h2, N⟩

/-- The end of a passage and a birth: the same place for both or for none. -/
theorem ends_same (L : Link W (tt r) (tt r') V V') {e f e' f' : Stop} (hP : Proper r.1.1 (.sweep a e f)) (hS : SamePart (points W) r r' (.sweep a e f) (.sweep a' e' f')) (hin : body r (.sweep a e f) ⊆ onSphere W)
    (B : Births W r r' b n b' n') : (a = b ∧ ∃ k τ, BornAt r.1.1 b n k τ ∧ f.At r.1.1 b τ) ↔ (a' = b' ∧ ∃ k τ, BornAt r'.1.1 b' n' k τ ∧ f'.At r'.1.1 b' τ) := by
  obtain ⟨-, -, s, t, s', h1, h2, h3, h4, h5, h6⟩ := hS
  obtain ⟨s₁, t₁, p, p1, p2, p3, p4, p5⟩ := hP
  obtain rfl := at_only L.one.tree h1 p2
  obtain rfl := at_only L.one.tree h2 p3
  obtain ⟨ℓ, rfl⟩ := exists_add_of_le h3.le
  rw [add_tsub_cancel_left] at h5
  have hl : 0 < ℓ := pos_of_lt_add_right h3
  have hin : span r.1.1 a s (s + ℓ) ⊆ onSphere W := by rw [← sweep_bulk L.one.tree h1 h2]; exact hin
  have N₁ := near_in L (match_of_passage h6) ⟨p, p1, p5⟩ hin hl le_rfl (add_pos_of_nonneg_of_pos zero_le hl)
  obtain ⟨k, τ, τ', b1, b2, N₂⟩ := B
  constructor
  · rintro ⟨rfl, k₁, σ, c1, c2⟩
    obtain rfl := at_only L.one.tree h2 c2
    obtain rfl := L.one.tree.once _ _ _ _ _ _ b1 c1
    obtain ⟨rfl, rfl⟩ := N₁.only L.two.uniq N₂
    exact ⟨rfl, k, _, b2, h5⟩
  · rintro ⟨rfl, k₁, σ, c1, c2⟩
    obtain rfl := at_only L.two.tree h5 c2
    obtain rfl := L.two.tree.once _ _ _ _ _ _ b2 c1
    obtain ⟨rfl, rfl⟩ := N₁.symm.only L.one.uniq N₂.symm
    exact ⟨rfl, k, _, b1, h2⟩

theorem cut_start {e e' : Cut} (h : SameCut e e') : e = .start ↔ e' = .start := by
  cases e <;> cases e' <;> simp_all [SameCut]

theorem cut_stop {e e' : Cut} (h : SameCut e e') : e = .stop ↔ e' = .stop := by
  cases e <;> cases e' <;> simp_all [SameCut]

/-- **Partners meet at the place 0, or both do not.** -/
theorem tips_same (L : Link W (tt r) (tt r') V V') (hP : Proper r.1.1 P) (hQ : Proper r.1.1 Q) (sP : SamePart (points W) r r' P P') (sQ : SamePart (points W) r r' Q Q')
    (inP : body r P ⊆ onSphere W) (inQ : body r Q ⊆ onSphere W) (iP : P2180.IsSweep P) (jQ : P2180.Jumps Q) : Tips r.1.1 P Q ↔ Tips r'.1.1 P' Q' := by
  cases P with
  | sweep a e f =>
    cases P' <;> first | exact sP.elim | skip
    rename_i a' e' f'
    cases Q with
    | bridge b n =>
      cases Q' <;> first | exact sQ.elim | skip
      exact ends_same L hP sP inP (born_bridge L sQ inQ)
    | slice b n c d =>
      cases Q' <;> first | exact sQ.elim | skip
      rename_i b' n' c' d'
      have hs := sQ.2.1
      obtain ⟨q1, q2, -⟩ := sQ.2.2.2
      have root : (∃ p, nodeAt r.1.1 (P598.kid b n) = some p ∧ if p.2.2.1 = false then c = .start else d = .stop) ↔
          ∃ p, nodeAt r'.1.1 (P598.kid b' n') = some p ∧ if p.2.2.1 = false then c' = .start else d' = .stop := by
        cases h : nodeAt r.1.1 (P598.kid b n) <;> cases h' : nodeAt r'.1.1 (P598.kid b' n') <;> rw [h, h'] at hs
        · simp
        · cases hs
        · cases hs
        · have e1 := (Prod.mk.inj (Option.some.inj hs)).2
          simp only [Option.some.injEq, exists_eq_left']
          rw [e1, cut_start q1, cut_stop q2]
      by_cases h : ∃ p, nodeAt r.1.1 (P598.kid b n) = some p ∧ if p.2.2.1 = false then c = .start else d = .stop
      · have B := born_slice L hQ sQ inQ (by
          obtain ⟨p, -, h⟩ := h
          split_ifs at h
          · exact .inl h
          · exact .inr h)
        exact and_congr (ends_same L hP sP inP B) root
      · exact iff_of_false (fun k => h k.2) fun k => h (root.2 k.2)
    | _ => exact jQ.elim
  | _ => exact iP.elim

end CriticalFK.P2259
