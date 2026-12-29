import CriticalFK.P2176Pair
import CriticalFK.P2176Colour
import CriticalFK.P2036Trunk

/-! P2176, part 4 (deterministic, two tours): the colours of `P2153.Gap1`. Corresponding rings have one colour (`colour_piece`), so callers which correspond near a place have one colour: they lose a positive child in W (`near_blue`). For a jump, the caller of the partner is found
again by the cell which is cut off (`near_bridge`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2176
open K13 (Visit)
open P1832 P1855 P2082 P1548 P2148 P2153
open P598 (BornAt nodeAt KidMatch SamePassage SameEnd)
open P1996 (span)
open P2067 (Alive)

variable {W U : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' b h h' : S12.Address} {i i' j : ℕ} {P P' : Part} {x : Sph} {τ τ' τ₁ : ℝ≥0} {k k₁ : Fin 2}

/-- The route is on the edge of a child when it cuts it off. -/
theorem point_core (F : Fine (tt r) V) (hb : BornAt r.1.1 a i k τ) : point (tt r) V a τ ∈ K13.core r.1.1 (P598.kid a i) := by
  have R := F.good.ready
  have h := R.touch F.good.core ((R.born a i k τ).1 hb)
  rw [show P598.kid a i = P873.child a i from P1860.kid_child a i]
  exact h

/-- **Two jumps at one point which cut off the same cell** are jumps of one caller. -/
theorem same_cut (F : Fine (tt r) V) (hb : BornAt r.1.1 a i k τ) (hb' : BornAt r.1.1 b j k₁ τ₁) (e : point (tt r) V a τ = point (tt r) V b τ₁) (hx : point (tt r) V a τ ∈ onSphere W)
    (hc : K13.core r.1.1 (P598.kid a i) ∩ onSphere W = K13.core r.1.1 (P598.kid b j) ∩ onSphere W) : a = b := by
  have G := F.good
  have hO : IsOpen (onSphere W) := P223.open_on W
  -- no cell strictly above the other
  have key : ∀ {a b : S12.Address} {i j : ℕ} {k k₁ : Fin 2} {τ τ₁ : ℝ≥0}, BornAt r.1.1 a i k τ → point (tt r) V a τ ∈ onSphere W → K13.core r.1.1 (P598.kid a i) ∩ onSphere W = K13.core r.1.1 (P598.kid b j) ∩ onSphere W →
      P598.kid b j <+: P598.kid a i → P598.kid b j = P598.kid a i := fun {a b i j k k₁ τ τ₁} hb hx hc hp => by
    refine (prefix_kid (kid_ne b j).1 hp).resolve_right fun hba => ?_
    have al := born_alive hb
    obtain ⟨s, u, ℓ, rfl, u0, ul, h3, -, -, h6⟩ := around F al.1 al.2 hx
    obtain ⟨m, _, k', _, σ, _, -, m1, m2, m3, -⟩ := two_kids F (add_lt_add_right ul s) h3
    have hin := (P1996.kid_span m1 m2 m3).trans h6
    have h7 : K13.core r.1.1 (P598.kid a m) ⊆ K13.core r.1.1 (P598.kid a i) := fun y hy => (hc.superset ⟨kid_core G (kid_ne b j).1 hba m hy, hin hy⟩).1
    have hne : m ≠ i := by
      rintro rfl
      exact m2.ne (F.tree.once _ _ _ _ _ _ hb m1)
    obtain ⟨y, hy⟩ := cell_ne G.tour.tour (P598.kid a m)
    have hy' := h7 (by rw [show K13.core r.1.1 (P598.kid a m) = _ from G.core _]; exact subset_closure hy)
    rw [show K13.core r.1.1 (P598.kid a i) = _ from G.core _] at hy'
    exact disjoint_left.1 ((G.nest.apart a m i hne).closure_right (G.nest.opens _)) hy hy'
  have h1 := point_core F hb
  rw [show K13.core r.1.1 (P598.kid a i) = _ from G.core _] at h1
  obtain ⟨z, z1, z2⟩ := mem_closure_iff.1 h1 _ hO hx
  have z3 : z ∈ K13.core r.1.1 (P598.kid a i) := by rw [show K13.core r.1.1 (P598.kid a i) = _ from G.core _]; exact subset_closure z2
  have z4 := (hc.subset ⟨z3, z1⟩).1
  by_cases ho : Over (P598.kid a i) (P598.kid b j)
  · obtain ⟨m, hm⟩ := ho
    exact (kid_two (key (k₁ := k) (τ₁ := τ) hb' (e ▸ hx) hc.symm (prefix_up (kid_ne a i).1 hm))).1
  · have := (inside G (kid_ne b j).1 ⟨z, z2, z4⟩ ho).resolve_right fun k => (kid_ne a i).1 k.2
    exact (kid_two (key (k₁ := k) (τ₁ := τ) hb hx hc this)).1.symm

/-- **Corresponding jumps** are at corresponding places. -/
theorem near_bridge (L : Link W (tt r) (tt r') V V') (hS : SamePart (points W) r r' (.bridge a i) (.bridge a' i')) (hin : body r (.bridge a i) ⊆ onSphere W) : ∃ τ τ', Near W r.1.1 r'.1.1 a τ a' τ' := by
  obtain ⟨⟨k, τ, τ₁, b1, b2, b3⟩, hb⟩ := hS
  have al := born_alive b1
  have al' := born_alive b2
  have t1 := bridge_body L.one.tree b1
  have t2 := bridge_body L.two.tree b2
  rw [turn_point L.one al.1 al.2] at t1
  rw [turn_point L.two al'.1 al'.2] at t2
  have e : point (tt r) V a τ = point (tt r') V' a' τ₁ := singleton_injective (t1.symm.trans (hb.trans t2))
  have hx : point (tt r) V a τ ∈ onSphere W := hin (t1.symm ▸ mem_singleton _)
  obtain ⟨b, τ₂, N⟩ := near_of_mem L al.1 al.2 hx
  obtain ⟨j, c1, c2⟩ := N.born b1
  have e' := N.point_eq L
  obtain rfl : a' = b := same_cut (W := W) L.two b2 c1 (e.symm.trans e') (e ▸ hx) (b3.2.2.1.symm.trans c2.2.2.1)
  exact ⟨τ, τ₂, N⟩

/-- In every short passage a positive child is cut off. -/
def Rich (v : I01.SurfaceInput) : Prop := ∀ a (s t : ℝ≥0), s < t → Alive v a t → ∃ i k σ, BornAt v a i k σ ∧ s < σ ∧ σ < t ∧ P598.posAt v (P598.kid a i) = true

/-- What is used of the fields. -/
structure Hues (U : Window) (r r' : Full) : Prop where
  one : P1950.Reads r.1
  two : P1950.Reads r'.1
  walls : S10.SameLocalWalls (onSphere U) (S10.walls false r.1.2.1) (S10.walls false r'.1.2.1)
  rich : Rich r.1.1

/-- Rings which look alike in W have one colour. -/
theorem ring_blue (L : Link W (tt r) (tt r') V V') (H : Hues U r r') (hWU : onSphere W ⊆ onSphere U) (R : Ring W (tt r) (tt r') V V' h h') : P598.blueAt r.1.1 h = P598.blueAt r'.1.1 h' := by
  obtain ⟨p, p1, p2⟩ := kid_positive L.one.good h
  obtain ⟨p', q1, q2⟩ := kid_positive L.two.good h'
  refine colour_piece H.one H.two H.walls (P223.open_on W) hWU p1 q1 (p2.trans R.pos) (q2.trans R.pos') R.core ?_
  have e := loop_frontier L.one.good R.pos
  exact (show frontier (P598.core .marks r.1.1 h) = _ from e) ▸ R.meet

theorem pos_at (G : Good (tt r) V) : P598.posAt r.1.1 h = (V h).positive := by
  obtain ⟨p, p1, p2⟩ := kid_positive G h
  unfold P598.posAt
  rw [p1, ← p2]; rfl

/-- **Callers which correspond near a place have one colour.** -/
theorem near_blue (L : Link W (tt r) (tt r') V V') (H : Hues U r r') (hWU : onSphere W ⊆ onSphere U) (N : Near W r.1.1 r'.1.1 a τ a' τ') : P598.blueAt r.1.1 a = P598.blueAt r'.1.1 a' := by
  obtain ⟨s, s', u, ℓ, rfl, rfl, h3, h4, h5, h6, h7, h8⟩ := N.ex
  obtain ⟨i, k, σ, b1, b2, b3, b4⟩ := H.rich a (s + u) (s + ℓ) (add_lt_add_right h4 s) h5
  have hin := (P1996.kid_span b1 b2 b3).trans h7
  obtain ⟨x, rfl⟩ := exists_add_of_le (le_self_add.trans b2.le)
  have hx : x < ℓ := (add_lt_add_iff_left s).1 b3
  have hx0 : 0 < x := h3.trans ((add_lt_add_iff_left s).1 b2)
  obtain ⟨p, p', -, -, -, -, -, -, -, g, -⟩ := h8 0 ℓ h3 h4 le_rfl
  rw [add_zero, add_zero, add_tsub_cancel_left] at g
  obtain ⟨i', -, hK⟩ := (g x k hx0 hx.le).1 i b1
  have hp : (V (P598.kid a i)).positive = true := (pos_at L.one.good).symm.trans b4
  have hl := ring_mem L.one.good hp 0
  have R := kid_ring L hK hp ⟨_, hl, hin (loop_core L.one.good hp hl)⟩
  have e := ring_blue L H hWU R
  rw [show P598.blueAt r.1.1 (P598.kid a i) = _ from P1950.blue_kid _ a i, show P598.blueAt r'.1.1 (P598.kid a' i') = _ from P1950.blue_kid _ a' i',
    show P598.posAt r.1.1 (K13.kid a i) = true from b4, show P598.posAt r'.1.1 (K13.kid a' i') = true from (pos_at L.two.good).trans R.pos'] at e
  simpa using e

/-- **Callers of corresponding parts have one colour.** -/
theorem home_blue (L : Link W (tt r) (tt r') V V') (H : Hues U r r') (hWU : onSphere W ⊆ onSphere U) (hP : Proper r.1.1 P) (hS : SamePart (points W) r r' P P') (hin : body r P ⊆ onSphere W) :
    (P.home = none ∧ P'.home = none) ∨ ∃ a a', P.home = some a ∧ P'.home = some a' ∧ P598.blueAt r.1.1 a = P598.blueAt r'.1.1 a' := by
  cases P with
  | sweep a e f =>
    cases P' <;> first | exact hS.elim | skip
    obtain ⟨_, _, N⟩ := (work_sweep L hP hS hin).near
    exact .inr ⟨_, _, rfl, rfl, near_blue L H hWU N⟩
  | rest a e =>
    cases P' <;> first | exact hS.elim | skip
    obtain ⟨_, _, N⟩ := (work_rest L hP hS hin).near
    exact .inr ⟨_, _, rfl, rfl, near_blue L H hWU N⟩
  | bridge a i =>
    cases P' <;> first | exact hS.elim | skip
    obtain ⟨_, _, N⟩ := near_bridge L hS hin
    exact .inr ⟨_, _, rfl, rfl, near_blue L H hWU N⟩
  | slice a i e f =>
    cases P' with
    | slice a' i' e' f' =>
      have R := ring_of_slice L hP hS hin
      have e := ring_blue L H hWU R
      rw [show P598.blueAt r.1.1 (P598.kid a i) = _ from P1950.blue_kid _ a i, show P598.blueAt r'.1.1 (P598.kid a' i') = _ from P1950.blue_kid _ a' i',
        show P598.posAt r.1.1 (K13.kid a i) = true from (pos_at L.one.good).trans R.pos, show P598.posAt r'.1.1 (K13.kid a' i') = true from (pos_at L.two.good).trans R.pos'] at e
      exact .inr ⟨_, _, rfl, rfl, by simpa using e⟩
    | _ => exact hS.elim
  | central e f => cases P' <;> first | exact hS.elim | exact .inl ⟨rfl, rfl⟩

end CriticalFK.P2176
