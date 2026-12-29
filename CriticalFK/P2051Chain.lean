import CriticalFK.P2051Defs
import CriticalFK.P656Boundary
import CriticalFK.P482Strip
import CriticalFK.P1856Settle

/-! P2051: walks along the slots of a piece. A sequence of places, each on one of finitely many lines, whose steps are short and in which two places on the same line are near,
stays near its start (`walk_near`). So in a scene which fits a place at the slot m is found near every slot whose neighbour is known (`chain`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2051
open I01 P1856

/-! ### Flags -/
section flags
variable (S : Scene)

theorem opp_edge (t : Fl S) : (opp S t).1.1 = t.1.1 := by
  unfold opp side
  split
  · rfl
  · simp [ST1.across, ST1.edgeFlip]
theorem opp_opp (t : Fl S) : opp S (opp S t) = t := by
  have h : side S (opp S t) = side S t := by unfold side; rw [opp_edge]
  rw [opp, h]
  exact P70.across_involutive _ _ _
theorem side_opp (t : Fl S) : side S (opp S t) = side S t := by unfold side; rw [opp_edge]
theorem opp_bit (t : Fl S) : (opp S t).2 = !t.2 := P70.across_bit _ _ _

theorem label_seam (t : Fl S) : label S (S03.seam S.map t) = label S t := by
  unfold label; rw [P70.triangleOf_seam]
theorem label_cases {t u : Fl S} (h : label S t = label S u) : u = t ∨ u = S03.seam S.map t := by
  have h1 := P656.sideNumber_injective h
  exact (P70.triangleOf_eq_iff S.map t u).1 (Sum.inr_injective h1)
/-- A flag is given by the label of its base and its half. -/
theorem label_bit {t u : Fl S} (h : label S t = label S u) (hb : t.2 = u.2) : t = u := by
  rcases label_cases S h with e | e
  · exact e.symm
  · exfalso
    have : u.2 = !t.2 := by rw [e]; exact P70.across_bit _ _ _
    rw [hb] at this
    cases h' : u.2 <;> simp [h'] at this

theorem corner_side (i : Fin 3) : ∃ p : ST1.Triangle, ST1.barycentric p i = 0 := by
  fin_cases i
  · exact ⟨ST1.triangleCorner 1, by simp [ST1.barycentric, ST1.triangleCorner]⟩
  · exact ⟨ST1.triangleCorner 0, by simp [ST1.barycentric, ST1.triangleCorner]⟩
  · exact ⟨ST1.triangleCorner 0, by simp [ST1.barycentric, ST1.triangleCorner]⟩

theorem tile_across (t : Fl S) (i : Fin 3) : (S.tile t ∩ S.tile (ST1.across S.map.1.val i t)).Nonempty := by
  obtain ⟨p, hp⟩ := corner_side i
  refine ⟨S.real.placement (ST1.flagInclusion S.map.1.val t p), ⟨_, ⟨p, rfl⟩, rfl⟩, ⟨_, ⟨p, rfl⟩, ?_⟩⟩
  congr 1
  exact (Quotient.sound (Relation.EqvGen.rel _ _ ⟨i, hp, rfl⟩)).symm

theorem tile_nonempty (t : Fl S) : (S.tile t).Nonempty := (tile_across S t 0).mono inter_subset_left
theorem tile_opp (t : Fl S) : (S.tile t ∩ S.tile (opp S t)).Nonempty := tile_across S t _
theorem tile_same {t u : Fl S} (h : label S t = label S u) : (S.tile t ∩ S.tile u).Nonempty := by
  rcases label_cases S h with rfl | rfl
  · obtain ⟨x, hx⟩ := tile_nonempty S u; exact ⟨x, hx, hx⟩
  · exact tile_across S t _

variable {S}
theorem spot_eq {a : Spot} {t : Fl S} (h : S.flag a = some t) : S.spot a = S.tile t := by simp [Scene.spot, h]

/-- Two tiles with a common point: every point of one is within 2η of every point of the other. -/
theorem fine_step {η : ℝ} (hf : S.Fine η) {t u : Fl S} (h : (S.tile t ∩ S.tile u).Nonempty) {x y} (hx : x ∈ S.tile t) (hy : y ∈ S.tile u) :
    dist x y ≤ 2 * η := by
  obtain ⟨z, h1, h2⟩ := h
  linarith [dist_triangle x z y, hf t x hx z h1, hf u z h2 y hy]
end flags

/-! ### A walk on finitely many lines -/

/-- `P i a`: the place a can stand at step i. `on a i l`: at step i the place a lies on the line l. Two places of one line are within κ, a step can be made with length ≤ β as long
as one is within R of the start. Then there is a place at every step, within |L| (κ + β). -/
theorem walk_near {A Λ : Type} (P : ℕ → A → Prop) (on : A → ℕ → Λ → Prop) (d : A → ℝ → Prop) (L : Finset Λ) {κ β D₀ R : ℝ} (n : ℕ)
    (hκ : 0 ≤ κ) (hβ : 0 ≤ β) (dm : ∀ a r r', r ≤ r' → d a r → d a r')
    (hon : ∀ i a, i ≤ n → P i a → ∃ l ∈ L, on a i l)
    (hsame : ∀ i i' a a' l r, i ≤ n → i' ≤ n → P i a → P i' a' → on a i l → on a' i' l → d a r → r ≤ R → d a' (r + κ))
    (hstep : ∀ i a r, i < n → P i a → d a r → r ≤ R → ∃ a', P (i+1) a' ∧ d a' (r + β))
    {a₀ : A} (h0 : P 0 a₀) (hd : d a₀ D₀) (hR : D₀ + L.card * (κ + β) ≤ R) :
    ∃ a, P n a ∧ d a (D₀ + L.card * (κ + β)) := by
  have hc (V : Finset Λ) (hV : V ⊆ L) : D₀ + (V.card : ℝ) * (κ + β) ≤ R := by
    have : (V.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hV
    nlinarith
  have key : ∀ i ≤ n, ∃ V ⊆ L, 1 ≤ V.card ∧ (∀ l ∈ V, ∃ i' ≤ i, ∃ a, P i' a ∧ on a i' l ∧ d a (D₀ + ((V.card : ℝ) - 1) * (κ + β))) ∧
      ∃ a, P i a ∧ (∃ l ∈ V, on a i l) ∧ d a (D₀ + ((V.card : ℝ) - 1) * (κ + β) + κ) := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨l, hl, ho⟩ := hon 0 a₀ (Nat.zero_le _) h0
      refine ⟨{l}, by simpa using hl, by simp, ?_, a₀, h0, ⟨l, by simp, ho⟩, dm _ _ _ (by simp [hκ]) hd⟩
      intro l' hl'
      obtain rfl := Finset.mem_singleton.1 hl'
      exact ⟨0, le_rfl, a₀, h0, ho, dm _ _ _ (by simp) hd⟩
    | succ i ih =>
      intro hi
      obtain ⟨V, hV, h1, h2, a, h3, -, h4⟩ := ih (by omega)
      have hV1 : (1:ℝ) ≤ V.card := by exact_mod_cast h1
      have hb := hc V hV
      obtain ⟨a', h5, h6⟩ := hstep i a _ (by omega) h3 h4 (by nlinarith)
      obtain ⟨l, hl, ho⟩ := hon (i+1) a' hi h5
      by_cases hlV : l ∈ V
      · obtain ⟨i', hi', b, h7, h8, h9⟩ := h2 l hlV
        refine ⟨V, hV, h1, fun l' hl' => ?_, a', h5, ⟨l, hlV, ho⟩, hsame i' (i+1) b a' l _ (by omega) hi h7 h5 h8 ho h9 (by nlinarith)⟩
        obtain ⟨j, hj, b', k⟩ := h2 l' hl'
        exact ⟨j, by omega, b', k⟩
      · have hcard : ((insert l V).card : ℝ) = V.card + 1 := by rw [Finset.card_insert_of_notMem hlV]; push_cast; ring
        refine ⟨insert l V, Finset.insert_subset hl hV, by rw [Finset.card_insert_of_notMem hlV]; omega, fun l' hl' => ?_, a', h5,
          ⟨l, Finset.mem_insert_self _ _, ho⟩, dm _ _ _ ?_ h6⟩
        · rcases Finset.mem_insert.1 hl' with rfl | hl'
          · exact ⟨i+1, le_rfl, a', h5, ho, dm _ _ _ (by rw [hcard]; ring_nf; nlinarith) h6⟩
          · obtain ⟨j, hj, b', k1, k2, k3⟩ := h2 l' hl'
            exact ⟨j, by omega, b', k1, k2, dm _ _ _ (by rw [hcard]; nlinarith) k3⟩
        · rw [hcard]; nlinarith
  obtain ⟨V, hV, h1, -, a, h2, -, h3⟩ := key n le_rfl
  refine ⟨a, h2, dm _ _ _ ?_ h3⟩
  have : (V.card : ℝ) ≤ L.card := by exact_mod_cast Finset.card_le_card hV
  nlinarith

/-! ### The chain in a scene -/

/-- All points of the place a (in the drawing of S) are within r of o. -/
def Within (S : Scene) (o : ST1.Sphere) (a : Spot) (r : ℝ) : Prop := ∀ x ∈ S.spot a, dist x o ≤ r

/-- The place a is open in S', stands at the slot (y,n) of the piece k there. -/
def Stands (S' : Scene) (k y n : ℕ) (a : Spot) : Prop :=
  ∃ t y' p, S'.flag a = some t ∧ Slot S' k y n (label S' t) ∧ Open S' a y' p

/-- What one needs to compare the drawing of S' with the one of S. -/
structure Drawn (S S' : Scene) (η : ℝ) (Z : Set ℂ) : Prop where
  fine : S'.Fine η
  covers : S'.Covers Z
  rim : ∀ a y p, Rim S' a y p ↔ Rim S a y p
  line : ∀ k y q σ w, Line S k y q σ w ↔ Line S' k y q σ w
  close : ∀ a t u, S.flag a = some t → S'.flag a = some u → (S.tile t ∩ pt '' Z).Nonempty ∨ (S'.tile u ∩ pt '' Z).Nonempty →
    ∀ x ∈ S.tile t, ∀ x' ∈ S'.tile u, dist x x' ≤ 2 * η

theorem open_flag {S : Scene} {a : Spot} {y p : ℕ} (h : Rim S a y p) : ∃ t, S.flag a = some t := h.imp fun _ h => h.1

/-- **The chain.** From a place at the slot g 0 to a place at the slot g n, along consecutive slots which are all occupied. -/
theorem chain {S S' : Scene} {η κ ρ R : ℝ} {Z : Set ℂ} {N : ℕ} (hη : 0 ≤ η) (hκ : 0 ≤ κ) (F' : Facts S' N) (G' : Cover S' N) (D : Drawn S S' η Z)
    (hM : PortMesh Z κ ρ S) {o : ST1.Sphere} (ho : ∀ x, dist x o ≤ R + 20 * η → x ∈ pt '' Z) {k y : ℕ} (hk : ∃ c u, c.1 = k ∧ S'.flag c = some u) (g : ℕ → ℕ) (n : ℕ)
    (hg : ∀ i < n, g (i+1) = g i + 1 ∨ g i = g (i+1) + 1) (hs : ∀ i ≤ n, ∃ v, Slot S' k y (g i) v)
    (hd : ∀ i ≤ n, ∀ j ≤ n, |(g i : ℝ) - g j| ≤ ρ * S.real.scale) {a₀ : Spot} (h0 : Stands S' k y (g 0) a₀) {D₀ : ℝ} (hD : Within S o a₀ D₀)
    (hR : D₀ + N * (κ + 10 * η) ≤ R) :
    ∃ a, Stands S' k y (g n) a ∧ Within S o a (D₀ + N * (κ + 10 * η)) := by
  have hfin : {l : (ℕ × ℕ) × ℤ × ℤ | Line S' k y l.1 l.2.1 l.2.2}.Finite :=
    Set.finite_of_encard_le_coe (G'.lines k y)
  let L := hfin.toFinset
  have hL : (L.card : ℝ) ≤ N := by
    have h1 := G'.lines k y
    rw [hfin.encard_eq_coe_toFinset_card] at h1
    exact_mod_cast h1
  have near_of {a : Spot} {t : Fl S} {r : ℝ} (ha : S.flag a = some t) (hw : Within S o a r) (hr : r ≤ R) : (S.tile t ∩ pt '' Z).Nonempty := by
    obtain ⟨x, hx⟩ := tile_nonempty S t
    exact ⟨x, hx, ho x (by have := hw x (by rwa [spot_eq ha]); linarith)⟩
  have hpos : (0:ℝ) ≤ κ + 10 * η := by linarith
  have hLR : D₀ + L.card * (κ + 10 * η) ≤ D₀ + N * (κ + 10 * η) := by nlinarith
  suffices H : ∃ a, Stands S' k y (g n) a ∧ Within S o a (D₀ + L.card * (κ + 10 * η)) from
    H.imp fun a h => ⟨h.1, fun x hx => (h.2 x hx).trans hLR⟩
  refine walk_near (A := Spot) (Λ := (ℕ × ℕ) × ℤ × ℤ) (fun i a => Stands S' k y (g i) a)
    (fun a i l => ∃ p, l.1.1 = a.1 ∧ Open S' a l.1.2 p ∧ Line S' k y l.1 l.2.1 l.2.2 ∧ (g i : ℤ) = l.2.1 * p + l.2.2) (Within S o) L (R := R) n hκ
    (by linarith : (0:ℝ) ≤ 10 * η) (fun a r r' h hw x hx => (hw x hx).trans h)
    (fun i a _ hP => ?_) (fun i i' a a' l r hi hi' _ _ hl hl' hw hr => ?_) (fun i a r hi hP hw hr => ?_) h0 hD (hLR.trans hR)
  · obtain ⟨t, y', p, h1, h2, h3⟩ := hP
    obtain ⟨t', h4, h5⟩ := h3
    obtain rfl : t = t' := Option.some.inj (h1.symm.trans h4)
    obtain ⟨σ, w, h6, h7⟩ := G'.onLine k y (g i) _ (a.1,y') p h2 h5
    exact ⟨((a.1,y'),σ,w), hfin.mem_toFinset.2 h6, p, rfl, ⟨t, h4, h5⟩, h6, h7⟩
  · obtain ⟨p, e1, h1, h2, h3⟩ := hl
    obtain ⟨p', e1', h1', -, h3'⟩ := hl'
    have o1 := (D.rim _ _ _).1 h1.toRim
    have o2 := (D.rim _ _ _).1 h1'.toRim
    obtain ⟨t, ht⟩ := open_flag o1
    have hN : S.Near Z a := by unfold Scene.Near; rw [spot_eq ht]; exact near_of ht hw hr
    have hp : |(p : ℝ) - p'| ≤ ρ * S.real.scale := by
      have h4 := hd i hi i' hi'
      have h5 : ((g i : ℝ) - g i') = l.2.1 * ((p : ℝ) - p') := by
        have : (g i : ℤ) - g i' = l.2.1 * ((p : ℤ) - p') := by rw [h3, h3']; ring
        exact_mod_cast this
      rw [h5, abs_mul] at h4
      rcases G'.signs _ _ _ _ _ h2 with hs | hs <;> rw [hs] at h4 <;> simpa using h4
    intro x' hx'
    obtain ⟨x, hx⟩ := hN
    have h6 := hM a a' _ p p' (e1.symm.trans e1') o1 o2 hp ⟨x, hx⟩ x hx.1 x' hx'
    have h7 := hw x hx.1
    linarith [dist_triangle x' x o, dist_comm x x']
  · obtain ⟨t, y', p, h1, h2, h3⟩ := hP
    obtain ⟨u, hu⟩ := open_flag ((D.rim _ _ _).1 h3.toRim)
    have hN := near_of hu hw hr
    obtain ⟨x, hx, -⟩ := id hN
    have hx0 : dist x o ≤ r := hw x (by rwa [spot_eq hu])
    obtain ⟨v, hv⟩ := hs (i+1) hi
    obtain ⟨t₁, rfl⟩ := F'.slotBase _ _ _ _ hv
    -- the next label belongs to a triangle with a common corner
    have hT : ∃ t' u', label S' t' = label S' t ∧ label S' u' = label S' t₁ ∧ (S'.tile t' ∩ S'.tile u').Nonempty := by
      rcases hg i hi with e | e
      · rw [e] at hv; exact F'.touch k y (g i) t t₁ h2 hv
      · rw [e] at h2
        obtain ⟨u', t', e1, e2, e3⟩ := F'.touch k y (g (i+1)) t₁ t hv h2
        exact ⟨t', u', e2, e1, by rwa [inter_comm]⟩
    obtain ⟨t', u', e1, e2, e3⟩ := hT
    obtain ⟨z, hz1, hz2⟩ := e3
    have hzx : dist z o ≤ r + 4 * η := by
      obtain ⟨x', hx'⟩ := tile_nonempty S' t
      have k1 := D.close a u t hu h1 (Or.inl hN) x hx x' hx'
      have k2 := fine_step D.fine (tile_same S' e1.symm) hx' hz1
      linarith [dist_triangle z x' o, dist_triangle x' x o, dist_comm x x', dist_comm x' z]
    have hN' : (S'.tile u' ∩ pt '' Z).Nonempty := ⟨z, hz2, ho z (by linarith)⟩
    rw [← e2] at hv
    obtain ⟨a', y₁, p₁, k1, k2⟩ := G'.openSlot Z D.covers k y (g (i+1)) u' hv hk hN'
    refine ⟨a', ⟨u', y₁, p₁, k1, hv, k2⟩, fun x₁ hx₁ => ?_⟩
    obtain ⟨u₁, hu₁⟩ := open_flag ((D.rim _ _ _).1 k2.toRim)
    rw [spot_eq hu₁] at hx₁
    have k3 := D.close a' u₁ u' hu₁ k1 (Or.inr hN') x₁ hx₁ z hz2
    linarith [dist_triangle x₁ z o]

end CriticalFK.P2051
