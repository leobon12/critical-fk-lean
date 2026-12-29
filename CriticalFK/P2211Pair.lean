import CriticalFK.P2211One

/-! P2211, part 2: **two copies** (nothing random). If the callers of kind 0 whose rim meets O₁ have partners with the same trace in X and the same interior side (`Pals`), then the two copies
have the same loops there (`same_loops`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2211
open CriticalFK.I01
open S07 P1862 P1552 K13
open P598 (Inside)

abbrev dom (D : Data) (p : ℕ) : Set ℂ := points (caller D.1 p).node.domain

/-- A caller of kind 0 whose rim meets O₁. -/
structure Near (O₁ : Window) (D : Data) (p : ℕ) : Prop where
  met : Met D.1 p
  kind : (caller D.1 p).kind = 0
  rim : (frontier (dom D p) ∩ points O₁).Nonempty
  dom : (dom D p ∩ points O₁).Nonempty

/-- Every caller of kind 0 near O₁ has a partner with the same side and the same trace in X. -/
def Pals (O₁ X : Window) (D E : Data) : Prop :=
  ∀ p, Near O₁ D p → ∃ q, Met E.1 q ∧ (caller E.1 q).kind = 0 ∧ (caller D.1 p).interiorSide = (caller E.1 q).interiorSide ∧ dom D p ∩ points X = dom E q ∩ points X

variable {w w' : Full} {V V' : Visits}

theorem open_on (O : Window) : IsOpen (onSphere O) := P202.isOpen_onSphere O

theorem mem_reg (H : Ok w) {p : ℕ} (hp : Met w.2.1 p) {z : ℂ} : pt z ∈ region (tr w) p ↔ z ∈ dom w.2 p := P2072.region_mem H.room.facts hp

/-- The rim on the sphere and in the plane. -/
theorem near_of (H : Ok w) {O₁ : Window} {p : ℕ} (hp : Met w.2.1 p) (hk : (caller w.2.1 p).kind = 0) {x : Sph} (hO : x ∈ onSphere O₁)
    (hx : x ∈ closure (region (tr w) p)) (hx' : x ∉ region (tr w) p) : Near O₁ w.2 p := by
  obtain ⟨z, hz, rfl⟩ := hO
  have e : (pt : ℂ → Sph) ⁻¹' region (tr w) p = dom w.2 p := Set.ext fun y => mem_reg H hp
  have h1 : z ∈ closure (dom w.2 p) := by
    rw [← e]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_closure_eq_closure_preimage OnePoint.continuous_coe (region (tr w) p)).subset hx
  refine ⟨hp, hk, ⟨z, ⟨h1, fun h => hx' ((mem_reg H hp).2 (interior_subset h))⟩, hz⟩, ?_⟩
  obtain ⟨y, h2, h3⟩ := mem_closure_iff.1 h1 _ O₁.isOpen hz
  exact ⟨y, h3, h2⟩

/-- Callers which look the same in O have the same region in O. -/
theorem look (H : Ok w) (H' : Ok w') {n m : ℕ} (hn : Met w.2.1 n) (hm : Met w'.2.1 m) {O : Window} (h : Look O w.2 n w'.2 m) {z : Sph} (hz : z ∈ onSphere O)
    (hr : z ∈ region (tr w) n) : z ∈ region (tr w') m := by
  obtain ⟨y, hy, rfl⟩ := hz
  have h1 := congrArg S11.CellPattern.domain h.1
  have e : ∀ C : S11.UnroutedCaller, points (S11.restrictCaller C O []).domain = points C.node.domain ∩ points O := fun C =>
    (C.node.domain.isOpen.inter O.isOpen).interior_eq
  have h2 : dom w.2 n ∩ points O = dom w'.2 m ∩ points O := by
    rw [← e, ← e, h1]
  have h3 : y ∈ dom w.2 n ∩ points O := ⟨(mem_reg H hn).1 hr, hy⟩
  rw [h2] at h3
  exact (mem_reg H' hm).2 h3.1

/-- Near a point of a route in O the region has points outside of a given loop. -/
theorem beside (H : Ok w) (hV : Tour w V) {n : ℕ} (hn : Visited V n) {O : Window} {j : ℕ} {v : ℝ≥0} (hv : (v : ℝ≥0∞) < life w.2 n j) (hO : track w.2 n j v ∈ onSphere O)
    {A : Set Sph} (hA : A ∈ P2040.loops w.2 n) : ∃ z ∈ onSphere O, z ∈ region (tr w) n ∧ z ∉ A := by
  have hm := met hV hn
  have N := H.nice n hm
  obtain ⟨τ, S⟩ := H.split
  obtain ⟨g, σ, u, h0, hu, hj, rfl⟩ := hA
  obtain ⟨k, hk, ek⟩ := N.exists_piece h0 hu hj.ne'
  obtain ⟨e, k', h1, h2, h3, z, ⟨y, hy, rfl⟩, hz⟩ := P2161.busy N.fan hv hO u (τ n g j)
  have s1 := (H.room.good.pieces n hm).sub _ _ _ hk
  have s2 := (H.room.good.pieces n hm).sub _ _ _ h1
  refine ⟨_, hz, mem_image_of_mem _ (s2.1 hy), fun h => ?_⟩
  rw [ek] at h
  obtain ⟨y', hy', e'⟩ := h
  have e2 : y' = y := P1862.inj H.room.good hm (s1.1 hy') (s2.1 hy) e'
  exact disjoint_left.1 (P2161.apart_piece (S n hm) (H.room.good.pieces n hm) N.fan.matched hk (fun h => absurd hj h) h1 h2 h3) hy (e2 ▸ hy')

/-- **The same loops.** -/
theorem same_loops (H : Ok w) (H' : Ok w') (hV : Tour w V) (hV' : Tour w' V') {O₁ O X : Window} (hO : points O₁ ⊆ points O) (hX : points O ⊆ points X)
    (hP : Pals O₁ X w.2 w'.2) : P2040.SameLoops O₁ O X w V w' V' := by
  intro n m hn hm hL j k v v' hv hv' hx hxO A hA hxA
  have mn := met hV hn
  have mm := met hV' hm
  have G' := H'.room.good
  obtain ⟨j₀, σ₀, u₀, a1, a2, a3, a4⟩ := id hA
  obtain ⟨p, p1, p2, p3, p4⟩ := born H hV hn a1 a2 a3
  rw [← a4] at p3
  have hxn : track w.2 n j v ∉ region (tr w) p := p3 ▸ (H.nice n mn).off hA hv
  obtain ⟨q, q1, q2, q3, q4⟩ := hP p (near_of H p1 p2 hxO (p3 ▸ hxA) hxn)
  -- the traces in X
  have tX : ∀ z ∈ onSphere X, z ∈ region (tr w') q ↔ z ∈ A := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← p3, mem_reg H' q1, mem_reg H p1]
    have := Set.ext_iff.1 q4 y
    exact ⟨fun h => (this.2 ⟨h, hy⟩).1, fun h => (this.1 ⟨h, hy⟩).1⟩
  have hOX : onSphere O ⊆ onSphere X := image_mono hX
  have hxO' := image_mono hO hxO
  obtain ⟨y, y1, y2⟩ := mem_closure_iff.1 hxA _ (open_on O) hxO'
  have y3 := look H H' mn mm hL y1 (((H.nice n mn).sub hA).2.2 y2)
  have y4 := (tX y (hOX y1)).2 y2
  obtain ⟨z, z1, z2, z3⟩ := beside H hV hn hv hxO' hA
  have z4 := look H H' mn mm hL z1 z2
  have z5 : z ∉ region (tr w') q := fun h => z3 ((tX z (hOX z1)).1 h)
  -- the partner lies in the region of m
  have hs : region (tr w') q ⊆ region (tr w') m := by
    obtain ⟨τ, S⟩ := H'.split
    obtain ⟨a₀, ha₀⟩ := id hm
    obtain ⟨b₀, hb₀⟩ := visited H' hV' q1 q2
    obtain ⟨a, c1, c2⟩ := P2037.entrance (r := tr w') hV'.1 a₀
    obtain ⟨b, d1, d2⟩ := P2037.entrance (r := tr w') hV'.1 b₀
    have ra := (P2037.fresh_of (r := tr w') hV'.1 c1).2.2
    have rb := (P2037.fresh_of (r := tr w') hV'.1 d1).2.2
    rw [← P2037.run_caller (r := tr w') hV'.1 c2, ha₀] at ra
    rw [← P2037.run_caller (r := tr w') hV'.1 d2, hb₀] at rb
    rcases P2161.two_fresh G' (fun n hn => (S n hn).disj) hV'.1 c1 d1 with h | h | h
    · rw [← ra, ← rb]; exact P2037.below_reg G' hV'.1 h
    · have := P2037.below_reg G' hV'.1 h
      rw [ra, rb] at this
      exact absurd (this z4) z5
    · rw [← P2037.run_caller (r := tr w') hV'.1 c2, ← P2037.run_caller (r := tr w') hV'.1 d2, ha₀, hb₀] at h
      exact absurd y4 (disjoint_left.1 h y3)
  have hxX := hOX hxO'
  have x1 : track w.2 n j v ∈ closure (region (tr w') q) := mem_closure_iff.2 fun N hN hxN => by
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := mem_closure_iff.1 hxA _ (hN.inter (open_on X)) ⟨hxN, hxX⟩
    exact ⟨t, t1, (tX t t2).2 t3⟩
  have x2 : track w.2 n j v ∉ region (tr w') q := fun h => hxn (p3 ▸ (tX _ hxX).1 h)
  rw [hx] at x1 x2
  have hA' := loop_of H' hV' hm q1 q2 hs (fun e => z5 (e ▸ z4)) hv' x1 x2
  refine ⟨_, hA', ?_, fun i i' σ σ' u u' b1 b2 b3 b4 c1 c2 c3 c4 => ?_⟩
  · ext t; exact ⟨fun h => ⟨(tX t h.2).1 h.1, h.2⟩, fun h => ⟨(tX t h.2).2 h.1, h.2⟩⟩
  · obtain ⟨p', l1, l2, l3, l4⟩ := born H hV hn b1 b2 b3
    obtain ⟨q', g1, g2, g3, g4⟩ := born H' hV' hm c1 c2 c3
    have e1 := P2072.number H.room.good H.room.facts l1 p1 (l3.trans (b4.trans p3.symm)) (l2.trans p2.symm)
    have e2 := P2072.number G' H'.room.facts g1 q1 (g3.trans c4) (g2.trans q2.symm)
    subst e1 e2
    have h : S07.toBool σ = S07.toBool σ' := by rw [← l4, ← g4, q3]
    cases σ <;> cases σ' <;> first | rfl | cases h

end CriticalFK.P2211
#print axioms CriticalFK.P2211.same_loops
