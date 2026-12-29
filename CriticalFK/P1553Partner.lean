import CriticalFK.P1553Follow

/-! P1553: from `Follow` to `Partner`: the address b has the same sides, children, signs and the same remaining cell. No probability here. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1553
open CriticalFK.I01
open P1552
open P598 (SameChild kid)

section Two
variable {W P O : Window} {w w' : Full} {V V' : Visits}

/-- The own branch of the address b which follows: its end, and its agreement with the branch (m,k). -/
structure Own (w : Full) (n j : ℕ) (u₀ : ℝ≥0) (w' : Full) (m k g : ℕ) (γ₀ H : ℝ≥0) : Prop where
  life : P1552.life w'.2 m g = ((γ₀ + H : ℝ≥0) : ℝ≥0∞)
  aim : aim w'.2 m g = P1553.aim w'.2 m k
  own : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < P1552.life w'.2 m g ∧ Agree w'.2 m g k (γ₀ + x)
  track : ∀ x < H, P1552.track w'.2 m g (γ₀ + x) = P1552.track w.2 n j (u₀ + x)

theorem time_iff {D : K13.Data} {n j : ℕ} {u H : ℝ≥0} (h : P1552.life D n j = ((u + H : ℝ≥0) : ℝ≥0∞)) (x : ℝ≥0) :
    ((u + x : ℝ≥0) : ℝ≥0∞) < P1552.life D n j ↔ x < H := by
  rw [h]
  exact ⟨fun hx => (add_lt_add_iff_left u).1 (by exact_mod_cast hx),fun hx => by exact_mod_cast (add_lt_add_iff_left u).2 hx⟩

section Lemmas
variable {a b : S12.Address} {m k : ℕ} {u₀ γ₀ H : ℝ≥0}

theorem Follow.own (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b) :
    Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H := by
  have own : ∀ x < H, ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < P1552.life w'.2 m (V' b).goal ∧ Agree w'.2 m (V' b).goal k (γ₀ + x) := fun x hx => by
    obtain ⟨-,-,R,d3,d4,-,d6⟩ := hf.covers x hx
    exact ⟨lt_trans (by exact_mod_cast d3) d4,fun q hq => d6 q (hq.trans d3.le)⟩
  have own_track := fun x hx => (((own x hx).2 _ le_rfl).1).trans (hf.run x hx).2
  have harr := hF.arrives _ ⟨a,rfl⟩ (V a).goal
  rw [hf.life, ENNReal.toNNReal_coe, hf.aim] at harr
  obtain ⟨lg,ag⟩ := ends_there h'.level hF' (κ := (V' b).goal) hf.right hf.pos (harr.comp (shift_tendsto u₀ H)) fun x hx => ⟨(own x hx).1,own_track x hx⟩
  exact ⟨lg,ag,own,own_track⟩

theorem Follow.sides (hF : Finish w V) (hF' : Finish w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) (σ : S07.Side) :
    ∀ x < H, side w.2 (V a).caller (V a).goal σ (u₀ + x) = side w'.2 m (V' b).goal σ (γ₀ + x) := by
  have hinc : ∀ x < H, side w.2 (V a).caller (V a).goal σ (u₀ + x) - side w'.2 m (V' b).goal σ (γ₀ + x) =
      side w.2 (V a).caller (V a).goal σ u₀ - side w'.2 m (V' b).goal σ γ₀ := fun x hx => by
    have h3 := hf.incr σ x hx
    have h4 := (((ho.own x hx).2 _ le_rfl).2 σ).1
    have h5 := (((ho.own x hx).2 γ₀ le_self_add).2 σ).1
    linarith
  have hne : (𝓝[<] H).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hf.pos⟩
  have z1 := hF.zero _ ⟨a,rfl⟩ (V a).goal σ
  rw [hf.life, ENNReal.toNNReal_coe] at z1
  have z2 := hF'.zero m hf.right (V' b).goal σ
  rw [ho.life, ENNReal.toNNReal_coe] at z2
  have z3 := (z1.comp (shift_tendsto u₀ H)).sub (z2.comp (shift_tendsto γ₀ H))
  have z4 : Tendsto (fun _ : ℝ≥0 => side w.2 (V a).caller (V a).goal σ u₀ - side w'.2 m (V' b).goal σ γ₀) (𝓝[<] H) (𝓝 (0 - 0)) :=
    z3.congr' (eventually_nhdsWithin_of_forall fun x hx => hinc x hx)
  have hc := tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[<] H)) z4
  intro x hx
  have := hinc x hx
  linarith

theorem Follow.jump_iff (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) {x : ℝ≥0} (hx : x < H) (h0 : 0 < x) (σ : S07.Side) :
    P1552.jump w.2 (V a).caller (V a).goal σ (u₀ + x) ≠ 0 ↔ P1552.jump w'.2 m (V' b).goal σ (γ₀ + x) ≠ 0 := by
  obtain ⟨r,ρ,M⟩ := hf.meet x hx
  have p1 : 0 < u₀ + x := add_pos_of_nonneg_of_pos zero_le h0
  have p2 : 0 < γ₀ + x := add_pos_of_nonneg_of_pos zero_le h0
  obtain ⟨h1,h2,-⟩ := hR.jumps _ _ _ _ _ _ _ _ M p1 p2 σ
  rw [((((ho.own x hx).2 _ le_rfl).2 σ).2 p2).1, ne_iff_lt_or_gt, ne_iff_lt_or_gt, h1, h2]

theorem Follow.self (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b) (hau : (V a).start ≤ u₀) {x : ℝ≥0} (hx : x < H) :
    Covers w.2 V (V a).caller (V a).goal (u₀ + x) a := by
  obtain ⟨y,h1,h2⟩ := exists_between hx
  exact covers_self a (hau.trans le_self_add) ((add_lt_add_iff_left u₀).2 h1) ((time_iff hf.life y).2 h2)

theorem Follow.child (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b) (hau : (V a).start ≤ u₀)
    (hW : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere W) {x : ℝ≥0} {σ : S07.Side} {i i' : ℕ} (hx : x < H) (h0 : 0 < x)
    (hc : (V a).Cut w.2.1 i (u₀ + x,σ)) (hc' : (V' b).Cut w'.2.1 i' (γ₀ + x,σ)) : SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i') := by
  obtain ⟨r,ρ,M⟩ := hf.meet x hx
  exact hR.children _ _ _ _ _ _ _ _ M a b (hf.self hau hx) (hf.covers x hx) σ i i' hc hc'
    ((piece_in (lt_add_of_pos_right _ h0) ((time_iff hf.life x).2 hx) hc.1.1.2.2).trans hW)

theorem Follow.fwd (h' : Good w' V') (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) (hau : (V a).start ≤ u₀) (hW : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere W)
    (x : ℝ≥0) (σ : S07.Side) (i : ℕ) (h0 : 0 < x) (hc : (V a).Cut w.2.1 i (u₀ + x,σ)) :
    ∃ i', (V' b).Cut w'.2.1 i' (γ₀ + x,σ) ∧ SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i') := by
  obtain ⟨c1,c2,-⟩ := hf.covers 0 hf.pos
  rw [add_zero] at c2
  have hx : x < H := (time_iff hf.life x).1 hc.1.1.2.1
  have q1 := (time_iff ho.life x).2 hx
  have q2 := (hf.jump_iff hR ho hx h0 σ).1 hc.1.1.2.2
  rw [← c1] at q1 q2
  obtain ⟨i',hi'⟩ := h'.births.all b (γ₀ + x) σ ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,q1,q2⟩,c2.trans_lt (lt_add_of_pos_right _ h0)⟩
  exact ⟨i',hi',hf.child hR hau hW hx h0 hc hi'⟩

theorem Follow.bwd (h : Good w V) (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) (hau : (V a).start ≤ u₀) (hW : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere W)
    (x : ℝ≥0) (σ : S07.Side) (i' : ℕ) (h0 : 0 < x) (hc : (V' b).Cut w'.2.1 i' (γ₀ + x,σ)) :
    ∃ i, (V a).Cut w.2.1 i (u₀ + x,σ) ∧ SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i') := by
  obtain ⟨c1,c2,-⟩ := hf.covers 0 hf.pos
  have q1 : ((γ₀ + x : ℝ≥0) : ℝ≥0∞) < P1552.life w'.2 (V' b).caller (V' b).goal := hc.1.1.2.1
  have q2 : P1552.jump w'.2 (V' b).caller (V' b).goal σ (γ₀ + x) ≠ 0 := hc.1.1.2.2
  rw [c1] at q1 q2
  have hx : x < H := (time_iff ho.life x).1 q1
  obtain ⟨i,hi⟩ := h.births.all a (u₀ + x) σ ⟨⟨add_pos_of_nonneg_of_pos zero_le h0,(time_iff hf.life x).2 hx,(hf.jump_iff hR ho hx h0 σ).2 q2⟩,
    hau.trans_lt (lt_add_of_pos_right _ h0)⟩
  exact ⟨i,hi,hf.child hR hau hW hx h0 hi hc⟩

/-- Children which agree have the same closed cell, so the remaining cells are equal. -/
theorem Follow.same (h : Good w V) (h' : Good w' V') (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (ho : Own w (V a).caller (V a).goal u₀ w' m k (V' b).goal γ₀ H) (hau : (V a).start ≤ u₀) (hW : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere W) :
    remnant w.2 (V a).caller (V a).goal u₀ = remnant w'.2 m (V' b).goal γ₀ := by
  obtain ⟨c1,c2,-⟩ := hf.covers 0 hf.pos
  rw [add_zero] at c2
  have cl : ∀ {i i'} {x y : ℝ≥0} {σ τ}, (V a).Cut w.2.1 i (x,σ) → (V' b).Cut w'.2.1 i' (y,τ) → SameChild .marks w.1.1 (kid a i) w'.1.1 (kid b i') →
      closure (piece w.2 (V a).caller (V a).goal σ x) = closure (piece w'.2 m (V' b).goal τ y) := fun {i i' x y σ τ} hc hc' hs => by
    obtain ⟨p,p',-,-,-,-,e⟩ := hs
    have := e []
    rw [below_nil, below_nil, h.births.core _ _ _ _ hc, h'.births.core _ _ _ _ hc', c1] at this
    exact this
  refine subset_antisymm (closure_minimal (iUnion₂_subset ?_) isClosed_closure) (closure_minimal (iUnion₂_subset ?_) isClosed_closure)
  · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
    obtain ⟨y,rfl⟩ := exists_add_of_le h1.le
    have h0 : 0 < y := pos_of_lt_add_right h1
    have hy := (time_iff hf.life y).1 h2
    obtain ⟨i,hc⟩ := h.births.all a (u₀ + y) σ ⟨⟨zero_le.trans_lt h1,h2,h3⟩,hau.trans_lt h1⟩
    obtain ⟨i',hc',hs⟩ := hf.fwd h' hR ho hau hW y σ i h0 hc
    exact subset_closure.trans ((cl hc hc' hs).subset.trans
      (piece_in (lt_add_of_pos_right _ h0) ((time_iff ho.life y).2 hy) ((hf.jump_iff hR ho hy h0 σ).1 h3)))
  · rintro ⟨x,σ⟩ ⟨h1,h2,h3⟩
    obtain ⟨y,rfl⟩ := exists_add_of_le h1.le
    have h0 : 0 < y := pos_of_lt_add_right h1
    have hy := (time_iff ho.life y).1 h2
    have h2' : ((γ₀ + y : ℝ≥0) : ℝ≥0∞) < P1552.life w'.2 (V' b).caller (V' b).goal := by rw [c1]; exact h2
    have h3' : P1552.jump w'.2 (V' b).caller (V' b).goal σ (γ₀ + y) ≠ 0 := by rw [c1]; exact h3
    obtain ⟨i',hc'⟩ := h'.births.all b (γ₀ + y) σ ⟨⟨zero_le.trans_lt h1,h2',h3'⟩,c2.trans_lt h1⟩
    obtain ⟨i,hc,hs⟩ := hf.bwd h hR ho hau hW y σ i' h0 hc'
    exact subset_closure.trans ((cl hc hc' hs).superset.trans
      (piece_in (lt_add_of_pos_right _ h0) ((time_iff hf.life y).2 hy) ((hf.jump_iff hR ho hy h0 σ).2 h3)))

/-- **From `Follow` to `Partner`.** -/
theorem Follow.partner (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hR : Match W P O w V w' V') (hf : Follow P O w V (V a).caller (V a).goal u₀ w' V' m k γ₀ H b)
    (hau : (V a).start ≤ u₀) (hPW : onSphere P ⊆ onSphere W) (hP : remnant w.2 (V a).caller (V a).goal u₀ ⊆ onSphere P) :
    Partner P O w V a u₀ w' V' b γ₀ := by
  have hW := hP.trans hPW
  have ho := hf.own h' hF hF'
  obtain ⟨c1,c2,-⟩ := id (hf.covers 0 hf.pos)
  rw [add_zero] at c2
  obtain ⟨r,ρ,M⟩ := hf.meet 0 hf.pos
  have s0 := hf.self hau hf.pos
  have s1 := hf.covers 0 hf.pos
  simp only [add_zero] at s0 s1 M
  obtain ⟨b1,b2,b3⟩ := hR.breaks _ _ _ _ _ _ _ _ M a b s0 s1
  have e0 := (time_iff hf.life 0).2 hf.pos
  have e1 := (time_iff ho.life 0).2 hf.pos
  rw [add_zero] at e0 e1
  refine ⟨c2,?_,b1,b2,b3,hf.zero,hf.fwd h' hR ho hau hW,hf.bwd h hR ho hau hW⟩
  rw [c1]
  exact ⟨⟨a,rfl⟩,hf.right,hf.look,e0,e1,hP,hf.same h h' hR ho hau hW,fun x => (time_iff hf.life x).trans (time_iff ho.life x).symm,
    fun x hx => (ho.track x ((time_iff hf.life x).1 hx)).symm,fun σ x hx => hf.sides hF hF' ho σ x ((time_iff hf.life x).1 hx),hf.aim.trans ho.aim.symm,hf.targets⟩

end Lemmas
end Two

end CriticalFK.P1553
#print axioms CriticalFK.P1553.Follow.partner
