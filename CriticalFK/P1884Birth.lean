import CriticalFK.P1884Rims

/-! P1884: from a caller to its children (`rim_child`): a child is born at a designated ring (`rim_ring`) or at a designated bridge (`rim_bridge`): there its rim is the
slots of the side strictly above the paired slot, which is an end. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1884
open I01 S08 P1649 P872 P873 P1514 P1801
open P866 hiding sideLen sourceAt
open P965 (allEnds endOf sideLen low)
open P1800 (labels labels_mem port_mem)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode} {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n a : S12.Address} {i j b : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- The operation at which a child is born, in both realizations. -/
theorem born_op (hS : Steady c) (hN : P865.Chains c) (hK : P865.Occurs (P865.reqs c) (child n b)) (hn : P865.Occurs (P865.reqs c) n) (A : Smp c) :
    ∃ i r, Op c n i r ∧ r.isJump = true ∧ ∀ B : Smp c, (∃ d, mosaicCaller B.x (child n b) = some d) ∧ B.T i = birthStep B.x n b := by
  obtain ⟨i, r, hi, hr, ha, hB⟩ := P1805.first_born A.hx hN hK hn
  refine ⟨i, r, ⟨hi, ha, .inr hr⟩, hr, fun B => ?_⟩
  obtain ⟨r0, h0, -, h0'⟩ := id hK
  have hKn : Known c (child n b) := ⟨r0, h0, P1804.prefix_of_under h0'⟩
  have hB' := ((walk hS A B).born i r _ hi hr hKn).1 hB
  obtain ⟨_, d, -, hd, -⟩ := id hB'
  refine ⟨⟨d, hd⟩, ?_⟩
  obtain ⟨e0, c0, -, he0, hdisk, -⟩ := birth_data hd
  obtain ⟨_, _, i0, t0, k0, -⟩ := hN _ hK
  obtain ⟨_, _, i1, t1, k1, -⟩ := hN _ hn
  exact ((P1800.born_iff B.hx k0 ⟨i1, t1, k1⟩ hd he0 hdisk hi hr).1 hB').2

/-- What a bridge gives to its child, and the two slots at the cut. -/
theorem bridge_low (A : Smp c) (h : Op c n i r) (hT : A.T i = birthStep A.x n b) (hd : ∃ d, mosaicCaller A.x (child n b) = some d) (hr : r.isJump = true) (hb : ¬ isRing r = true) :
    ∃ e σ k, (mosaicTrace A.x n)[A.T i]? = some e ∧ e.step.side = σ ∧ k + 2 ≤ sideLen A.x n (A.T i) σ ∧
      (∀ p v, Rim A.x (child n b) p v ↔ p < k ∧ On A.x n (A.T i) σ (if σ = .left then sideLen A.x n (A.T i) σ - 1 - p else sideLen A.x n (A.T i) σ - k + p) v) ∧
      (∃ u, On A.x n (A.T i) σ (sideLen A.x n (A.T i) σ - k - 2) u ∧ Bd A.x n (A.U i) u) ∧
      ∃ u, On A.x n (A.T i) σ (sideLen A.x n (A.T i) σ - k - 1) u ∧ ¬ Bd A.x n (A.U i) u := by
  have H := (h.states A).1
  obtain ⟨e, h1, -, -, h2⟩ := child_rel H hd
  obtain ⟨c0, hc⟩ := H.1
  rw [← hT] at h1 h2
  obtain ⟨⟨σ, k, hs⟩, -⟩ | g := P865.jump_kind A.adm h.1 hr h.2.1 h1
  swap
  · exact (hb g.2.2).elim
  obtain ⟨g1, g2, -, g4⟩ := h2 σ k hs
  obtain ⟨z, hz, hpe, -, -, hn⟩ := step_data hc h1
  obtain ⟨g5, g6, -, g7⟩ := bridge_frame hpe hs
  have hU : A.U i = A.T i + 1 := jump_U A h hr
  have eL : sideLen A.x n (A.T i) σ = (z.frame.sideList σ).length := sideLen_eq hz σ
  refine ⟨e, σ, k, h1, by rw [hs]; rfl, g1, g4, ?_, ?_⟩
  · refine ⟨_, ⟨z, hz, by rw [eL]; exact g7⟩, ?_⟩
    rw [hU]
    exact IsA.bd H ⟨_, hn, rfl⟩
  · obtain ⟨u, hu⟩ := on_exists (x := A.x) (n := n) (l := A.T i) (s := σ) (g := sideLen A.x n (A.T i) σ - k - 1) (by omega)
    refine ⟨u, hu, ?_⟩
    rw [hU]
    rintro ⟨w, hw, hm⟩
    cases hn.symm.trans hw
    obtain ⟨z', hz', hu'⟩ := id hu
    cases hz.symm.trans hz'
    rcases (P1647.step_side hc H.2 hz hn hu').1 hm with h3 | h3
    · omega
    · have h4 : On A.x n (A.T i) σ (sideLen A.x n (A.T i) σ - k - 2) u := ⟨z, hz, by rw [eL, h3]; exact g7⟩
      have := (hu.uniq H h4).2
      omega

theorem rim_bridge (hS : Steady c) (hC : Cover c) (h : Op c n i r) (hr : r.isJump = true) (hb : ¬ isRing r = true)
    (hA : (∃ d, mosaicCaller A.x (child n b) = some d) ∧ A.T i = birthStep A.x n b) (hB : (∃ d, mosaicCaller B.x (child n b) = some d) ∧ B.T i = birthStep B.x n b)
    (S : Sm A B n (A.T i) (B.T i)) (S' : Sm B A n (B.T i) (A.T i)) : RimS A B (child n b) := by
  obtain ⟨e1, σ, k, p1, q1, g1, g2, ⟨u, u1, u2⟩, ⟨w, w1, w2⟩⟩ := bridge_low A h hA.2 hA.1 hr hb
  obtain ⟨e2, σ', k', p2, q2, g1', g2', ⟨u', u1', u2'⟩, ⟨w', w1', w2'⟩⟩ := bridge_low B h hB.2 hB.1 hr hb
  obtain rfl : σ = σ' := by rw [← q1, ← q2]; exact side_same hS h hr A B p1 p2
  have H := (h.states A).1
  have H' := (h.states B).1
  obtain ⟨-, h2⟩ | ⟨ℓ, ℓ', m, m', hℓ, tℓ, k1, k2, k3, k4⟩ := cuts hS hC h A B σ
  · exact (w2' (h2 _ _ w1')).elim
  have a1 := (k3 _ _ w1).1 w2
  have a2 := (k3 _ _ u1).not.1 (not_not_intro u2)
  have a3 := (k4 _ _ w1').1 w2'
  have a4 := (k4 _ _ u1').not.1 (not_not_intro u2')
  set L := sideLen A.x n (A.T i) σ
  set L' := sideLen B.x n (B.T i) σ
  -- the slots of the rim are those above the paired slot
  have fwd : ∀ {v}, v ∈ rim A.x (child n b) → ∃ g, On A.x n (A.T i) σ g v ∧ L - k ≤ g ∧ g < L ∧ rimPos A.x (child n b) v = if σ = .left then (L : ℤ) - 1 - g else (g : ℤ) - (L - k) := by
    intro v hv
    obtain ⟨p, hp⟩ := P1805.place_rim hv
    obtain ⟨h1, h2⟩ := (g2 _ _).1 hp
    refine ⟨_, h2, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs <;> omega
    · rw [P1804.rimPos_eq hp]; split_ifs <;> omega
  have bwd : ∀ {v g}, On B.x n (B.T i) σ g v → L' - k' ≤ g → v ∈ rim B.x (child n b) ∧ rimPos B.x (child n b) v = if σ = .left then (L' : ℤ) - 1 - g else (g : ℤ) - (L' - k') := by
    intro v g hg hle
    have hl : g < L' := hg.len
    have key : ∀ p, p < k' → (if σ = .left then L' - 1 - p else L' - k' + p) = g → Rim B.x (child n b) p v := fun p hp he => (g2' _ _).2 ⟨hp, by rw [he]; exact hg⟩
    by_cases hs : σ = .left
    · have := P1805.rim_place (key (L' - 1 - g) (by omega) (by rw [ite_eq_left hs]; omega))
      refine ⟨this.1, ?_⟩
      rw [this.2, ite_eq_left hs]; omega
    · have := P1805.rim_place (key (g - (L' - k')) (by omega) (by rw [ite_eq_right hs]; omega))
      refine ⟨this.1, ?_⟩
      rw [this.2, ite_eq_right hs]; omega
  have img : ∀ {v v' g}, Tw A B v v' → On A.x n (A.T i) σ g v → L - k ≤ g → ∃ g', On B.x n (B.T i) σ g' v' ∧ L' - k' ≤ g' := by
    intro v v' g tv hg hle
    obtain ⟨g', hg'⟩ := S.side _ _ tv _ _ hg
    have := S.order _ _ _ _ hℓ tℓ tv _ _ _ _ _ k1 k2 hg hg' (by omega)
    exact ⟨g', hg', by omega⟩
  intro v v' tv hv
  obtain ⟨g, hg, c1, c2, c3⟩ := fwd hv
  obtain ⟨g', hg', d1⟩ := img tv hg c1
  obtain ⟨d2, d3⟩ := bwd hg' d1
  refine ⟨d2, fun e e' he te hm hlt => ?_⟩
  obtain ⟨f, hf, x1, x2, x3⟩ := fwd hm
  obtain ⟨f', hf', y1⟩ := img te hf x1
  obtain ⟨-, y3⟩ := bwd hf' y1
  have o1 := S.order _ _ _ _ he te tv _ _ _ _ _ hf hf' hg hg'
  have o2 := S'.order _ _ _ _ (tw_end te he) te.symm tv.symm _ _ _ _ _ hf' hf hg' hg
  have o3 : f' = g' → f = g := fun h => by
    subst h
    have := (tw_uniq te he tv).2 (hg'.val hf')
    subst this
    exact (hf.uniq H hg).2
  rw [c3, x3] at hlt
  rw [d3, y3]
  split_ifs at hlt ⊢ <;> omega

/-- **The rim of a child.** -/
theorem rim_child (hS : Steady c) (hN : P1629.Normal c) (hC : Cover c) (hK : Known c (child n b))
    (hR : ∀ A B : Smp c, RimS A B n) (A B : Smp c) : RimS A B (child n b) := by
  have hoc : P865.Occurs (P865.reqs c) (child n b) := (P1800.known_cases hK).resolve_left (by unfold child; split_ifs <;> simp)
  have hon : P865.Occurs (P865.reqs c) n := hoc.up (Relation.ReflTransGen.single ⟨b, rfl⟩)
  have hch := P1629.Normal.chains hN
  obtain ⟨i, r, h, hr, hB⟩ := born_op hS hch hoc hon A
  by_cases hb : isRing r = true
  · have key : ∀ A : Smp c, ∃ σ runs, Behind A n (child n b) i σ runs ∧ ∀ e, (mosaicTrace A.x n)[A.T i]? = some e → e.step.side = σ := by
      intro A
      obtain ⟨⟨d, hd⟩, hT⟩ := hB A
      obtain ⟨z, e, σ, runs, k1, k2, k3, k4, -⟩ := inner_slot A h.1 hb
      rw [h.2.1] at k1 k2
      obtain ⟨e', _, -, h1, h2, -⟩ := birth_data hd
      rw [← hT, k2] at h1
      cases h1
      exact ⟨σ, runs, ⟨z, e, k1, k2, k3, by rw [P1804.rim_eq hd, h2], k4⟩, fun e' he' => by cases k2.symm.trans he'; rw [k3]; rfl⟩
    obtain ⟨σ, runs, R, hs⟩ := key A
    obtain ⟨σ', runs', R', hs'⟩ := key B
    obtain rfl : σ = σ' := by
      obtain ⟨_, e, -, k2, -⟩ := R.ev
      obtain ⟨_, e', -, k2', -⟩ := R'.ev
      rw [← hs e k2, ← hs' e' k2']; exact side_same hS h hr A B k2 k2'
    exact rim_ring hS hC hK hon h hb R R'
  · obtain ⟨S1, S2⟩ := ops_of hS hC (start_sm hS hch hC h.work (hR A B) (hR B A)) (start_sm hS hch hC (h.work (x := B.x)) (hR B A) (hR A B)) (h.work (x := A.x))
    exact rim_bridge hS hC h hr hb (hB A) (hB B) S1 S2

end CriticalFK.P1884
