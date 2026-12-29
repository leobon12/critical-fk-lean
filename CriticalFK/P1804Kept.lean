import CriticalFK.P1804Side

/-! P1804: the bridge child which takes the slot off is born at ONE designated bridge in all realizations (`birth_same`); so the place of the slot on
its rim minus the source position is affine (`kept`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1804
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 hiding sideLen
open P865 hiding reqs
open P965 (arc innerBefore)
open P965 (sideLen)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n a : S12.Address} {c : FiniteChartCode}

theorem key_mem {k : ℕ+} {M : ST1.Decorated k} {D E : EmbeddedDisk M} (h : D.key = E.key) {v : ℕ} (hv : v ∈ D.boundary) : v ∈ E.boundary := by
  unfold EmbeddedDisk.key at h
  have h1 := (List.cons.inj (List.cons.inj h).2).2
  rw [← List.mem_mergeSort (le := (· ≤ ·))] at hv ⊢
  exact h1 ▸ hv

theorem jump_event {i r} (hx : c.Realized x P m) (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) : ∃ e, jumpEvent c x P m i = some e ∧
    (readMosaicPiece x P (reqs c) m i r).events = [e] ∧ (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e := by
  obtain ⟨-, e, h1, h2⟩ := jump_step hi hr ((adm_of hx.1).valid i r hi)
  refine ⟨e, ?_, h1, h2⟩
  rw [jumpEvent, piece, pieces_get, pieceAt, show (mosaicRequests c.key.requests)[i]? = some r from hi]
  simp only [Option.map_some, Option.bind_some]
  rw [show (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).events = [e] from h1]; rfl

/-- **One designated jump for the birth.** -/
theorem birth_same (hC : Chains c) (hS : Steady c) {s : ℕ} (ho : Occurs (reqs c) (child n s)) (hx : c.Realized x P m) (hne : rim x (child n s) ≠ []) :
    ∃ j r, (reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = n ∧ ∀ x' P' m', c.Realized x' P' m' → rim x' (child n s) ≠ [] →
      firstAt x' P' m' (reqs c) j = birthStep x' n s := by
  obtain ⟨_, _, i, t, hi, -⟩ := hC _ ho
  obtain ⟨S, J, hSJ⟩ := hC n (ho.up (.single ⟨s, rfl⟩))
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨d, hd, -⟩ := caller_of_rim hv
  obtain ⟨e, c1, hc1, he, hde, h1, h2, -⟩ := birth_data hd
  obtain ⟨j, hj, hjl⟩ := birth_step A hi hSJ (l := birthStep x n s) (h1 ▸ h2)
  obtain ⟨_, _, _, hch⟩ := hSJ
  obtain ⟨r, hr, hju, hra⟩ := (chain_ledger A.toFine hch).2.2.2.2.1 j hj
  refine ⟨j, r, hr, hju, hra, fun x' P' m' hx' hne' => ?_⟩
  have hK : Known c (child n s) := by
    obtain ⟨r0, h3, -, h4⟩ := ho
    exact ⟨r0, h3, prefix_of_under h4⟩
  have B : Born c x P m j (child n s) := by
    obtain ⟨e', h3, -, h4⟩ := jump_event hx hr hju
    rw [hra, hjl, he] at h4
    cases h4
    exact ⟨e, d, h3, hd, by rw [hde]⟩
  obtain ⟨e', d', h3, hd', h5⟩ := ((hS.1 x P m x' P' m' hx hx').born j r _ hr hju hK).1 B
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne'
  rw [rim_eq hd'] at hv
  obtain ⟨d1, h6, h7⟩ := P1647.slot_of hv
  obtain ⟨d2, h8, h9⟩ := P1647.slot_of (key_mem h5 hv)
  obtain rfl := P656.sideNumber_injective (h7.trans h9.symm)
  obtain ⟨e'', h10, -, h11⟩ := jump_event hx' hr hju
  cases h3.symm.trans h10
  obtain ⟨e1, c1, hc1, he1, hde1, h12, h13, -⟩ := birth_data hd'
  rw [hra] at h11
  by_contra hne
  exact Set.disjoint_left.1 (at_disj hc1 hne) (child_at hc1 h11 h8) (h13 (hde1 ▸ h6))

theorem is_bridge {r : MosaicRequest} (h : isBridge r = true) : ∃ ε, r = .bridge r.address ε := by
  cases r <;> first | exact ⟨_, rfl⟩ | cases h

/-- The side of a jump is the same in all realizations. -/
theorem side_same (hS : Steady c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true)
    {e : PeelEvent (ST1.representative x.2.1.1.1)} {e' : PeelEvent (ST1.representative x'.2.1.1.1)}
    (he : (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e) (he' : (mosaicTrace x' r.address)[firstAt x' P' m' (reqs c) i]? = some e') :
    e.step.side = e'.step.side := by
  obtain ⟨e1, h1, -, h2⟩ := jump_event hx hi hr
  obtain ⟨e2, h3, -, h4⟩ := jump_event hx' hi hr
  cases he.symm.trans h2
  cases he'.symm.trans h4
  have := (hS.1 x P m x' P' m' hx hx').side i r hi hr
  rw [h1, h3] at this
  simpa using this

theorem ledger_len {z} {l : ℕ} (hz : mosaicState x n l = some z) (s : F14.Side) : P866.sideLen (some z) s = sideLen x n l s := by
  rw [sideLen_eq hz]; rfl

theorem ledger_zero (s : F14.Side) : P866.sideLen (mosaicState x n 0) s = sideLen x n 0 s := by
  unfold P866.sideLen sideLen
  cases mosaicState x n 0 <;> simp

/-- **From a state of the caller to the rim of the bridge child.** `T` is the end of the piece which makes the slot, `σ₀` its side. -/
theorem kept (hC : Chains c) (hS : Steady c) (hL : Ledger c) {q : Row} {s : ℕ} (ho : Occurs (reqs c) (child n s)) (hon : OnRim c q (child n s))
    {T : PalmSample → ℝ → MosaicMarks → ℕ} {σ₀ : F14.Side} {A : Obs}
    (hT : AffineOn c fun x P m => (sideLen x n (T x P m) σ₀ : ℤ) - sideLen x n 0 σ₀) (hA : AffineOn c A)
    (H : ∀ x P m, c.Realized x P m → Alive x n ∧ Bd x n (T x P m) (slot c q x P m) ∧ T x P m ≤ birthStep x n s ∧
      ∀ σ g, P1649.On x n (T x P m) σ g (slot c q x P m) → σ = σ₀ ∧
        (g : ℤ) = sideLen x n (T x P m) σ₀ + A x P m + if σ₀ = .left then - sourcePos c q x P m else sourcePos c q x P m) :
    AffineOn c fun x P m => rimPos x (child n s) (slot c q x P m) - sourcePos c q x P m := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, h0⟩ := hex
  have ne : ∀ {x P m}, c.Realized x P m → rim x (child n s) ≠ [] := fun h => List.ne_nil_of_mem (hon _ _ _ h)
  obtain ⟨j, r, hj, hju, hra, hstep⟩ := birth_same hC hS ho h0 (ne h0)
  have B := fun x P m (hx : c.Realized x P m) => let ⟨h1, h2, h3, _⟩ := H x P m hx; bridge_slot h1 h2 (hon x P m hx) h3
  -- the request is a bridge
  obtain ⟨ε, rfl⟩ : ∃ ε, r = .bridge n ε := by
    obtain ⟨e, σ, k, g, he, hs, -⟩ := B x0 P0 m0 h0
    rw [← hstep x0 P0 m0 h0 (ne h0)] at he
    rcases jump_kind (adm_of h0.1) hj hju hra he with ⟨-, h, -⟩ | ⟨⟨_, _, h⟩, -⟩
    · obtain ⟨ε, h⟩ := is_bridge h
      exact ⟨ε, by rw [← hra]; exact h⟩
    · rw [hs] at h; cases h
  have hb : AffineOn c fun x P m => (sideLen x n (birthStep x n s) σ₀ : ℤ) - sideLen x n 0 σ₀ := by
    refine (hL.before j _ σ₀ hj rfl).congr fun x P m hx => ?_
    obtain ⟨z, e, h1, -, h2, -⟩ := jump_before hj hju ((adm_of hx.1).valid j _ hj)
    rw [piece, pieces_get, pieceAt, show (mosaicRequests c.key.requests)[j]? = _ from hj]
    simp only [Option.map_some, Option.bind_some]
    erw [h2, ledger_zero, ledger_len h1]
    rw [← firstAt_eq hj, hstep x P m hx (ne hx)]; rfl
  have hk : AffineOn c fun x P m => cutAt x P m c.key.requests j := aff_bridge hj
  have main : ∀ x P m, c.Realized x P m → rimPos x (child n s) (slot c q x P m) - sourcePos c q x P m =
      if σ₀ = .left then ((sideLen x n (birthStep x n s) σ₀ : ℤ) - sideLen x n 0 σ₀) - ((sideLen x n (T x P m) σ₀ : ℤ) - sideLen x n 0 σ₀) - A x P m - 1
      else ((sideLen x n (T x P m) σ₀ : ℤ) - sideLen x n 0 σ₀) - ((sideLen x n (birthStep x n s) σ₀ : ℤ) - sideLen x n 0 σ₀) + A x P m +
        cutAt x P m c.key.requests j := by
    intro x P m hx
    obtain ⟨e, σ, k, g, he, hs, hO, hp⟩ := B x P m hx
    obtain ⟨rfl, hg⟩ := (H x P m hx).2.2.2 σ g hO
    obtain ⟨e', -, h2, h3⟩ := jump_event hx hj hju
    rw [hstep x P m hx (ne hx)] at h3
    cases he.symm.trans h3
    rw [cutAt_eq hj h2 hs, hp, hg]
    split_ifs <;> ring
  by_cases hσ : σ₀ = .left
  · exact (((hb.sub hT).sub hA).sub (.const 1)).congr fun x P m hx => by rw [main x P m hx, ite_eq_left hσ]
  · exact (((hT.sub hb).add hA).add hk).congr fun x P m hx => by rw [main x P m hx, ite_eq_right hσ]

end CriticalFK.P1804
