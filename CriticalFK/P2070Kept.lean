import CriticalFK.P2070Ledger
import CriticalFK.P1804

/-! P2070: `SourceStep`, first part: the slots which wait for a bridge (`kept_twin`), i.e. slots of sweeps (`sweep_twin`) and of outer sides of rings (`outer_twin`), after `P1804Kept` and `P1804`; and the beginning of
a slice in both codes (`ring_place2`, `central_place2`), after `P1804Start`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 S08 S03 P799 P873 P872 P1649 P1514
open P866 hiding sideLen
open P865 hiding reqs
open P965 (sideLen innerBefore)
open P1804 (st sp st_eq sp_eq row_slot outer_diff alive_of occurs_consumer strictly child_of_state rim_eq caller_of_rim ledger_len ledger_zero bridge_slot is_bridge)

variable {c c' : FiniteChartCode} {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {i j v s : ℕ} {a a' n n' : S12.Address} {r r' : MosaicRequest} {q : Row}

/-! ### Beginning of a slice -/

/-- **Beginning of a slice of a designated ring**, in all realizations of both codes. -/
theorem ring_place2 (K : Kin c c') (M : Mate c c' n n') {i0} (h0 : i0 ∈ rings (reqs c) n) :
    ∃ S S' : Finset ℕ, (∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧ (∀ i ∈ S', ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧
      (∀ x P m, c.Realized x P m → ∀ (e : PeelEvent (ST1.representative x.2.1.1.1)) side runs,
        (mosaicTrace x n)[firstAt x P m (reqs c) i0]? = some e → e.step = .face side runs →
        (st x P m (reqs c) i0 : ℤ) = ∑ j ∈ S, outerAt x P m (reqs c) j ∧
        ((runs.take (st x P m (reqs c) i0)).sum : ℤ) = ∑ j ∈ S, innerAt x P m (reqs c) j ∧
        (runs.sum : ℤ) - (runs.take (sp x P m (reqs c) i0)).sum = ∑ j ∈ S', innerAt x P m (reqs c) j) ∧
      ∀ x P m, c'.Realized x P m → ∀ (e : PeelEvent (ST1.representative x.2.1.1.1)) side runs,
        (mosaicTrace x n')[firstAt x P m (reqs c') i0]? = some e → e.step = .face side runs →
        (st x P m (reqs c') i0 : ℤ) = ∑ j ∈ S, outerAt x P m (reqs c') j ∧
        ((runs.take (st x P m (reqs c') i0)).sum : ℤ) = ∑ j ∈ S, innerAt x P m (reqs c') j ∧
        (runs.sum : ℤ) - (runs.take (sp x P m (reqs c') i0)).sum = ∑ j ∈ S', innerAt x P m (reqs c') j := by
  obtain ⟨x, P, m, hx⟩ := K.real
  let T := (rings (reqs c) n).filter fun j => firstAt x P m (reqs c) j = firstAt x P m (reqs c) i0
  have hT : ∀ i ∈ T, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := fun i hi => by
    obtain ⟨r, h1, h2, -⟩ := mem_rings.1 (Finset.mem_filter.1 hi).1
    exact ⟨r, h1, chunk_of_ring h2⟩
  refine ⟨T.filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0, T.filter fun j => st x P m (reqs c) i0 < st x P m (reqs c) j,
    fun i hi => hT i (Finset.mem_filter.1 hi).1, fun i hi => hT i (Finset.mem_filter.1 hi).1, fun x' P' m' hx' e side runs he hs => ?_, fun x' P' m' hx' e side runs he hs => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := P1804.ring_parts (adm_of hx'.1) h0 he hs
    have W := K.steady.1 x P m x' P' m' hx hx'
    have e0 : ((rings (reqs c) n).filter fun j => firstAt x' P' m' (reqs c) j = firstAt x' P' m' (reqs c) i0) = T :=
      Finset.filter_congr fun j hj => (P1804.same_first W h0 hj).symm
    have e1 : (T.filter fun j => st x' P' m' (reqs c) j < st x' P' m' (reqs c) i0) = T.filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 :=
      Finset.filter_congr fun j hj => (P1804.same_start W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).1.symm
    have e2 : (T.filter fun j => st x' P' m' (reqs c) i0 < st x' P' m' (reqs c) j) = T.filter fun j => st x P m (reqs c) i0 < st x P m (reqs c) j :=
      Finset.filter_congr fun j hj => (P1804.same_start W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).2.symm
    erw [e0, e1] at h1 h2
    erw [e0, e2] at h3
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ := P1804.ring_parts (adm_of hx'.1) (ring_mate K M h0) he hs
    have W := K.walk x P m x' P' m' hx hx'
    have e0 : ((rings (reqs c') n').filter fun j => firstAt x' P' m' (reqs c') j = firstAt x' P' m' (reqs c') i0) = T := by
      rw [rings_eq K M]; exact Finset.filter_congr fun j hj => (first_two W h0 hj).symm
    have e1 : (T.filter fun j => st x' P' m' (reqs c') j < st x' P' m' (reqs c') i0) = T.filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 :=
      Finset.filter_congr fun j hj => (start_two W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).1.symm
    have e2 : (T.filter fun j => st x' P' m' (reqs c') i0 < st x' P' m' (reqs c') j) = T.filter fun j => st x P m (reqs c) i0 < st x P m (reqs c) j :=
      Finset.filter_congr fun j hj => (start_two W h0 (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2).2.symm
    erw [e0, e1] at h1 h2
    erw [e0, e2] at h3
    exact ⟨h1, h2, h3⟩

/-- **Beginning of a slice of the central ring**, in all realizations of both codes. -/
theorem central_place2 (K : Kin c c') {i0} (h0 : i0 ∈ centrals (reqs c)) :
    ∃ S : Finset ℕ, (∀ i ∈ S, ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true) ∧
      (∀ x P m, c.Realized x P m → (∃ pair, embeddedCut (markedLoop x) = some pair) →
        (st x P m (reqs c) i0 : ℤ) = ∑ j ∈ S, outerAt x P m (reqs c) j ∧ (innerBefore (centralPanel x) (st x P m (reqs c) i0) : ℤ) = ∑ j ∈ S, innerAt x P m (reqs c) j) ∧
      ∀ x P m, c'.Realized x P m → (∃ pair, embeddedCut (markedLoop x) = some pair) →
        (st x P m (reqs c') i0 : ℤ) = ∑ j ∈ S, outerAt x P m (reqs c') j ∧ (innerBefore (centralPanel x) (st x P m (reqs c') i0) : ℤ) = ∑ j ∈ S, innerAt x P m (reqs c') j := by
  obtain ⟨x, P, m, hx⟩ := K.real
  have cen : ∀ i ∈ centrals (reqs c), ∃ t u, (reqs c)[i]? = some (.central t u) := fun i hi => mem_centrals.1 hi
  have f0 : ∀ {i t u}, (reqs c)[i]? = some (.central t u) → firstStep c x P m i = 0 := fun h => by rw [← P1804.first_eq, firstAt_eq h]; rfl
  refine ⟨(centrals (reqs c)).filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0, fun i hi => ?_, fun x' P' m' hx' ⟨pair, hp⟩ => ?_, fun x' P' m' hx' ⟨pair, hp⟩ => ?_⟩
  · obtain ⟨t, u, h⟩ := cen i (Finset.mem_filter.1 hi).1
    exact ⟨_, h, rfl⟩
  · have W := K.steady.1 x P m x' P' m' hx hx'
    have e1 : ((centrals (reqs c)).filter fun j => st x' P' m' (reqs c) j < st x' P' m' (reqs c) i0) =
        (centrals (reqs c)).filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 := by
      refine Finset.filter_congr fun j hj => ?_
      obtain ⟨t, u, h1⟩ := cen i0 h0
      obtain ⟨t', u', h2⟩ := cen j hj
      have a1 := W.ring i0 j _ _ h1 h2 rfl rfl rfl rfl (by rw [f0 h1, f0 h2])
      simp only [P1804.st_slice]
      omega
    have h := P1804.central_parts (adm_of hx'.1) hp h0
    rw [e1] at h
    exact h
  · have W := K.walk x P m x' P' m' hx hx'
    have e1 : ((centrals (reqs c)).filter fun j => st x' P' m' (reqs c') j < st x' P' m' (reqs c') i0) =
        (centrals (reqs c)).filter fun j => st x P m (reqs c) j < st x P m (reqs c) i0 := by
      refine Finset.filter_congr fun j hj => ?_
      obtain ⟨t, u, h1⟩ := cen i0 h0
      obtain ⟨t', u', h2⟩ := cen j hj
      have a1 := (W.ring i0 j _ _ h1 h2 rfl rfl rfl rfl (by rw [f0 h1, f0 h2])).2
      simp only [P1804.st_slice]
      omega
    have h := P1804.central_parts (adm_of hx'.1) hp (i0 := i0) (by rw [centrals_eq K]; exact h0)
    rw [centrals_eq K, e1] at h
    exact h

/-! ### Rims of mates -/

theorem on_mate (K : Kin c c') (hL2 : Lifts2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) : OnRim c' q a' := fun x P m hx => by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  exact (((hL2 q hq _ _ _ _ _ _ h0 hx).type a a' M ha).1).1 (hon _ _ _ h0)

theorem before_mate (K : Kin c c') (hL2 : Lifts2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) :
    ∀ b, b <+: a' → b ≠ a' → OffRim c' q b := fun b hb hne x P m hx h => by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  have M' := mate_symm K.symm.form (mate_prefix K.symm.form (mate_symm K.form M) hb)
  have hb0 := (prefix_iff K.form M M').2 hb
  exact hoff _ hb0 (fun e => hne ((mate_inj K.form M' M).1 e)) _ _ _ h0 ((((hL2 q hq _ _ _ _ _ _ h0 hx).type _ b M' (hb0.trans ha)).1).2 h)

/-! ### Slots which wait for a bridge -/

/-- What is known of a slot at the end T of the piece which makes it, at one realization. -/
def Waits (c : FiniteChartCode) (q : Row) (n a : S12.Address) (i : ℕ) (σ₀ : F14.Side) (A : Obs) : Prop := ∀ x P m, c.Realized x P m →
  ∃ s, a = child n s ∧ Alive x n ∧ Bd x n (lastAt x P m (reqs c) i) (slot c q x P m) ∧ lastAt x P m (reqs c) i ≤ birthStep x n s ∧
    ∀ σ g, P1649.On x n (lastAt x P m (reqs c) i) σ g (slot c q x P m) → σ = σ₀ ∧
      (g : ℤ) = sideLen x n (lastAt x P m (reqs c) i) σ₀ + A x P m + if σ₀ = .left then - sourcePos c q x P m else sourcePos c q x P m

theorem led_len (x : PalmSample) (n : S12.Address) (l : ℕ) (σ : F14.Side) : P866.sideLen (mosaicState x n l) σ = sideLen x n l σ := by
  unfold P866.sideLen sideLen
  cases mosaicState x n l <;> simp

/-- **One realization**: the place of the slot on the rim of the child which the bridge number j cuts off. -/
theorem kept_value (hx : c.Realized x P m) {σ₀ : F14.Side} {A : Obs} (hj : (reqs c)[j]? = some r) (hju : r.isJump = true) (hra : r.address = n) (hB : Born c x P m j (child n s))
    (hv : slot c q x P m ∈ rim x (child n s)) (hi : (reqs c)[i]? = some r') (hm : moves r' = true) (hra' : r'.address = n)
    (H : Waits c q n (child n s) i σ₀ A) :
    isBridge r = true ∧ rimPos x (child n s) (slot c q x P m) - sourcePos c q x P m =
      if σ₀ = .left then (P866.sideLen ((piece c x P m j).bind (·.before)) σ₀ - P866.sideLen (mosaicState x r.address 0) σ₀) -
        (P866.sideLen ((piece c x P m i).bind (·.after)) σ₀ - P866.sideLen (mosaicState x r'.address 0) σ₀) - A x P m - 1
      else (P866.sideLen ((piece c x P m i).bind (·.after)) σ₀ - P866.sideLen (mosaicState x r'.address 0) σ₀) -
        (P866.sideLen ((piece c x P m j).bind (·.before)) σ₀ - P866.sideLen (mosaicState x r.address 0) σ₀) + A x P m + cutAt x P m c.key.requests j := by
  obtain ⟨s1, e1, H1, H2, H3, H4⟩ := H x P m hx
  obtain rfl := (P1629.child_inj e1).2
  obtain ⟨e, σ, k, g, he, hs, hO, hp⟩ := bridge_slot H1 H2 hv H3
  obtain ⟨rfl, hg⟩ := H4 σ g hO
  obtain ⟨e', g1, g2, g3⟩ := P1805.born_at hx hj hju hra hB hv
  cases he.symm.trans g1
  obtain ⟨e', g4, g5, g6⟩ := P1804.jump_event hx hj hju
  cases g2.symm.trans g4
  have ha := (P1803.ends (adm_of hx.1) hi hm).2
  refine ⟨?_, ?_⟩
  · rcases jump_kind (adm_of hx.1) hj hju rfl g6 with ⟨-, h, -⟩ | ⟨⟨_, _, h⟩, -⟩
    · exact h
    · rw [hs] at h; cases h
  rw [ha, g3, hra, hra', led_len, led_len, cutAt_eq hj g5 hs, hp, hg]
  split_ifs <;> ring

/-- **Both codes.** -/
theorem kept_twin (K : Kin c c') (led : Ledger2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) (hon' : OnRim c' q a')
    (hi : (reqs c)[i]? = some r) (hi' : (reqs c')[i]? = some r') (hm : moves r = true) {σ₀ : F14.Side} {A A' : Obs} (hA : TwinOn c c' A A')
    (H : Waits c q r.address a i σ₀ A) (H' : Waits c' q r'.address a' i σ₀ A') :
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨x1, P1, m1, h1⟩ := K.real'
  have hm' : moves r' = true := by rw [SR.moves (K.form.form i _ _ hi hi').1]; exact hm
  have Mr := mate_address K.form hi hi'
  obtain ⟨s, rfl, -⟩ := H _ _ _ h0
  obtain ⟨s', rfl, -⟩ := H' _ _ _ h1
  have ho := P1804.occurs_of hq h0 ha (P1804.child_nil _ s)
  obtain ⟨j, t, hj, hju, hra, hB⟩ := P1805.first_born h0 K.normal.chains ho (ho.up (.single ⟨s, rfl⟩))
  obtain ⟨t', hj', hst, -⟩ := form_get K.form hj
  have hju' : t'.isJump = true := by rw [SR.jump hst]; exact hju
  have hra' : t'.address = r'.address := (mate_inj K.form (mate_address K.form hj hj') Mr).1 hra
  have hB1 : ∀ x P m, c.Realized x P m → Born c x P m j (child r.address s) := fun x P m hx => ((K.steady.1 _ _ _ _ _ _ h0 hx).born j t _ hj hju M.known).1 hB
  have hB2 : ∀ x P m, c'.Realized x P m → Born c' x P m j (child r'.address s') := fun x P m hx => by
    obtain ⟨k, u, u', l, g1, g2, g3, g4, g5⟩ := M
    have := (K.walk _ _ _ _ _ _ h0 hx).born j t k u u' l hj hju g1 g2 g3
    rw [← g4, ← g5] at this
    exact this.1 hB
  have V := fun x P m (hx : c.Realized x P m) => kept_value hx hj hju hra (hB1 x P m hx) (hon x P m hx) hi hm rfl H
  have V' := fun x P m (hx : c'.Realized x P m) => kept_value hx hj' hju' hra' (hB2 x P m hx) (hon' x P m hx) hi' hm' rfl H'
  obtain ⟨ε, he⟩ := is_bridge (V _ _ _ h0).1
  obtain ⟨ε', he'⟩ := is_bridge (V' _ _ _ h1).1
  have hb := led.before j _ _ σ₀ hj hj' (P1803.moves_of (.inr hju))
  have hT := led.after i _ _ σ₀ hi hi' hm
  have hk := tw_bridge K.form (he ▸ hj) (he' ▸ hj')
  by_cases hσ : σ₀ = .left
  · exact (((hb.sub hT).sub hA).sub (.const 1)).congr (fun x P m hx => by rw [(V x P m hx).2, ite_eq_left hσ]) fun x P m hx => by rw [(V' x P m hx).2, ite_eq_left hσ]
  · exact (((hT.sub hb).add hA).add hk).congr (fun x P m hx => by rw [(V x P m hx).2, ite_eq_right hσ]) fun x P m hx => by rw [(V' x P m hx).2, ite_eq_right hσ]

/-- **A slot of a sweep**, one code. -/
theorem sweep_waits (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) {t u} (hi : (reqs c)[q.source.1]? = some (.sweep n t u)) :
    Waits c q n a q.source.1 (if q.source.2.2 = 0 then .left else .right) fun _ _ _ => 0 := by
  intro x P m hx
  have hy := (row_slot hq hx).2.2.2.1
  have h := (row_slot hq hx).1
  rw [show q.source = (q.source.1, true, q.source.2.2) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 rfl)] at h
  obtain ⟨H, z, w, h1, h2, h3, h4, h5, h6, h7⟩ := P1804.sweep_slot hi ((adm_of hx.1).valid _ _ hi) hy h
  obtain ⟨d, h8, h9⟩ := P1647.slot_of h6
  obtain ⟨c1, hc1⟩ := H.1
  obtain ⟨s, hs⟩ := strictly (adm_of hx.1) ⟨_, List.mem_of_getElem? hi, (by rintro ⟨_, _, h⟩; cases h), .refl⟩ (occurs_consumer hq hx) ha h1
    ((state_anti hc1 h4 h1 h2).2 h8) h9 h5 (hon x P m hx)
  obtain ⟨k1, k2, -⟩ := child_of_state H ⟨w, h2, h6⟩ (hon x P m hx) (fun a' h h' => hoff a' h h' x P m hx) hs
  rw [lastAt_eq hi]
  refine ⟨s, k1, H, ⟨w, h2, h6⟩, k2, fun σ g hO => ?_⟩
  obtain ⟨h8, h9⟩ := h7 σ g hO
  refine ⟨h8, ?_⟩
  rw [h9, h8]
  have hsrc : (if (if q.source.2.2 = 0 then F14.Side.left else .right) = .left then - sourcePos c q x P m else sourcePos c q x P m) =
      -((wit c q x P m).1.2 : ℤ) := by
    unfold sourcePos sgn
    rcases hy with h | h <;> rw [h] <;> simp
  rw [hsrc, add_zero]; rfl

/-- **A slot on the outer side of a slice of a ring**, one code. The side is the same in all realizations. -/
theorem outer_waits (hq : q.In c) (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b) {r} (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true)
    (hy : q.source.2.2 = 0) {s0 : F14.Side} (hs0 : ∀ x P m, c.Realized x P m → ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e → e.step.side = s0) :
    Waits c q r.address a q.source.1 s0 (fun x P m => if s0 = .left then 1 - (st x P m (reqs c) q.source.1 : ℤ) else 1 - (sp x P m (reqs c) q.source.1 : ℤ)) ∧
      ∀ x P m, c.Realized x P m → ∃ (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ), (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e ∧ e.step = .face s runs := by
  have B := fun x P m (hx : c.Realized x P m) => by
    have h := (row_slot hq hx).1
    rw [show q.source = (q.source.1, true, 0) from Prod.ext rfl (Prod.ext (row_slot hq hx).2.2.1 hy)] at h
    exact P1804.outer_slot hi hr ((adm_of hx.1).valid _ _ hi) h
  refine ⟨fun x P m hx => ?_, fun x P m hx => let ⟨_, _, e, s, runs, _, h2, _, h4, _⟩ := B x P m hx; ⟨e, s, runs, h2, h4⟩⟩
  obtain ⟨H, z, e, s1, runs, h1, h2, h3, h4, h5, h6, h7⟩ := B x P m hx
  obtain ⟨d, k7, h8⟩ := P1647.slot_of h6
  obtain ⟨c1, hc1⟩ := H.1
  obtain ⟨s, hs⟩ := strictly (adm_of hx.1) ⟨r, List.mem_of_getElem? hi, (by rintro ⟨_, _, rfl⟩; cases hr), .refl⟩ (occurs_consumer hq hx) ha h1
    ((state_anti hc1 (Nat.le_succ _) h1 h3).2 k7) h8 h5 (hon x P m hx)
  obtain ⟨k1, k2, -⟩ := child_of_state H ⟨_, h3, h6⟩ (hon x P m hx) (fun a' h h' => hoff a' h h' x P m hx) hs
  have hl : lastAt x P m (reqs c) q.source.1 = firstAt x P m (reqs c) q.source.1 + 1 := (P1683.jump_data (adm_of hx.1) hi rfl (ring_jump hr).1).choose_spec.choose_spec.choose_spec.2.2.2.2.2
  rw [hl]
  refine ⟨s, k1, H, ⟨_, h3, h6⟩, k2, fun σ g hO => ?_⟩
  obtain ⟨rfl, h9⟩ := h7 σ g hO
  have hss := hs0 x P m hx e h2
  rw [h4] at hss
  obtain rfl : σ = s0 := hss
  refine ⟨rfl, ?_⟩
  have hsrc : sourcePos c q x P m = (wit c q x P m).1.2 := by simp [sourcePos, sgn, hy]
  rw [h9, hsrc]
  split_ifs
  · show _ = (_ : ℤ); ring_nf
  · show _ = (_ : ℤ); ring_nf

/-- **Slots of sweeps**, both codes. -/
theorem sweep_twin (K : Kin c c') (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b)
    {t u} (hi : (reqs c)[q.source.1]? = some (.sweep n t u)) :
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  cases r' <;> first | exact hsr.elim | skip
  have hon' := on_mate K hL2 hq M ha hon
  have ha' := (prefix_iff K.form (K.adr (consumer_lt hq h0)) M).1 ha
  exact kept_twin K led hq M ha hon hon' hi hi' rfl (.const 0) (sweep_waits hq ha hon hoff hi) (sweep_waits (K.row_in hq) ha' hon' (before_mate K hL2 hq M ha hoff) hi')

/-- **Slots of outer sides of rings**, both codes. -/
theorem outer_twin (K : Kin c c') (hL2 : Lifts2 c c') (led : Ledger2 c c') (hq : q.In c) (M : Mate c c' a a') (ha : a <+: q.address c) (hon : OnRim c q a) (hoff : ∀ b, b <+: a → b ≠ a → OffRim c q b)
    {r} (hi : (reqs c)[q.source.1]? = some r) (hr : isRing r = true) (hy : q.source.2.2 = 0) :
    TwinOn c c' (fun x P m => rimPos x a (slot c q x P m) - sourcePos c q x P m) fun x P m => rimPos x a' (slot c' q x P m) - sourcePos c' q x P m := by
  obtain ⟨x0, P0, m0, h0⟩ := K.real
  obtain ⟨r', hi', hsr, -⟩ := form_get K.form hi
  have hr' : isRing r' = true := ring_same hsr hr
  have hon' := on_mate K hL2 hq M ha hon
  have ha' := (prefix_iff K.form (K.adr (consumer_lt hq h0)) M).1 ha
  have hju := (ring_jump hr).1
  have hju' := (ring_jump hr').1
  obtain ⟨e0, -, -, he0⟩ := P1804.jump_event h0 hi hju
  have s1 : ∀ x P m, c.Realized x P m → ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x r.address)[firstAt x P m (reqs c) q.source.1]? = some e → e.step.side = e0.step.side :=
    fun x P m hx e he => P1804.side_same K.steady hx h0 hi hju he he0
  have s2 : ∀ x P m, c'.Realized x P m → ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x r'.address)[firstAt x P m (reqs c') q.source.1]? = some e → e.step.side = e0.step.side :=
    fun x P m hx e he => (side_two (K.walk _ _ _ _ _ _ h0 hx) h0 hx hi hi' hju hju' he0 he).symm
  obtain ⟨w1, f1⟩ := outer_waits hq ha hon hoff hi hr hy s1
  obtain ⟨w2, f2⟩ := outer_waits (K.row_in hq) ha' hon' (before_mate K hL2 hq M ha hoff) hi' hr' hy s2
  obtain ⟨S, S', hSc, -, p1, p2⟩ := ring_place2 K (mate_address K.form hi hi') (mem_rings.2 ⟨r, hi, hr, rfl⟩)
  have hst : TwinOn c c' (fun x P m => st x P m (reqs c) q.source.1) fun x P m => st x P m (reqs c') q.source.1 := by
    refine (TwinOn.sum S (fun j x P m => outerAt x P m (reqs c) j) (fun j x P m => outerAt x P m (reqs c') j) fun j hj => ?_).congr (fun x P m hx => ?_) fun x P m hx => ?_
    · obtain ⟨r, h1, h2⟩ := hSc j hj
      obtain ⟨r', h3, -⟩ := form_get K.form h1
      exact tw_outer K.form h1 h3 h2
    · obtain ⟨e, s, runs, h1, h2⟩ := f1 x P m hx; exact (p1 x P m hx e s runs h1 h2).1
    · obtain ⟨e, s, runs, h1, h2⟩ := f2 x P m hx; exact (p2 x P m hx e s runs h1 h2).1
  have od : ∀ {c : FiniteChartCode} {i r}, (reqs c)[i]? = some r → isRing r = true → ∀ x P m, c.Realized x P m → (sp x P m (reqs c) i : ℤ) = st x P m (reqs c) i + outerAt x P m (reqs c) i := fun {c i r} hi hr x P m hx => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlt, -⟩ := ring_read hr ((adm_of hx.1).valid _ _ hi)
    rw [outer_diff hi (by rw [st_eq hi, sp_eq hi]; exact hlt)]; ring
  have hsp : TwinOn c c' (fun x P m => sp x P m (reqs c) q.source.1) fun x P m => sp x P m (reqs c') q.source.1 :=
    (hst.add (tw_outer K.form hi hi' (chunk_of_ring hr))).congr (od hi hr) (od hi' hr')
  refine kept_twin K led hq M ha hon hon' hi hi' (P1803.moves_of (.inr hju)) ?_ w1 w2
  by_cases h : e0.step.side = .left
  · simpa only [h, ite_true] using (TwinOn.const 1).sub hst
  · simpa only [h, ite_false] using (TwinOn.const 1).sub hsp

end CriticalFK.P2070
#print axioms CriticalFK.P2070.outer_twin
