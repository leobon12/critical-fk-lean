import CriticalFK.P1689Slot
import CriticalFK.P1689Grow

/-! P1689: `P1630.Gap8`, the ends of the sweeps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1689
open I01

/-- One sample at which the sweep keeps enough new slots. -/
theorem weight {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m)
    {i : Fin c.key.schema.first.length} {s : F14.Side} {j i0 : ℕ} {a : S12.Address} {t u : MosaicTime}
    (hi : c.key.schema.first[i] = sweepKey s j) (h0 : (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u))
    (hj : j = sweepRank (mosaicRequests c.key.requests) i0)
    (hK : P965.low x a (requestStep x P (mosaicRequests c.key.requests) m a t) (requestStep x P (mosaicRequests c.key.requests) m a u) s +
      P1686.few c < P965.sideLen x a (requestStep x P (mosaicRequests c.key.requests) m a u) s) :
    ∃ w ∈ P1630.even c x P m, P875.coordinateCount c x P m w i = 1 ∧ ∀ l : Fin c.key.schema.first.length, l ≠ i →
      P875.birthRank c.key.requests x P m c.key.schema.first[l] ≤ P875.birthRank c.key.requests x P m c.key.schema.first[i] →
        P875.coordinateCount c x P m w l = 0 := by
  obtain ⟨d, z, w, hd, hz, hw, -, -, hlt, hval⟩ := sweep_data ((P865.fine_of hx.1).valid i0 _ h0)
  obtain ⟨k, k1, k2, k3⟩ := Nat.sInf_mem (s := {k | ∃ i, requestStep x P (mosaicRequests c.key.requests) m a t ≤ i ∧
    i ≤ requestStep x P (mosaicRequests c.key.requests) m a u ∧ k = P965.sideLen x a i s}) ⟨_, _, le_rfl, hlt.le, rfl⟩
  change P965.low x a _ _ s = _ at k3
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (P1513.state_isSome hd (k2.trans (P1374.state_length (by rw [hw]; rfl))))
  have e1 : P965.sideLen x a k s = (y.frame.sideList s).length := by simp [P965.sideLen, hy]
  have e2 : P965.sideLen x a (requestStep x P (mosaicRequests c.key.requests) m a u) s = (w.frame.sideList s).length := by
    simp [P965.sideLen, hw]
  rw [k3, e1, e2] at hK
  have hn : ((w.frame.sideList s).drop (y.frame.sideList s).length).Nodup :=
    (P1343.state_side ⟨a, _, hw⟩ s).sublist (List.drop_sublist _ _)
  obtain ⟨v, hv, hT⟩ := P1686.exists_free hx hn (by rw [List.length_drop]; omega)
  obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.1 hv
  rw [List.getElem?_drop] at hi'
  obtain ⟨l, l1, l2, l3⟩ := born hd k2 hy hw hi' (Nat.le_add_right _ _)
  exact straddle hx hi h0 hj (k1.trans l1) l2 l3 hw (List.mem_of_getElem? hi') hT

/-- **`P1630.Gap8`.** -/
theorem Gap8_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1630.Gap8 := by
  intro Ω _ p hp B b _ c bound
  have hE : P965.Extraction p := by
    rcases hp with h | ⟨n, h, -⟩
    · exact .inl h.1
    · exact .inr ⟨n, h⟩
  filter_upwards [P1644.set3_ae h1 h3 hE hp.limits] with z S hz
  have hR : ∀ᶠ j in atTop, c.Realized (p.finite j z.1) (p.scale j) z.2 := hz.2.1.mono fun j hj => hj.2
  have grow : ∀ᶠ j in atTop, ∀ i0 ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ s a t u,
      (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u) →
      P965.low (p.finite j z.1) a (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a t)
        (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a u) s + P1686.few c <
      P965.sideLen (p.finite j z.1) a (requestStep (p.finite j z.1) (p.scale j) (mosaicRequests c.key.requests) z.2 a u) s := by
    refine (Finset.eventually_all _).2 fun i0 _ => ?_
    by_cases h : ∃ a t u, (mosaicRequests c.key.requests)[i0]? = some (.sweep a t u)
    · obtain ⟨a, t, u, hi⟩ := h
      filter_upwards [sweep_grows S (hR.mono fun j hj => hj.1) hi .left (P1686.few c),
        sweep_grows S (hR.mono fun j hj => hj.1) hi .right (P1686.few c)] with j q1 q2 s a' t' u' hi'
      cases hi.symm.trans hi'
      cases s
      · exact q1
      · exact q2
    · exact .of_forall fun j s a t u hi => (h ⟨a, t, u, hi⟩).elim
  filter_upwards [hR, grow] with j hx hg i hi
  obtain ⟨s, k, hk⟩ : ∃ s k, c.key.schema.first[i] = sweepKey s k := by
    cases h : c.key.schema.first[i] with
    | sweepLeft k => exact ⟨.left, k, rfl⟩
    | sweepRight k => exact ⟨.right, k, rfl⟩
    | outer _ | freshMark _ _ | bridge _ => rw [h] at hi; simp [P553.coordinateFamily] at hi
  obtain ⟨i0, a, t, u, h0, hj⟩ := key_sweep (hk ▸ List.getElem_mem i.isLt)
  exact weight hx hk h0 hj (hg i0 (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h0).1) s a t u h0)

end CriticalFK.P1689
#print axioms CriticalFK.P1689.Gap8_of
