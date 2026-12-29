import CriticalFK.P208Circle

noncomputable section
open Set Topology
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem directedOn_simple {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : S10.DirectedOn W a) : a.Simple ∧ a.start ≠ a.finish := by
  obtain ⟨α, t, ht, ht', rfl⟩ := ha
  obtain ⟨hf, hi⟩ := P205.sideChart_spec hW .left
  have hc := (circleArc_cont hf.2 α t).continuousOn (s := unitInterval)
  have hinj := circleArc_inj hi α ht ht'
  refine ⟨Lib.N11_3Fin.simple_ofFun hc hinj, ?_⟩
  obtain ⟨h0, h1⟩ := Lib.N11_3Fin.ends_ofFun hc
  rw [h0, h1]
  intro he
  exact zero_ne_one (hinj ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ he)

theorem directedOn_trace {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : S10.DirectedOn W a) : a.trace ⊆ W.loop.trace := by
  obtain ⟨α, t, ht, -, rfl⟩ := ha
  change (circleArc (sideChart W .left) α t).trace ⊆ _
  rw [circleArc_trace (P205.sideChart_spec hW .left).1.2 α ht,
    ← sideChart_frontier hW .left]
  apply image_mono
  rintro _ ⟨θ, _, rfl⟩
  exact cpt_frontier θ

/-- Existence of the complementary directed curve is a geometric fact,
not a property that follows from its total-choice definition. -/
theorem exists_complementaryArm {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : S10.DirectedOn W a) :
    ∃ b : Curve, S10.DirectedOn W b ∧ b.start = a.finish ∧
      b.finish = a.start ∧ b.trace ∪ a.trace = W.loop.trace ∧
        Disjoint a.openTrace b.openTrace := by
  obtain ⟨α, t, ht, ht', rfl⟩ := ha
  obtain ⟨hf, hi⟩ := P205.sideChart_spec hW .left
  let f := sideChart W .left
  have hrest : 0 < 2 * Real.pi - t := sub_pos.mpr ht'
  have hrest' : 2 * Real.pi - t < 2 * Real.pi := by linarith
  refine ⟨circleArc f (α + t) (2 * Real.pi - t),
    ⟨α + t, 2 * Real.pi - t, hrest, hrest', rfl⟩, ?_, ?_, ?_, ?_⟩
  · change (circleArc f (α + t) _).start = (circleArc f α t).finish
    rw [(circleArc_ends hf.2 _ _).1, (circleArc_ends hf.2 _ _).2]
  · change (circleArc f (α + t) _).finish = (circleArc f α t).start
    rw [(circleArc_ends hf.2 _ _).2, (circleArc_ends hf.2 _ _).1,
      show α + t + (2 * Real.pi - t) = α + 2 * Real.pi by ring, cpt_one_turn]
  · change (circleArc f (α + t) _).trace ∪ (circleArc f α t).trace = _
    rw [circleArc_trace hf.2 _ hrest, circleArc_trace hf.2 _ ht,
      show α + t + (2 * Real.pi - t) = α + 2 * Real.pi by ring,
      ← image_union, ← image_union]
    have he : Icc (α + t) (α + 2 * Real.pi) ∪ Icc α (α + t) =
        Icc α (α + 2 * Real.pi) := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact ⟨by linarith [hx.1], hx.2⟩
        · exact ⟨hx.1, by linarith [hx.2]⟩
      · intro hx
        rcases le_total (α + t) x with h | h
        · exact Or.inl ⟨h, hx.2⟩
        · exact Or.inr ⟨hx.1, h⟩
    rw [he, cpt_full_turn, sideChart_frontier hW .left]
  · change Disjoint (circleArc f α t).openTrace (circleArc f (α + t) _).openTrace
    rw [circleArc_open hf.2 hi α ht ht', circleArc_open hf.2 hi _ hrest hrest',
      show α + t + (2 * Real.pi - t) = α + 2 * Real.pi by ring]
    apply disjoint_left.mpr
    rintro z ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨v, hv, rfl⟩, he⟩
    have hc := hi (frontier_subset_closure (cpt_frontier v))
      (frontier_subset_closure (cpt_frontier u)) he
    have he' : v = u := cpt_inj_interval hv.2
      ⟨by linarith [hv.1], le_rfl⟩ ⟨hu.1.le, by linarith [hu.2, hv.1]⟩ hc
    linarith [hu.2, hv.1]

theorem complementaryArm_spec {W : Wall} (hW : W.Valid) {a : Curve}
    (ha : S10.DirectedOn W a) :
    S10.DirectedOn W (complementaryArm W a) ∧
      (complementaryArm W a).start = a.finish ∧
      (complementaryArm W a).finish = a.start ∧
      (complementaryArm W a).trace ∪ a.trace = W.loop.trace ∧
      Disjoint a.openTrace (complementaryArm W a).openTrace :=
  Classical.epsilon_spec (exists_complementaryArm hW ha)

end CriticalFK.P208
