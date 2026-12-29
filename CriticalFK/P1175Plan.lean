import CriticalFK.P1175Metric

/-! Three independent finite lemmas suffice; the metric assembly is proved. -/
noncomputable section
open Set Metric
open scoped Classical
namespace CriticalFK.P1175
open I01 S03 S48 ST1 P660

/-- Align the finite traces using Links and the equal step lists of SameCaller.
Use P659.Raw.unique in P659Raw (the steps are already equal), rooted_transfer,
and valid_frame_transport; the coin clause of Across is unnecessary.
Extract the common numbering permutation from occurrence_permutation.
Use P872.exact_caller/callerTrace_step for Exact. -/
def Gap1 : Prop :=
  ∀ η x w E F H, Glued η x w E F H → ∀ side a c c',
    capFan (F side).cap (w.2 side) a = some c' → 0 < c'.disk.filling.1 →
    finiteCaller x (sideAddress side a) = some c →
    ∃ R φ,
      (∀ s s', R s s' → sideNumber s' = φ (sideNumber s)) ∧
      (∀ u s', R (.inl u) s' → ∃ u', s' = .inl u') ∧
      BesideRel η R H (fun p => E side ((F side).place p)) ∧
      TraceMatch x.2.1 (seeded (F side).cap (w.2 side)) R φ c c'

/-- Naturality of the chosen face-panel identification for one matched event.
Transport both ActiveModels to the same rooted filling by rooted_transfer.
P489.join_unique identifies the two joins; the same ring indices have the
same baseIndex. Use the crossed-dart hypothesis for selected flags.
Bridge panels are empty. -/
def Gap2 : Prop :=
  ∀ (k k' : ℕ) (x : FiniteSample k) (x' : FiniteSample k') R φ,
    (∀ s s', R s s' → sideNumber s' = φ (sideNumber s)) →
    (∀ u s', R (.inl u) s' → ∃ u', s' = .inl u') →
    ∀ z z' e e', StateMatch R φ z z' → IsPeelEvent x z e → IsPeelEvent x' z' e' →
    e.step = e'.step → P659.DiskRel R e.child e'.child →
    P659.DiskRel R e.after.disk e'.after.disk →
    PanelRel R (facePanel x z e) (facePanel x' z' e')

/-- A zero-perimeter child contributes only its anchor, in the exposed operation.
For a bridge use the anchor equation in EmbeddedBridge, P872.base_flip,
and membership of sideOrigin in its base trace. For a face use the anchor
in EmbeddedFace and uniqueness of FacePanelIdentification (P489.join_unique).
P874Ring.slice_subset supplies membership. -/
def Gap3 : Prop :=
  ∀ (k : ℕ) (x : FiniteSample k) z e, P872.Exact z.disk → IsPeelEvent x z e →
    e.child.filling.1 = 0 → e.child.cell ⊆ exposedOperation x z e

theorem transfer_plan (g1 : CriticalFK.P1175.Gap1) (g2 : CriticalFK.P1175.Gap2)
    (g3 : CriticalFK.P1175.Gap3) : P660.Transfer 3 := by
  intro η x w E F H hg side a c c' hc' hp hc
  obtain ⟨R, φ, hn, hx, hb, ht⟩ := g1 η x w E F H hg side a c c' hc' hp hc
  have panels := g2 x.1 (F side).cap.index x.2.1 (seeded (F side).cap (w.2 side)) R φ hn hx
  exact @steps_of x.1 (F side).cap.index x.2.1 (seeded (F side).cap (w.2 side))
    R φ η H (fun p => E side ((F side).place p)) hb hn panels (g3 x.1 x.2.1) c c' ht

/-- The requested P660 gap, with the explicit constant three, from the three finite gaps. -/
theorem Gap4_plan (g1 : CriticalFK.P1175.Gap1) (g2 : CriticalFK.P1175.Gap2)
    (g3 : CriticalFK.P1175.Gap3) : CriticalFK.P660.Gap4 :=
  ⟨3, by norm_num, transfer_plan g1 g2 g3⟩

end CriticalFK.P1175
#print axioms CriticalFK.P1175.Gap4_plan
