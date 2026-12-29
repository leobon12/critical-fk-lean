import CriticalFK.P1103Defs

/-! A measurable decoder of signed wall counts into unmarked collections.
It is exact on every enumerable list, also after restriction to a window. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1148
open S10

theorem measurable_wallLoop : Measurable S10.Wall.loop :=
  P206.measurable_wallCode.fst

/-- Counts of nonconstant loops agree. Constant walls are not claimed to
be seen by an enumeration, hence the support hypothesis on `B`. -/
theorem wallCounting_loop {S : WallSystem} {Γ : ST3.LoopCollection}
    (h : Enumerates S Γ) {B : Set ST3.Loop} (hB : MeasurableSet B)
    (hpos : ∀ a ∈ B, 0 < a.diameter) :
    P203.wallCounting S (S10.Wall.loop ⁻¹' B) = P13.counting Γ B := by
  let I := {n : ℕ // ∃ W, S n = some W ∧ W.loop ∈ B}
  have hw (n : I) : 0 < (selectedWall S n).loop.diameter := by
    obtain ⟨W, hn, hW⟩ := n.property
    simpa only [selectedWall, hn, Option.getD_some] using hpos _ hW
  let l : I → ST3.NonconstantLoop := fun n => ⟨(selectedWall S n).loop, hw n⟩
  have h₁ : P203.wallCounting S (S10.Wall.loop ⁻¹' B) = ∑' _ : I, (1 : ℝ≥0∞) := by
    rw [P203.wallCounting, Measure.sum_apply _ (measurable_wallLoop hB)]
    refine Eq.trans ?_ (tsum_subtype {n : ℕ | ∃ W, S n = some W ∧ W.loop ∈ B}
      (fun _ => (1 : ℝ≥0∞))).symm
    apply tsum_congr
    intro n
    cases hn : S n with
    | none => simp [hn, Set.indicator]
    | some W =>
      simp [hn, selectedWall, Set.indicator,
        Measure.dirac_apply' _ (measurable_wallLoop hB)]
  rw [h₁, P13.counting_apply _ hB, P13.loopSum_eq,
    ← (Equiv.sigmaFiberEquiv l).tsum_eq, ENNReal.tsum_sigma']
  apply tsum_congr
  intro a
  by_cases ha : a.val ∈ B
  · let e : {n : I // l n = a} ≃ {n : ℕ | ∃ W, S n = some W ∧ W.loop = a.val} :=
      { toFun := fun n => ⟨n.val.val, by
          obtain ⟨W, hn, hW⟩ := n.val.property
          refine ⟨W, hn, ?_⟩
          have := congrArg Subtype.val n.property
          simpa only [l, selectedWall, hn, Option.getD_some] using this⟩
        invFun := fun n => ⟨⟨n.val, by
          obtain ⟨W, hn, hW⟩ := n.property
          exact ⟨W, hn, hW ▸ ha⟩⟩, by
          obtain ⟨W, hn, hW⟩ := n.property
          apply Subtype.ext
          simpa only [l, selectedWall, hn, Option.getD_some] using hW⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have he := e.tsum_eq (fun _ => (1 : ℝ≥0∞))
    rw [he, ENNReal.tsum_set_const, ← h a]
    simp [Set.indicator, ha]
  · have : IsEmpty {n : I // l n = a} := ⟨fun n => ha (by
      obtain ⟨W, hn, hW⟩ := n.val.property
      have := congrArg Subtype.val n.property
      simp only [l, selectedWall, hn, Option.getD_some] at this
      exact this ▸ hW)⟩
    simp [Set.indicator, ha]

/-- Total decoder; its junk values off counting measures are never used. -/
def decode (M : Measure S10.Wall) : ST3.LoopCollection :=
  P13.recoverCollection (M.map S10.Wall.loop)

theorem measurable_decode : Measurable decode :=
  P13.recoverCollection_measurable.comp (Measure.measurable_map _ measurable_wallLoop)

theorem recover_eq_of_large {M : Measure ST3.Loop} {Γ : ST3.LoopCollection}
    (h : ∀ B, MeasurableSet B → (∀ a ∈ B, 0 < a.diameter) →
      M B = P13.counting Γ B) : P13.recoverCollection M = Γ := by
  rw [← P13.recoverCollection_counting Γ]
  change P13.collectionCode_embedding.invFun _ = P13.collectionCode_embedding.invFun _
  congr 1
  funext p
  apply h _ ((P13.generating_measurable p.2).inter (P13.largeLoops_measurable p.1))
  intro a ha
  exact lt_trans (by positivity) (show 1 / ((p.1 : ℝ) + 1) < a.diameter from ha.2)

theorem decode_wallCounting {S : WallSystem} {Γ : ST3.LoopCollection}
    (h : Enumerates S Γ) : decode (P203.wallCounting S) = Γ := by
  apply recover_eq_of_large
  intro B hB hpos
  rw [Measure.map_apply measurable_wallLoop hB, wallCounting_loop h hB hpos]

theorem decode_localWallCounting {S : WallSystem} {Γ : ST3.LoopCollection}
    (h : Enumerates S Γ) {O : Set ST3.Sphere} (hO : IsOpen O) :
    decode (P203.localWallCounting O S) = P38.localCollection O Γ := by
  have hT := P38.measurableSet_trace_subset_open hO
  apply recover_eq_of_large
  intro B hB hpos
  rw [Measure.map_apply measurable_wallLoop hB, P203.localWallCounting,
    Measure.restrict_apply (measurable_wallLoop hB), P38.localCollection,
    P38.counting_filterCollection hT, Measure.restrict_apply hB]
  exact wallCounting_loop h (hB.inter hT) fun a ha => hpos a ha.1

end CriticalFK.P1148
