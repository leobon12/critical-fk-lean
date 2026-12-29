import CriticalFK.P579Limit
import CriticalFK.I01StatementsActual10Geometry
import CriticalFK.I01TopActual10

/-! P579: assembly of the transfer half of Lemma 10.16 and the plan theorems of the task. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P579
open I01

/-- The names for the two cases, chosen by the tag of the record. -/
def pick (N₁ N₂ : IncidenceNames) : IncidenceNames :=
  let c : PassageRecord → Prop := fun R => R.tags.transfer = .positive ∨ R.tags.transfer = .negative
  { slots := fun R => if c R then N₂.slots R else N₁.slots R
    pairings := fun R => if c R then N₂.pairings R else N₁.pairings R
    rotations := fun R => if c R then N₂.rotations R else N₁.rotations R
    rootSectors := fun R => if c R then N₂.rootSectors R else N₁.rootSectors R
    outer := fun R => if c R then N₂.outer R else N₁.outer R
    inner := fun R => if c R then N₂.inner R else N₁.inner R
    gluing := fun R => if c R then N₂.gluing R else N₁.gluing R
    corners := fun R => if c R then N₂.corners R else N₁.corners R
    direct := fun R => if c R then N₂.direct R else N₁.direct R }

theorem pick_apply (N₁ N₂ : IncidenceNames) {e : PassageCase} {R : PassageRecord}
    (h : R.tags = e.tags) :
    (pick N₁ N₂).apply R = if e.hasHelper then N₂.apply R else N₁.apply R := by
  have ht : R.tags.transfer = e.kind := by rw [h]; rfl
  by_cases hk : e.kind = .positive ∨ e.kind = .negative
  · have he : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
    have hr : R.tags.transfer = .positive ∨ R.tags.transfer = .negative := by rwa [ht]
    rw [ite_eq_left he]
    unfold IncidenceNames.apply IncidenceNames.block IncidenceNames.chunk pick
    simp only [hr, ite_true]
  · have he : ¬ e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
    have hr : ¬ (R.tags.transfer = .positive ∨ R.tags.transfer = .negative) := by rwa [ht]
    rw [ite_eq_right he]
    unfold IncidenceNames.apply IncidenceNames.block IncidenceNames.chunk pick
    simp only [hr, ite_false]

/-- One case of `hasHelper`: the conclusion of the transfer for its own names. -/
theorem transfer_case (hT : GapTransfer) {helper : Bool} (hc : CarriedFor helper) :
    ∃ N : IncidenceNames, ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers)
      (s : ℕ → S20.LargeParameters) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
      buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment → e.hasHelper = helper →
      (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
      ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
        let P := levelPerimeter c (s n) (level n)
        ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
          RegularRecord e r P R → ∀ budget : ℝ, ProtectedSeparator buffers.red e r P y 3 budget →
          ∃ C : S20.SeparatorCertificate, S20.EncodedBy (N.apply R) C ∧ C.Odd ∧ C.cost ≤ budget ∧
            ∀ z : BalancedCompletion buffers.red c.moment,
              N.apply (passageRecord e r P (actualView e r a z.1)) = N.apply R →
              S20.Buffered e.regime r P (buffersOf e r P (testGrid c (s n)) (actualView e r a z.1))
                R.helper.isSome (decide (R.tags.transfer ≠ .none)) false → Present a e r C z := by
  obtain ⟨N, hN⟩ := hc
  refine ⟨N, fun c buffers s e a level h1 h2 h3 h4 h5 => ?_⟩
  filter_upwards [hN c buffers s e a level h1 h2 h3 h4 h5] with n hn
  intro r P y hy R hR budget hp
  obtain ⟨J, hJ, -⟩ := id hp
  obtain ⟨hd, hC⟩ := hT buffers.red e _ _ y J budget hJ hp
  obtain ⟨ht, x, hx, hl, hz⟩ := hn y hy hR J hJ hd
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := hC ht _ x hx hl
  refine ⟨C, c1, c2, c3, fun z hz1 hz2 => ?_⟩
  obtain ⟨φ, σ, N', F, hφ⟩ := hz z hz1 hz2
  exact present_of_match c4 (c5 _ a z φ σ N' F hφ)

theorem not_buffered_failed {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} {b t i : Bool} :
    ¬ S20.Buffered e.regime r P failedBuffers b t i := by
  intro h
  obtain ⟨-, -, -, -, h5, h6, h7, -, h9, -⟩ := he.1
  have hv : (0:ℚ) < e.regime.exterior := by linarith
  exact failedBuffers_fail e.regime hv.le h9.le r P h.2.1 b t i h

theorem SeparatorTransfer_own (hD : GapDrawing) (h1 : GapPlain) (h2 : GapHelped)
    (hT : GapTransfer) : SeparatorTransfer_actual := by
  obtain ⟨N₁, hN₁⟩ := transfer_case hT (h1 hD)
  obtain ⟨N₂, hN₂⟩ := transfer_case hT (h2 hD)
  refine ⟨pick N₁ N₂, 3, ?_⟩
  intro c buffers s interval e a level hb hs he hl
  have tags : ∀ (r P : ℝ) (w : PassageView), (passageRecord e r P w).tags = e.tags :=
    fun r P w => passageRecord_tags e r P w
  by_cases hh : e.hasHelper = true
  · filter_upwards [hN₂ c buffers s e a level hb hs he hh hl] with n hn
    intro r P y hy R hR budget hp
    obtain ⟨C, c1, c2, c3, c4⟩ := hn y hy hR budget hp
    have key : ∀ w, (pick N₁ N₂).apply (passageRecord e (levelTime c (s n) (level n))
        (levelPerimeter c (s n) (level n)) w) = N₂.apply (passageRecord e _ _ w) := fun w => by
      rw [pick_apply N₁ N₂ (tags _ _ _), ite_eq_left hh]
    refine ⟨C, (key _).symm ▸ c1, c2, c3, ?_⟩
    rintro z ⟨-, hz1, hz2⟩
    refine c4 z ((key _).symm.trans (hz1.trans (key _))) ?_
    simp only [passageModel] at hz2
    split_ifs at hz2 with hz
    · rw [key] at hz2
      have e1 : (N₂.apply R).helper.isSome = R.helper.isSome := by simp [IncidenceNames.apply]
      exact e1 ▸ hz2
    · exact absurd hz2 (not_buffered_failed he)
  · have hh' : e.hasHelper = false := by simpa using hh
    filter_upwards [hN₁ c buffers s e a level hb hs he hh' hl] with n hn
    intro r P y hy R hR budget hp
    obtain ⟨C, c1, c2, c3, c4⟩ := hn y hy hR budget hp
    have key : ∀ w, (pick N₁ N₂).apply (passageRecord e (levelTime c (s n) (level n))
        (levelPerimeter c (s n) (level n)) w) = N₁.apply (passageRecord e _ _ w) := fun w => by
      rw [pick_apply N₁ N₂ (tags _ _ _), ite_eq_right hh]
    refine ⟨C, (key _).symm ▸ c1, c2, c3, ?_⟩
    rintro z ⟨-, hz1, hz2⟩
    refine c4 z ((key _).symm.trans (hz1.trans (key _))) ?_
    simp only [passageModel] at hz2
    split_ifs at hz2 with hz
    · rw [key] at hz2
      have e1 : (N₁.apply R).helper.isSome = R.helper.isSome := by simp [IncidenceNames.apply]
      exact e1 ▸ hz2
    · exact absurd hz2 (not_buffered_failed he)

/-! ### The statements of the task -/

theorem OrdinarySeparator_actual_plan (h1 : CriticalFK.P579.GapLaw) (h2 : CriticalFK.P579.GapPorts)
    (h3 : CriticalFK.P579.GapDrawing) (h4 : CriticalFK.P579.GapMain)
    (h5 : CriticalFK.P579.GapHelper) (h6 : CriticalFK.P579.GapCorridor)
    (h7 : CriticalFK.P579.GapCut) (hg : CriticalFK.I01.E9_13_actual) :
    CriticalFK.I01.OrdinarySeparator_actual :=
  OrdinarySeparator_plan h1 h2 h3 h4 h5 h6 h7 hg

theorem SeparatorTransfer_actual_plan (h3 : CriticalFK.P579.GapDrawing)
    (h8 : CriticalFK.P579.GapPlain) (h9 : CriticalFK.P579.GapHelped)
    (h10 : CriticalFK.P579.GapTransfer) : CriticalFK.I01.SeparatorTransfer_actual :=
  SeparatorTransfer_own h3 h8 h9 h10

/-- The glue, from named statements only. -/
theorem L10_16_actual_of (hs : CriticalFK.I01.OrdinarySeparator_actual)
    (ht : CriticalFK.I01.SeparatorTransfer_actual) (hb : CriticalFK.I01.U10_5_transfer_actual)
    (hu : CriticalFK.S20.U10_3_scales) : CriticalFK.I01.L10_16_actual :=
  I01.TopActual10.L10_16_actual_of hs ht hb hu

end CriticalFK.P579
