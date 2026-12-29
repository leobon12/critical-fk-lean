import CriticalFK.P1930Read
import CriticalFK.P1488Plan

/-! P1930: the ordinary sample as a stage; its near and far pieces are pieces of `I01.passagePieces`, and the tips at the
four cuts are far, near, near, far. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1930
open I01 S03 ST1 P579 P1488

theorem tip_slot {n : ℕ+} {M : ST1.Decorated n} (T : EmbeddedDisk M) : T.tip ∈ T.slotTrace 0 := by
  cases ha : boundaryDart T.filling.2 0 with
  | none => simp [EmbeddedDisk.slotTrace, ha]
  | some a =>
    rw [P1487.slotTrace_some ha, P506.tip_eq_origin T ha]
    exact P506.sideOrigin_mem_trace M _

variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample) (J : JoinedDisk y.main.1 y.main.2) (q : Charge)

/-- The stage of an ordinary sample with the charge `q`. -/
def stageOf : Stage (JMap J) where
  disk := Coloured.interiorAt red J
  trace := y.trace
  base := y.base
  step := (y.aperture e r).step
  slot := q.slot
  poly := drawnOffspring red e r y J
  run := q.run.trace
  offset := q.offset

variable {red e r P y J q}

theorem inner_eq (hq : (targetedView e r y).charge = some q) :
    drawnHelper red e r y J = (stageOf red e r y J q).inner := by
  unfold drawnHelper Stage.inner
  rw [hq]; rfl

theorem slot_eq (hq : (targetedView e r y).charge = some q) :
    (y.trace.apertureSlot (y.aperture e r).step (y.trace.label y.base e.half.coordinate)).getD 0 = q.slot := by
  obtain ⟨x, E, hx, -, -, rfl⟩ := charge_read hq
  rw [hx]; rfl

theorem near_sub (hq : (targetedView e r y).charge = some q) (hh : e.hasHelper = true) (hk : e.kind ≠ .initialWall) :
    (stageOf red e r y J q).near e r P ⊆ nearY red e r P y J := by
  refine Subset.trans ?_ subset_closure
  simp only [passagePieces, hh, hk, ite_true, ite_false, inner_eq hq, slot_eq hq]
  exact Subset.rfl

theorem far_sub (hq : (targetedView e r y).charge = some q) (hh : e.hasHelper = true) (hk : e.kind ≠ .initialWall) :
    (stageOf red e r y J q).far e r P ⊆ farY red e r P y J := by
  have hs : (stageOf red e r y J q).farSteps e r = farSteps e r y := by
    ext u
    simp only [Stage.farSteps, farSteps, hh, forall_const]; rfl
  refine Subset.trans ?_ subset_closure
  simp only [passagePieces, hh, hk, ite_true, ite_false, true_and, inner_eq hq, slot_eq hq]
  unfold Stage.far
  rw [hs]
  dsimp only
  rintro z ((((hz | hz) | hz) | hz) | hz)
  · rcases hz with (hz | hz) | hz
    · exact .inl (.inl (.inl (.inl (.inl (.inl hz)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr (.inl hz))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr (.inr hz))))))
  · exact .inl (.inl (.inl (.inl (.inr hz))))
  · refine .inl (.inl (.inl (.inr (hz.imp_left fun h => ?_))))
    obtain ⟨i, ⟨hi, h1⟩, h2⟩ := mem_iUnion₂.1 h
    exact mem_iUnion₂.2 ⟨i, ⟨hi, (min_le_right _ _).trans (mem_ofPred_eq ▸ h1)⟩, h2⟩
  · rcases hz with (hz | hz) | hz
    · exact .inl (.inl (.inr hz))
    · exact .inl (.inr (.inl hz))
    · exact .inl (.inr (.inr hz))
  · exact .inr hz

theorem tip_ends (he : e.regime.Valid) (hr : 0 < r) (hi : 1 ≤ innerCut e r) (hq : Raw e r P y q) (hh : e.hasHelper = true)
    (hk : e.kind ≠ .initialWall) : TipEnds red e r P y J := by
  obtain ⟨c1, c2, -⟩ := cuts_le he hr
  obtain ⟨d1, d2⟩ := hq.cuts he
  have hf := far_sub (red := red) (P := P) (J := J) hq.charge hh hk
  have hn := near_sub (red := red) (P := P) (J := J) hq.charge hh hk
  -- the tips of a step lie in its exposed part
  have ex0 : ∀ u, tipAt red y J u ∈ (drawnMain red y J).exposed u := fun u => .inl (.inr (tip_slot _))
  have ex1 : ∀ u, tipAt red y J (u+1) ∈ (drawnMain red y J).exposed u := fun u => .inr (tip_slot _)
  have gap : ∀ u ∈ (stageOf red e r y J q).gapSteps e r, (drawnMain red y J).exposed u ⊆ nearY red e r P y J := fun u hu z hz =>
    hn (.inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨u, hu, hz⟩))))))
  have far : ∀ u ∈ (stageOf red e r y J q).farSteps e r, (drawnMain red y J).exposed u ⊆ farY red e r P y J := fun u hu z hz =>
    hf (.inl (.inl (.inl (.inl (.inl (.inl (mem_iUnion₂.2 ⟨u, hu, hz⟩)))))))
  have pinch : ((drawnMain red y J).state (y.aperture e r).step).slotTrace 0 ∪
      ((drawnMain red y J).state ((y.aperture e r).step+1)).slotTrace 0 ⊆ farY red e r P y J := fun z hz =>
    hf (.inl (.inl (.inl (.inr hz))))
  refine ⟨d1.le, c1, c2, ?_, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ : ∃ u, y.base - outerCut e r false = u + 1 := ⟨y.base - outerCut e r false - 1, by omega⟩
    rw [hu]
    by_cases h : u = (y.aperture e r).step
    · rw [h]; exact pinch (.inr (tip_slot _))
    · refine far u ⟨.inl ?_, h⟩ (ex1 u)
      change u < y.base - outerCut e r false
      omega
  · exact gap _ ⟨le_rfl, show y.base - innerCut e r < y.base + innerCut e r by omega⟩ (ex0 _)
  · rw [show y.base + innerCut e r = (y.base + innerCut e r - 1) + 1 by omega]
    refine gap _ ⟨?_, ?_⟩ (ex1 _)
    · change y.base - innerCut e r ≤ _; omega
    · change _ < y.base + innerCut e r; omega
  · by_cases h : y.base + outerCut e r true = (y.aperture e r).step
    · rw [h]; exact pinch (.inl (tip_slot _))
    · exact far _ ⟨.inr ⟨le_rfl, d2⟩, h⟩ (ex0 _)

end CriticalFK.P1930
