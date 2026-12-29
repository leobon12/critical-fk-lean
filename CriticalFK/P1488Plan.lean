import CriticalFK.P1488Assembly
import CriticalFK.P1398Scales
import CriticalFK.P580Scales

/-! P1488, plan for `H19.GapHelped`: names and completions with a helper. Finished: the spreading of near and far sets
over whole flags (`P1488Fat`), all topological clauses (`P1488Carry`), the names (`P1488Names`), the assembly
(`P1488Assembly`). The five gaps are combinatorics of ONE stage (1 to 3) or of TWO stages with one record (4, 5). -/
noncomputable section
open Set Filter
open scoped Classical
namespace CriticalFK.P1488
open I01 S03 ST1 P506 P579 P1492

/-- The curve of a completion runs step by step in the exposed part of the drawn trace, at most four flags a step, two from
each end. Idea: `finiteBalancedGeometry` reads `Coloured.geometryOf` for `z.joined` (`z.2.choose_spec`); compare `embeddedSegment`
with `embeddedRun` step by step (same tips and same exposed part, up to the choice of the polygon; `P506Selectors`, `P1487Step`,
`P1487.code_splits`, `P1487.runs_segment`). `advanceCode` is a SHORTEST code, and there is always one with at most two lines, along
slot 0 of the old or of the new polygon (`P506*`, `P508*` for `DrawsAdvance`); one line lies in one flag, so `f 0 = f 1` and
`f 2 = f 3` do. If the two tips are equal the code is empty. Interval ends: `Coloured.pointAt` at integers. No record, no helper;
of use for `H19.GapPlain` too. -/
def GapCurve : Prop := ∀ (red : Bool) (d : ℕ) (z : BalancedCompletion red d), Curve red z

/-- The ordinary sample is a stage, and its tips are far, near, near, far. Take `W.disk = interiorAt red J`, `W.poly = drawnOffspring`,
`W.run` the inner trace, `W.step`, `W.slot` from `y.aperture`, `y.trace.apertureSlot`, `W.offset` the signed distance slot minus
source (`Charge.offset`). `Ok` is `S20.Buffered` read clause by clause (`buffersOf`, `leastOn`), with `P579.exact_of`,
`P506.InitialGeometry`, `P1487.drawn_of`; `Runs` from `targetedSteps` (`TargetSplit` gives `Splits`). `Whole`: `EmbeddedReroot` only
turns the slots. `anchors`: `RegularRecord` puts `helperOffsets` within `v P/200` of `seamNear`, so both anchor slots are in the arc.
`near`, `far`: compare unions; `P580Read`, `P580Helper`. -/
def GapOrdinary : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (red : Bool), ∀ y ∈ targetedBuffered e r P, RegularRecord e r P (passageRecord e r P (targetedView e r y)) →
    ∀ J, Coloured.joinedAt red y.main.2 = some J → TipEnds red e r P y J ∧ ∃ W, Draws red e r P y J W

/-- Every buffered regular completion is a stage. `W.trace = balancedTrace code` (`Runs` from the second half of `P579.Drawing`,
`P1487.GapDrawing_of`, with `Encodes`); aperture and slot from `chargeAt`. The hard part is `poly`: the earlier prescriptions of the
same child are drawn one after the other inside the disk in use. `P1487.drawn_of`, clause on slots of `P579.Drawn`; `P580Read`, `P580Slots`, `P580Charge`).
Then `arc` is `PolygonState.margin > D P` on both sides (`intactLeft`, `intactRight`). Anchors as in `GapOrdinary`. No comparison
of two samples, no `passagePieces`. -/
def GapCompletion : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (grid : ℕ) (red : Bool) (a : Fin d) (z : BalancedCompletion red d),
    RegularRecord e r P (passageRecord e r P (actualView e r a z.1)) →
    S20.Buffered e.regime r P (buffersOf e r P grid (actualView e r a z.1)) true true false →
    ∃ W, DrawsCompletion e r P a z W

/-- Two stages with one record, outside the step of the aperture. The steps of the blocks before and after are equal with their
fillings (`Reads`), so children and rings correspond (`P1492.step_par`, `P1492.same_flag`, `P1492.link_tri`, `P1492Ring`, `P1492Par`:
induct over one block with the band of common slots). Across the gap: `central` moves labels by less than `v P/5`; both halves which
are not protected dip below `-10 D P` (`RegularRecord`), so a slot of the gap is consumed in a block, or in the protected half at a
label near `H`, where it meets the omitted middle of the ring or the first part of the helper. Labels: `Drawn`, clause five.
A slot of a named flag which meets a gap flag has a label within `2 v P` of an end, one which meets an omitted far flag is
beyond `(D - v) P` or older than the outer cut: this is `near`, `far` of the first stage. Tips: read slot 0 from the flag
on its outer side. `W = W'` is allowed. -/
def GapBlocks : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (n n' : ℕ+) (M : ST1.Decorated n) (M' : ST1.Decorated n') (W : Stage M) (W' : Stage M') (R : PassageRecord),
    Twins W W' e r P R → MatchOn W W' e r P (W.seamFlags)ᶜ (W'.seamFlags)ᶜ ∧ TipsMatch W W' e r P

/-- The same inside the step of the aperture: the ring with its two recorded chunks and the helper block in the disk in use. Helper
block: as in `GapBlocks` with `polyWidth`, `polyCentral` (`P1492.step_par`). Chunks: equal runs, so equal places (`basePos`), and the
inner base of a chunk triangle is an inner slot counted from the anchor `H ± near`. `anchors` fixes the helper relative to the
anchors, not to the label: inner distances of one recorded slot from the label differ in the two stages by at most `0.61 v P`.
So: middle triangles lie at inner distance at most `1.305 v P`, inside the near arc `2 v P`; a slot at distance at most `D P`
in `W'` is intact there (`arc`), one beyond it is beyond `(D - v) P` in `W`, so far. For the kind `.negative` there is no
ring and the slots of the disk in use are old slots with their labels. Tips of the two states: slot 0 has a label farther
than `exterior P` from `H` (`ends`), its outer flag is omitted or its place is far in `W`. -/
def GapSeam : Prop := ∀ (e : PassageCase) (d : ℕ), e.Valid d → e.hasHelper = true → ∃ L : ℝ, ∀ r P : ℝ, L ≤ r → L ≤ P →
  ∀ (n n' : ℕ+) (M : ST1.Decorated n) (M' : ST1.Decorated n') (W : Stage M) (W' : Stage M') (R : PassageRecord),
    Twins W W' e r P R → MatchOn W W' e r P W.seamFlags W'.seamFlags ∧ SeamTips W W' e r P

theorem cut_large {e : PassageCase} (he : e.regime.Valid) : ∃ L : ℝ, ∀ r, L ≤ r →
    0 < r ∧ 1 ≤ innerCut e r ∧ 1 ≤ cutLength e r false := by
  have h1 : (0 : ℝ) < e.regime.eta := by exact_mod_cast he.1
  have h2 : (0 : ℝ) < (e.regime.outerBefore : ℝ) - e.regime.eta := by
    have := (lt_min_iff.1 he.2.1).1
    exact sub_pos.2 (by exact_mod_cast this)
  refine ⟨max 1 (max (1/(e.regime.eta : ℝ)) (1/((e.regime.outerBefore : ℝ) - e.regime.eta))), fun r hr => ?_⟩
  obtain ⟨a, b⟩ := max_le_iff.1 hr
  obtain ⟨b, c⟩ := max_le_iff.1 b
  rw [div_le_iff₀ h1] at b
  rw [div_le_iff₀ h2] at c
  have hr0 : 0 < r := by linarith
  refine ⟨hr0, Nat.le_floor (by push_cast; linarith), ?_⟩
  have h3 : innerCut e r + 1 ≤ outerCut e r false := by
    refine Nat.le_floor ?_
    have h4 : (innerCut e r : ℝ) ≤ e.regime.eta * r := Nat.floor_le (by positivity)
    push_cast
    show (innerCut e r : ℝ) + 1 ≤ (e.regime.outerBefore : ℝ) * r
    nlinarith
  unfold cutLength; omega

/-- `H19.GapHelped` from the five gaps. -/
theorem GapHelped_plan (h1 : CriticalFK.P1488.GapCurve) (h2 : CriticalFK.P1488.GapOrdinary) (h3 : CriticalFK.P1488.GapCompletion)
    (h4 : CriticalFK.P1488.GapBlocks) (h5 : CriticalFK.P1488.GapSeam) : CriticalFK.H19.GapHelped := by
  intro _
  refine ⟨allNames, fun c buffers s e a level hb hs he hh hl => ?_⟩
  obtain ⟨L2, h2⟩ := h2 e _ he hh
  obtain ⟨L3, h3⟩ := h3 e _ he hh
  obtain ⟨L4, h4⟩ := h4 e _ he hh
  obtain ⟨L5, h5⟩ := h5 e _ he hh
  obtain ⟨L1, hL⟩ := cut_large he.1
  let K : ℝ := max 1 (max L1 (max L2 (max L3 (max L4 L5))))
  have hK : 1 ≤ K ∧ L1 ≤ K ∧ L2 ≤ K ∧ L3 ≤ K ∧ L4 ≤ K ∧ L5 ≤ K := by
    simp only [K, le_max_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := hK
  have hkind : e.kind = .positive ∨ e.kind = .negative := by simpa [PassageCase.hasHelper] using hh
  have hw : e.kind ≠ .initialWall := by rcases hkind with h | h <;> rw [h] <;> decide
  filter_upwards [hl, P1398.units_large hs K, P580.perimeter_bounds hs (show 0 < K by linarith)] with n hn hr hP
  have hr := hr.2 _ hn
  have hP := (hP _ hn).1
  generalize levelTime c (s n) (level n) = r at *
  generalize levelPerimeter c (s n) (level n) = P at *
  intro r' P' y hy R hR J hJ hd
  obtain ⟨hr0, hi, hcl⟩ := hL r (k1.trans hr)
  obtain ⟨ht, W, hW⟩ := h2 r P (k2.trans hr) (k2.trans hP) buffers.red y hy hR J hJ
  have h0 : R.before.moves ≠ [] := by
    intro h
    have h' : R.before.moves.length = cutLength e r false := hR.2.1
    rw [h, List.length_nil] at h'
    omega
  have self : Twins W W e r P R := ⟨hR, hW.ok, hW.ok, hW.whole, hW.reads, hW.reads, rfl⟩
  have m0 := match_of (h5 r P (k5.trans hr) (k5.trans hP) _ _ _ _ W W R self).1
    (h4 r P (k4.trans hr) (k4.trans hP) _ _ _ _ W W R self).1
  -- every quiet dart has a name
  have named : ∀ q ∈ quietDartsY buffers.red e r P y J, ∃ x : Name, W.Named e r P x (q, false) := by
    intro q hq
    have m1 := (Match.mono_far (Match.mono_far m0 (fat_mono _ hW.far)).symm (fat_mono _ hW.near)).symm
    rw [hW.disk] at m1
    have hq' : q ∈ quietDarts buffers.red (Coloured.interiorAt buffers.red J)
        (fat (Coloured.interiorAt buffers.red J) (nearY buffers.red e r P y J) ∪
          fat (Coloured.interiorAt buffers.red J) (farY buffers.red e r P y J)) := (quietDarts_fat buffers.red).symm ▸ hq
    obtain ⟨-, -, -, x, hx, -⟩ := m1.quiet_dart hq' (p := triangleCorner 0) (corner_side (by decide))
    exact ⟨x, hx⟩
  let x : ST1.Dart (ST4.size J.index) → ℕ := fun q =>
    if h : ∃ x : Name, W.Named e r P x (q, false) then Encodable.encode h.choose else 0
  have hx : ∀ q ∈ quietDartsY buffers.red e r P y J, ∃ v, W.Named e r P v (q, false) ∧ x q = Encodable.encode v := fun q hq =>
    ⟨(named q hq).choose, (named q hq).choose_spec, dite_eq_left (named q hq)⟩
  refine ⟨ht, x, ?_, ?_, ?_⟩
  · intro q hq q' hq' he'
    obtain ⟨v, hv, e1⟩ := hx q hq
    obtain ⟨v', hv', e2⟩ := hx q' hq'
    obtain rfl : v = v' := Encodable.encode_injective (e1.symm.trans (he'.trans e2))
    exact congrArg Prod.fst (m0.right ⟨v, hv, hv⟩ ⟨v, hv, hv'⟩)
  · intro q hq
    obtain ⟨v, hv, e1⟩ := hx q hq
    rw [e1]
    exact listed h0 (named_bound hW.ok hW.reads hv)
  · intro z hz hbz
    have hzr : passageRecord e r P (actualView e r a z.1) = R := record_eq allNames hz
    have hs1 : R.helper.isSome = true := by
      have := hR.2.2.2.2.2.2.2.2.2.2.2
      rw [hh] at this
      obtain ⟨B, hB, -⟩ := this
      exact Option.isSome_iff_exists.2 ⟨B, hB⟩
    have hs2 : decide (R.tags.transfer ≠ .none) = true := by
      have : R.tags = e.tags := hR.2.2.2.2.2.1
      rw [this]
      rcases hkind with h | h <;> simp [PassageCase.tags, h]
    rw [hs1, hs2] at hbz
    obtain ⟨W', hW'⟩ := h3 r P (k3.trans hr) (k3.trans hP) _ buffers.red a z (hzr ▸ hR) hbz
    have tw : Twins W W' e r P R := ⟨hR, hW.ok, hW'.ok, hW.whole, hW.reads, hzr ▸ hW'.reads, by rw [hW.disk, hW'.disk]; rfl⟩
    obtain ⟨a1, a2⟩ := h4 r P (k4.trans hr) (k4.trans hP) _ _ _ _ W W' R tw
    obtain ⟨b1, b2⟩ := h5 r P (k5.trans hr) (k5.trans hP) _ _ _ _ W W' R tw
    refine carried_of hJ hW hW' hi (P1398.cut_le he.1 hr0 true) hw (match_of b1 a1) ?_ ?_ a2 b2 (h1 _ _ z) hd
    · intro u' hu
      exact (em (u' ∈ W'.seamFlags)).elim (fun h => b1.gapInside h hu) fun h => a1.gapInside h hu
    · intro u u' hu
      exact (em (u' ∈ W'.seamFlags)).elim (fun h => b1.inside h hu) fun h => a1.inside h hu

end CriticalFK.P1488
