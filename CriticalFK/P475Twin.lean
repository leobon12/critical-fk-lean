import CriticalFK.P475Regular
import CriticalFK.P231NodeGood

/-! P475, part 4: **two charts of one input have the same children.** `P231.Match.partner` with fewer hypotheses: only the fields of the
disks and the exploration are asked to be good, and regular children on ONE side; on the other side they are regular too. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (DiskAut autMap boundaryLabel CircleLength)
open S07 (freshMarked)
open P100 (Fine2 Cuts)
open P231 (mv gm GoodField Twin Pair Similar regap rootOK_iff)
open MoT.Anc6 (ofStrip)

/-- The rooted disk `d'` is `d` in the chart `θ`. -/
def Rel (θ : DiskAut) (d d' : S05.D) : Prop :=
  unitField 2 d'.1 = chg 2 dWin (autMap θ) (unitField 2 d.1) ∧ autMap θ d'.2 = d.2

/-- The children. -/
abbrev kid (b : ℝ) (d : S05.D) (J : Fld dWin) (u : ℝ) (n : ℕ) : Option (PinchDisk S05.D) :=
  (S44.branchInField (freshMarked d u) b J).exploration.offspring n

/-- The exploration of the input is good. -/
def Gd (b : ℝ) (d : S05.D) (J : Fld dWin) (u : ℝ) : Prop :=
  GoodField (S44.chordField b d.2 (freshMarked d u).2 J)

variable {θ : DiskAut} {b u : ℝ} {d d' : S05.D} {J : Fld dWin}

theorem ok_marks (h : OK d) (hu : u ∈ Ioo (0 : ℝ) 1) : P112.Marks (freshMarked d u) := P231.fresh_marks h.rootOK hu

theorem Rel.bdry (h : OK d) (h' : OK d') (r : Rel θ d d') : (d.1.2.2 : Measure ℂ) = (d'.1.2.2 : Measure ℂ).map (autMap θ) :=
  h.rootOK.intr.boundary h'.rootOK.intr r.1

theorem Rel.target (h : OK d) (h' : OK d') (r : Rel θ d d') (hu : u ∈ Ioo (0 : ℝ) 1) :
    autMap θ (freshMarked d' u).2 = (freshMarked d u).2 := by
  obtain ⟨s, hs, H⟩ := h.len
  obtain ⟨s', hs', H'⟩ := h'.len
  show autMap θ (boundaryLabel d'.1.2.2 d'.2 u) = boundaryLabel d.1.2.2 d.2 u
  rw [P231.label_move θ hs H hs' H' (r.bdry h h') h'.root hu, r.2]

/-- The raw cut behind a child. -/
theorem kid_raw {n : ℕ} {ch : PinchDisk S05.D} (h : kid b d J u n = some ch) :
    ∃ x, rawCut 2 (freshMarked d u) (gm b (freshMarked d u) J) n = some x ∧
      ch = pinchChild 2 (freshMarked d u) (gm b (freshMarked d u) J) x := by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 (freshMarked d u) (gm b (freshMarked d u) J) n).map _ = some ch from h)
  exact ⟨x, hx, e.symm⟩

theorem kid_form {n : ℕ} {ch : PinchDisk S05.D} (h : kid b d J u n = some ch) : ch.disk.1 = S04.diskState 2 ch.disk.1.1 := by
  obtain ⟨x, hx, rfl⟩ := kid_raw h
  obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
  rfl

/-- What two corresponding children have in common. -/
structure Kin (θ : DiskAut) (ch ch' : PinchDisk S05.D) : Prop where
  positive : ch.positive = ch'.positive
  time : ch.time = ch'.time
  side : ch.side = ch'.side
  perimeter : ch.perimeter = ch'.perimeter
  conf : MoT.Conf ch.chart dWin dWin
  conf' : MoT.Conf ch'.chart dWin dWin
  aut : ∃ η : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → ch.chart (autMap η z) = autMap θ (ch'.chart z)) ∧ Rel η ch.disk ch'.disk

theorem geom_similar (h : OK d) (h' : OK d') (r : Rel θ d d') (hu : u ∈ Ioo (0 : ℝ) 1) (g1 : Gd b d J u) (g2 : Gd b d' (mv θ J) u) :
    ∃ k : ℝ≥0, P100.Cov 2 θ k (freshMarked d u) (freshMarked d' u) ∧
      Similar k (gm b (freshMarked d u) J) (gm b (freshMarked d' u) (mv θ J)) := by
  have m1 := ok_marks h hu
  have m2 := ok_marks h' hu
  obtain ⟨ρ, hρ, k, hz⟩ := P231.cov_of_marks m1 m2 r.2 (r.target h h' hu) r.1
  refine ⟨_, k, ?_⟩
  have e := P231.chord_dil m1 m2 hρ hz b J
  have s2 := g2.scale
  change P231.AllScale (S44.chordField b (freshMarked d' u).1.2 (freshMarked d' u).2 _) at s2
  rw [e] at s2
  have := P231.similar_of_scale hρ g1.scale s2
  unfold gm
  rw [S44.geometry_eq _ _ _ _ m1, S44.geometry_eq _ _ _ _ m2, e]
  exact this

theorem gm_fine (h : OK d) (hu : u ∈ Ioo (0 : ℝ) 1) (g1 : Gd b d J u) : Fine2 (gm b (freshMarked d u) J) ∧ P231.Proper (gm b (freshMarked d u) J) := by
  unfold gm
  rw [S44.geometry_eq _ _ _ _ (ok_marks h hu)]
  exact ⟨g1.fine, g1.proper⟩

theorem fine_regap {g : Geometry} (h : Fine2 g) : Fine2 (regap g) :=
  ⟨⟨h.gen.tame, h.gen.full0, h.gen.cont, h.gen.zero, h.gen.gen⟩, h.uniq⟩

/-- **Regular children on one side give regular children on the other side, and all children correspond.** -/
theorem partner (h : OK d) (h' : OK d') (r : Rel θ d d') (hu : u ∈ Ioo (0 : ℝ) 1) (g1 : Gd b d J u) (g2 : Gd b d' (mv θ J) u)
    (hk : ∀ n ch, kid b d J u n = some ch → OK ch.disk) :
    (∀ n' ch', kid b d' (mv θ J) u n' = some ch' → OK ch'.disk ∧ ∃ n ch, kid b d J u n = some ch ∧ Kin θ ch ch') ∧
      ∀ n ch, kid b d J u n = some ch → ∃ n' ch', kid b d' (mv θ J) u n' = some ch' ∧ Kin θ ch ch' := by
  have m1 := ok_marks h hu
  have m2 := ok_marks h' hu
  obtain ⟨c, k, sim⟩ := geom_similar h h' r hu g1 g2
  obtain ⟨f1, p1⟩ := gm_fine h hu g1
  obtain ⟨f2, p2⟩ := gm_fine h' hu g2
  set D := freshMarked d u with hD
  set D' := freshMarked d' u with hD'
  set g := gm b D J with hg
  set g' := gm b D' (mv θ J) with hg'
  have s := sim.scaled
  have F1 := fine_regap f1
  have F2 := fine_regap f2
  -- regular cuts on the first side
  have a1 : ∀ n x, rawCut 2 D (regap g) n = some x → OKf (ofStrip 2 x.disk.1.1) := by
    intro n x hx
    rw [P231.cut_regap p1] at hx
    exact (hk n (pinchChild 2 D g x) (show (rawCut 2 D g n).map _ = _ by rw [hx]; rfl)).fld
  have b1 : P231.AllIntr D (regap g) := by
    intro n x hx
    refine intr_state (a1 n x hx) ?_
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
    rfl
  -- on the second side
  have a2 : ∀ n x, rawCut 2 D' (regap g') n = some x → OKf (ofStrip 2 x.disk.1.1) := by
    intro n' x' hx'
    obtain ⟨c1, -, rfl⟩ := P100.raw_iff.1 hx'
    have c2 := (k.cuts s F1.fair c1.1).2 c1
    have hx := c2.raw k.marks F1.fair 2
    have eU : autMap θ '' bornRegion D' (regap g') (rationalPoint n') =
        bornRegion D (regap g) (rationalPoint (firstProbe (bornRegion D (regap g) (autMap θ (rationalPoint n'))))) := by
      rw [c2.region_eq k.marks F1.fair (c2.probe k.marks F1.fair), k.region s F1.fair c1.1]
    have c3 := c2.of_mem k.marks F1.fair (c2.probe k.marks F1.fair)
    have cF := c3.chart k.marks F1.fair
    have cF' := c1.chart k.marks' F2.fair
    obtain ⟨η, hη⟩ := P100.chart_aut θ cF cF' c1.sub eU
    have hu := P100.child_unit (γ := 2) cF c3.sub cF' c1.sub k.field hη
    have := a1 _ _ hx
    rw [show ofStrip 2 (P100.recd 2 D' (regap g') (rationalPoint n')).disk.1.1 = _ from P100.moved_unit 2 η hu]
    exact this.moved η
  have b2 : P231.AllIntr D' (regap g') := by
    intro n x hx
    refine intr_state (a2 n x hx) ?_
    obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx
    rfl
  have t : Twin θ c D D' (regap g) (regap g') := ⟨k, s, F1, F2, b1, b2⟩
  have key : ∀ {n n' x x'}, rawCut 2 D (regap g) n = some x → rawCut 2 D' (regap g') n' = some x' →
      Pair θ c D D' (regap g) (regap g') x x' → Kin θ (pinchChild 2 D g x) (pinchChild 2 D' g' x') ∧ ‖(pinchChild 2 D' g' x').disk.2‖ = 1 := by
    intro n n' x x' hx hx' M
    obtain ⟨η, t1, t2, t3⟩ := M.chart
    obtain ⟨e1, -⟩ := P231.raw_conf m1 F1 hx
    obtain ⟨e2, -⟩ := P231.raw_conf m2 F2 hx'
    refine ⟨⟨M.positive, ?_, M.side, M.perimeter, e1, e2, η, t1, t2, t3⟩, M.prime⟩
    show (quantumClock 2 D g x.time).toNNReal = (quantumClock 2 D' g' x'.time).toNNReal
    rw [← P231.clock_regap p1, ← P231.clock_regap p2, M.time, t.clock]
  constructor
  · intro n' ch' hc
    obtain ⟨x', hx', rfl⟩ := kid_raw hc
    rw [← hD', ← hg', ← P231.cut_regap p2] at hx'
    obtain ⟨n, x, hx, -, M⟩ := t.back hx'
    obtain ⟨K1, K2⟩ := key hx hx' M
    refine ⟨⟨a2 n' x' hx', kid_form hc, K2⟩, n, _, ?_, K1⟩
    rw [P231.cut_regap p1] at hx
    show (rawCut 2 D g n).map _ = _
    rw [hx]; rfl
  · intro n ch hc
    obtain ⟨x, hx, rfl⟩ := kid_raw hc
    rw [← hD, ← hg, ← P231.cut_regap p1] at hx
    obtain ⟨n', x', hx', -, M⟩ := t.partner hx
    refine ⟨n', _, ?_, (key hx hx' M).1⟩
    rw [P231.cut_regap p2] at hx'
    show (rawCut 2 D' g' n').map _ = _
    rw [hx']; rfl

end CriticalFK.P475
