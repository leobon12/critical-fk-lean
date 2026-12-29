import CriticalFK.P231Node
import CriticalFK.P475Test

/-! P1991: **the cut disks of two parents with corresponding marks and geometries** (`partner`, `partner_back`), whatever their real fields are: a raw cut reads the real field only in its disk and
in its perimeter (`raw_disk`); so the real field of the second parent may be exchanged (`exists_cov`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1991
open S05
open IGBlueprint (dWin hWin)
open S04 (DiskAut autMap)
open P100 (Cov Scaled Fine2 Cuts)

/-- What a cut tells of the geometry: capacity time, side, sign, root and region. -/
structure SameCut (x y : PinchDisk S05.D) : Prop where
  time : x.time = y.time
  side : x.side = y.side
  positive : x.positive = y.positive
  root : x.root = y.root
  chart : x.chart = y.chart

/-- The raw cuts do not read the real field, except in disk and perimeter. -/
theorem raw_disk (D₁ D₂ : S04.DiskState) (x y : ℂ) (g : Geometry) {n : ℕ} {c : PinchDisk S05.D} (h : rawCut 2 ((D₁,x),y) g n = some c) :
    ∃ c', rawCut 2 ((D₂,x),y) g n = some c' ∧ SameCut c c' := by
  obtain ⟨h1, h2, rfl⟩ := P100.raw_iff.1 h
  exact ⟨P100.recd 2 ((D₂,x),y) g (rationalPoint n), P100.raw_iff.2 ⟨h1, h2, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

/-- A disk with a given field. -/
theorem exists_unit (U : IGBlueprint.Fld dWin) : ∃ D : S04.DiskState, unitField 2 D = U := by
  refine ⟨(P475.mk (MoT.chg 2 hWin S04.cayley U,0)).1, ?_⟩
  rw [P475.unit_mk, MoT.chg_comp 2 P88.conf_cayley P88.conf_uncayley]
  refine (MoT.S03S2.chg_congr' (V := dWin) 2 (f := S04.cayley ∘ S04.uncayley) (g := id) (fun w hw => ?_) _).trans (MoT.chg_id 2 _)
  exact P88.cayley_uncayley fun e => by have := P88.mem_disk.1 hw; rw [e, norm_one] at this; exact lt_irrefl _ this

variable {A : DiskAut} {c : ℝ≥0} {d d' : MarkedD} {g g' : Geometry}

/-- x is the image of x' under A, with capacity times multiplied by c. -/
structure Linked (A : DiskAut) (c : ℝ≥0) (x x' : PinchDisk S05.D) : Prop where
  time : x.time = c * x'.time
  side : x.side = x'.side
  positive : x.positive = x'.positive
  root : autMap A x'.root = x.root
  region : autMap A '' (x'.chart '' Metric.ball 0 1) = x.chart '' Metric.ball 0 1

theorem raw_region (hd : P112.Marks d) (hg : P100.Fair g) {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    x.chart '' Metric.ball 0 1 = bornRegion d g (rationalPoint n) := by
  obtain ⟨h1, -, rfl⟩ := P100.raw_iff.1 hx
  exact (h1.chart hd hg).bij.image_eq

/-- `P231.Twin.partner` without lengths. -/
theorem partner_cov (k : Cov 2 A c d d') (s : Scaled c g g') (fin : Fine2 g) (fin' : Fine2 g') {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    ∃ n' x', rawCut 2 d' g' n' = some x' ∧ autMap A '' bornRegion d' g' (rationalPoint n') = bornRegion d g (rationalPoint n) ∧ Linked A c x x' := by
  have hf := fin.fair
  have hf' := fin'.fair
  obtain ⟨h1, h2, h3⟩ := P100.raw_iff.1 hx
  have hr := raw_region k.marks hf hx
  set q := rationalPoint n
  set q0 := autMap (P88.autI A) q with hq0
  have eq0 : autMap A q0 = q := P100.aut_right A (P100.mem_D.1 h1.1).le
  have hD0 : q0 ∈ IGBlueprint.D := P100.aut_ball _ h1.1
  have hc0 : Cuts d' g' q0 := (k.cuts s hf hD0).1 (by rw [eq0]; exact h1)
  set n' := firstProbe (bornRegion d' g' q0) with hn'
  set p' := rationalPoint n'
  have hp' : p' ∈ bornRegion d' g' q0 := hc0.probe k.marks' hf'
  have hcp : Cuts d' g' p' := hc0.of_mem k.marks' hf' hp'
  have er : bornRegion d' g' p' = bornRegion d' g' q0 := hc0.region_eq k.marks' hf' hp'
  have eb : birthTime d' g' p' = birthTime d' g' q0 := hc0.birth_eq k.marks' hf' hp'
  have hx' : rawCut 2 d' g' n' = some (P100.recd 2 d' g' p') := hc0.raw k.marks' hf' 2
  have eU : autMap A '' bornRegion d' g' p' = bornRegion d g q := by rw [er, ← k.region s hf hD0, eq0]
  have ht : (birthTime d g q).toNNReal = c * (birthTime d' g' p').toNNReal := by
    rw [eb, ← eq0, k.birth s hf hD0, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have hr' := raw_region k.marks' hf' hx'
  refine ⟨n', _, hx', eU, ?_, ?_, ?_, ?_, by rw [hr', hr]; exact eU⟩
  · rw [h3]; exact ht
  · rw [h3]
    show birthSide d g q = birthSide d' g' p'
    rw [← eq0, k.side s fin fin' hD0 (hc0.cut k.marks' hf').pos]
    exact (P231.side_same' k.marks' fin' hc0 hp').symm
  · rw [h3]
    show decide (isPositiveBirth g _) = decide (isPositiveBirth g' _)
    rw [ht]
    exact decide_eq_decide.2 (P100.positive_scale s _)
  · rw [h3]
    show autMap A (parentTrace d' g' _) = parentTrace d g _
    rw [k.trace s hf, ht]

/-- Corresponding marks and charts of the half-plane, and any field: exchange the field of d'. -/
theorem exists_cov (hd : P112.Marks d) (hd' : P112.Marks d') (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ z : ℂ, 0 ≤ z.im → autMap A (P110.Mo d'.1.2 (P101.mid d'.1.2 d'.2) z) = P110.Mo d.1.2 (P101.mid d.1.2 d.2) (ρ * z)) ∧
      ∃ D₂ : S04.DiskState, Cov 2 A (ρ ^ 2).toNNReal d ((D₂,d'.1.2),d'.2) := by
  obtain ⟨D₂, h2⟩ := exists_unit (MoT.chg 2 dWin (autMap A) (unitField 2 d.1.1))
  obtain ⟨ρ, hρ, k, hz⟩ := P231.cov_of_marks (d' := ((D₂,d'.1.2),d'.2)) hd hd' hs ht h2
  exact ⟨ρ, hρ, hz, D₂, k⟩

variable {D₂ : S04.DiskState}

theorem SameCut.link {x y y' : PinchDisk S05.D} (h : Linked A c x y) (e : SameCut y y') : Linked A c x y' :=
  ⟨h.time.trans (by rw [e.time]), h.side.trans e.side, h.positive.trans e.positive, by rw [← e.root]; exact h.root, by rw [← e.chart]; exact h.region⟩

/-- **The partner of a cut**, whatever the real fields are. -/
theorem partner (k : Cov 2 A c d ((D₂,d'.1.2),d'.2)) (s : Scaled c g g') (fin : Fine2 g) (fin' : Fine2 g') {n : ℕ} {x : PinchDisk S05.D} (hx : rawCut 2 d g n = some x) :
    ∃ n' x', rawCut 2 d' g' n' = some x' ∧ Linked A c x x' := by
  obtain ⟨n', y, hy, -, L⟩ := partner_cov k s fin fin' hx
  obtain ⟨x', h1, h2⟩ := raw_disk D₂ d'.1.1 d'.1.2 d'.2 g' hy
  exact ⟨n', x', h1, h2.link L⟩

/-- **Every cut of the second parent is a partner.** -/
theorem partner_back (k : Cov 2 A c d ((D₂,d'.1.2),d'.2)) (s : Scaled c g g') (fin : Fine2 g) (fin' : Fine2 g') {n' : ℕ} {x' : PinchDisk S05.D}
    (hx' : rawCut 2 d' g' n' = some x') : ∃ n x, rawCut 2 d g n = some x ∧ Linked A c x x' := by
  obtain ⟨y, hy, e⟩ := raw_disk d'.1.1 D₂ d'.1.2 d'.2 g' hx'
  have hf := fin.fair
  obtain ⟨h1, -, -⟩ := P100.raw_iff.1 hy
  have h2 := (k.cuts s hf h1.1).2 h1
  have hx := h2.raw k.marks hf 2
  obtain ⟨m, z, hz, e2, L⟩ := partner_cov k s fin fin' hx
  have e3 : autMap A '' bornRegion ((D₂,d'.1.2),d'.2) g' (rationalPoint n') = autMap A '' bornRegion ((D₂,d'.1.2),d'.2) g' (rationalPoint m) := by
    rw [e2, h2.region_eq k.marks hf (h2.probe k.marks hf), k.region s hf h1.1]
  have e4 := P100.raw_index hz hy (P100.aut_image_inj A (P100.region_sub _ _ _) (P100.region_sub _ _ _) e3.symm)
  subst e4
  obtain rfl : z = y := Option.some.inj (hz.symm.trans hy)
  exact ⟨_, _, hx, SameCut.link L ⟨e.time.symm, e.side.symm, e.positive.symm, e.root.symm, e.chart.symm⟩⟩

end CriticalFK.P1991
#print axioms CriticalFK.P1991.partner_back
