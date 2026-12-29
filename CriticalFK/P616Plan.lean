import CriticalFK.P616Gaps
import CriticalFK.S49Statements1
import CriticalFK.S49Statements2
import CriticalFK.P616Free

/-! P616, plan for E3 (`S49.E3_transfer`). The disk `l⁻² D°(l) ⊗ nest` and the sphere are put on one space, where they agree in windows `|z| < e^K`, `K → ∞`
(Gap1, Gap2). The insides of the loops agree exactly, the outsides converge (Gap6), so the identity `InsideFree` passes to the limit for continuous tests with
weights (Gap8, with Gap7), and then for all tests (proved: `insideFree_of_limited`). The cuts of the sphere exist: Gap4 (what the disks give), Gap3
(deterministic), Gap5 (measurable choice). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P616
open S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-- The area of the disk far from the circle of the maximum, with the field on the disk written by the lateral field of the plane.
Proved: `P616Sum.halfLat_eq`, `P616Centre.centred` (the centred disk is the sphere plus `harm`), `P616Area.inner_area` (area at distance ≥ 1 from the circle is
at most `e^{2S}` times the area of the sphere in the chart of the maximum, `S` = bound of `harm` on `|u| ≤ e^{-1}`), `P616Last` (`lastTime` measurable),
`P616Path` (transience `ae_up`, scaling `sclW_law`, `lastTime_scl`, `low_scl`, `Up.eq_one`). First step, not proved yet: for `M` large, `Low w M` holds up to small
probability; by `low_scl` this is continuity of `deficit w` at `lastTime w 1`.
Idea: `(w, M, Y, a) ↦ (w, M, dilY (lastTime w M) Y, a)` preserves the measure. On `|H| ≤ m` with `|log perim|` at most `J`, `M` lies in an interval of length
`2(m+J)`; first choose `J`, `S`, then `K` with small area of the sphere of height at most `m` outside `e^K`. In the collar `e^{-1} < |u| < 1` the radial part is at
most `H - M/2` by `Low`, `M ≥ -log l - m - J`, and the area of the lateral field there is finite, because `mass (polarDisk l p) < ⊤` almost surely (`E1_polar`
and `P601.E1_marks_of`). -/
def Gap1 : Prop := E1_polar → Tail

/-- The coupling. For fixed `K`: laws of (height, field on `coreWin K`, loops within `e^K`) for the disk (`E1_polar` with the turning angle, `E1_sphere`; the
loops are independent, dilated by the random `e^T`: `S43.NestedDisk` second half, `E1_loops`, `LoopNames`) and for the sphere are close in total variation on
bounded heights. Common part of two finite measures, disintegration on standard Borel spaces, then a product kernel over `j` with errors `2^{-j}` and
Borel–Cantelli. The areas agree up to `δ` by `Tail`. Missing mass of the disk on `{mass ∈ [a,1/a]}`: `l⁻² D°(l)` has there the mass `∫ e^{-l²/v} dv/v`
(`P601.E1_marks_of`), at most the mass of the sphere (`E1_twoEnded`), and the coupled part has almost the mass of the sphere: so bounded heights suffice. -/
def Gap2 : Prop := Tail → E1_polar → E1_sphere → E1_twoEnded → E1_loops → LoopNames → S43.NestedDisk → Coupling

/-- Deterministic: the two inner halves of `L` in `y` and in the flipped sphere, and one disk which agrees with `y` around `L`, give the cut with every root.
Outer chart: `inv ∘ b'` (turned), `O = (0, rimFields a 0 h, loops of the flipped inside)`; areas from the flipped side and `P291.ag_chart`. Lengths: the outside
in the disk is `chg χ` of the outside on the sphere for a collar map `χ` (`P613Collar`, `P613CollarFields`), so `Charted` on both sides carries `match_len` from
the disk to the sphere, first at one root, then at all roots (`P613SeamLabels`, `P613Orientation`, `P612.circle_rotation_push`, `P612RingFlip`). Existence of
loops through a chart, uniqueness of charts: `P612RimLoops`, `P615Same.chart_unique`. -/
def Gap3 : Prop := Assemble

/-- What holds almost surely on the sphere. `E2_deep (l j)`: almost every disk has cuts at all loops around 0 (`CutLaw.base`, `valid`; atoms of `counting`), and
the insides are `Charted` (`InsideFree`, `P625`: the property is invariant under constants, so one null set serves all perimeters). By the coupling these hold
for `ω.2 j`, `ω ∈ S j`, hence `near` and `disk` for the loops of `ω.1` in `|z| < e^{K j}`: the inside is the same after `z ↦ c z`; `K j → ∞` gives all loops
(`Measure.ae_ae_of_ae_compProd`). `far`: the flipped sphere has the same law (`E1_twoEnded`, `WholePlaneMobius`). `good`: `P54CylinderGood`. `disjoint`:
`WholePlane`. Loops around large disks: small loops around 0 in `nest` (`E2_count`, local finiteness), dilation, coupling, flip. -/
def Gap4 : Prop := Coupling → E1_twoEnded → E2_deep → E2_count → LoopNames → S43.NestedDisk → S43.WholePlane → S43.WholePlaneMobius →
  ∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) → Ready y (occurrenceLoop i)

/-- Existence of the law of a cut when all cuts exist. Outside, inside and charts are the unique points of a Borel relation over (surface, loops, loop, root):
`P615ChartMeas.graph_measurable`, `P615MapSets` (Borel conditions on charts; for the outer chart use `z ↦ 1/z`), uniqueness `P612.window_cut_unique_at_root`,
joint measurability of `chg` in the chart (`MoT.S05M6.measurable_chg_family`). First a measurable reference root on the loop, then the root at the uniform
fraction `t` of the length; `uniform` by `P612.root_integral_eq`. `count`: `P613.measurable_counting_around`; `P612.countKernel`. -/
def Gap5 : Prop := SFinite twoEnded → (∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint) → Holes → ∃ J, SphereCut J

/-- Deterministic convergence of the outsides. With the outer charts `a` of the sphere and `a j` of the disks, `a⁻¹ ∘ (c j)⁻¹ ∘ a j` is an injective map of a ring
into the punctured disk which keeps the circle and 1; its image contains `r < |u|` with `r → 0`; by reflection in the circle and normal families it tends to
the identity on compacts of the closed disk without 0 (`P615Unique.rot_zero`). So the tests of the fields converge (fields are continuous functionals), and the
loops in windows converge uniformly. Other loops of the disk lie outside a large loop of `y` which is seen in the disk (`Unbounded`, disjointness), so they are
small in the chart: `ST3.EpsilonMatching`. `I' j = I` as soon as `L` is in the window (`P612Loops.loopsBy_unique`). -/
def Gap6 : Prop := RimLimit

/-- `rimArea` by monotone limits in the rings (`LoopHole.outer`, `P47.measurable_criticalChaos`). `N O` is the sum over the loops `M` of `O.2.2` around 0 (and
around the hole `|u| ≤ |q|`) of the indicator that the area of `O` inside `M` is at least `a`: a kernel evaluated on a jointly measurable set, as in
`P613.depth_integral`, `P613.measurable_depth`, `P613Surround`. The loops of `Γ` which surround `L` correspond to them by `LoopsThrough`; disjointness: a loop
around 0 which surrounds `L` lies in the outside of `L`. -/
def Gap7 : Prop := RimCount

/-- The limit. Weights `1{N ≤ n, a ≤ rimArea ≤ b}` with `a` outside a countable set of atoms: every surface has at most `n+1` counted loops, and the total area is
at least `a`. `E2_deep (l j)` gives the identity for the disks; as an integral over the coupling it is `∑` over loops of the mean over roots (`CutLaw.uniform`,
`P612.root_integral_eq`, `P612.label_integral`); on `S j` the counted loops of the disk are those of the sphere, the insides and `refresh` are equal, the probes
converge (`RimLimit`), bounded convergence. Lost mass: last clause of `Coupling`; large areas: `gauge ≤ 1/(1 + v - b)` against `dv/v` (`P601.E1_marks_of`,
`E1_twoEnded`; loops have area 0: `S01.U2_5_NullSets`, proved). The same weights show finiteness and that every loop is seen by some weight. -/
def Gap8 : Prop := Coupling → RimLimit → RimCount → Holes → (∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ y.2.IsSimpleDisjoint) → E1_twoEnded → E2_deep → E2_count →
  ∀ J, SphereCut J → Limited J

theorem E3_transfer_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8)
    (hp : E1_polar) (hs : E1_sphere) (ht : E1_twoEnded) (hl : E1_loops) (hn : LoopNames) (hd : E2_deep) (hc : E2_count)
    (n1 : S43.NestedDisk) (n2 : S43.WholePlane) (n3 : S43.WholePlaneMobius) : S49.E3_transfer := by
  have hC := h2 (h1 hp) hp hs ht hl hn n1
  have hR := h4 hC ht hd hc hn n1 n2 n3
  have hH : Holes := hR.mono fun y hy i hi p hp => h3 y _ (hy.2 i hi) p hp
  have hw : ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint := (n2.2 wholeP hn.2.1).2.1
  have := ht.2.1
  obtain ⟨J, hJ⟩ := h5 ht.2.1 hw hH
  have hU : ∀ᵐ y ∂ballLaw, Unbounded y.2 ∧ y.2.IsSimpleDisjoint :=
    (hR.mono fun _ h => h.1).and (Measure.quasiMeasurePreserving_snd.ae hw)
  exact ⟨J, hJ, insideFree_of_limited hJ (h8 hC h6 h7 hH hU ht hd hc J hJ)⟩

end CriticalFK.P616
