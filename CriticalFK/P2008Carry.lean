import CriticalFK.P2008Rest
import CriticalFK.P2042Moved

/-! P2008, part 6: **a branch in another chart and another unit** (`run_scaled`, disk; it continues `P2042.carry`): the clock, the trunk and the cut disks, and the arcs of the rim. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2008
open S05 S07
open S04 (DiskAut DiskState autMap boundaryCircle)
open P230 (Shifted Rescaled fac fac_pos fac_coe resc)
open P231 (GoodNode gm mv regap)
open P1863 (GoodDisk)
open P2042 (Firm good_of sound_shift)

variable {a : ℝ} {d d' : MarkedD}

/-- **The transport.** The proof is that of `P2042.carry`. -/
theorem run_scaled {c : ℝ} {A : DiskAut} {J J' : Fld dWin} (G : GoodNode c d J) (G' : GoodNode c d' J') (F : Firm (S44.branchInField d c J))
    (hu : unitField 2 d'.1.1 = shift (MoT.chg 2 dWin (autMap A) (unitField 2 d.1.1)) a) (hJ : J' = mv A J) (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2) :
    Rescaled (fac a) (branchPath (S44.branchInField d c J)) (branchPath (S44.branchInField d' c J')) ∧
    (∀ t, ‖(S44.branchInField d' c J').exploration.geometry.trunk (fac a * t)‖ ≤ 1 ∧
      autMap A ((S44.branchInField d' c J').exploration.geometry.trunk (fac a * t)) = (S44.branchInField d c J).exploration.geometry.trunk t) ∧
    ∀ t σ, IsJump (branchPath (S44.branchInField d' c J')) (fac a * t,σ) → ∃ x x', jumpComponent (S44.branchInField d c J) t σ = some x ∧
      jumpComponent (S44.branchInField d' c J') (fac a * t) σ = some x' ∧ (∀ v ∈ x'.chart '' Metric.ball 0 1, ‖v‖ ≤ 1) ∧
        autMap A '' (x'.chart '' Metric.ball 0 1) = x.chart '' Metric.ball 0 1 := by
  let d₁ : MarkedD := ((resc a d.1.1,d.1.2),d.2)
  have s : Shifted a d d₁ := ⟨rfl,rfl,rfl⟩
  have Q := good_of G F
  have R := Q.run s
  have m₁ : P112.Marks d₁ := s.marks G.marks
  have hu₁ : unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (unitField 2 d₁.1.1) := by
    rw [hu, show unitField 2 d₁.1.1 = shift (unitField 2 d.1.1) a from P229.unit_resc a d.1.1, MoT.S08J.chg_shift (P88.conf_aut A)]
  obtain ⟨ρ,hρ,k,hz⟩ := P231.cov_of_marks (d := d₁) (d' := d') m₁ G'.marks hs ht hu₁
  have sim : P231.Similar (ρ ^ 2).toNNReal (gm c d J) (gm c d' J') := by
    have e := P231.chord_dil m₁ G'.marks hρ hz c J
    have h2 := G'.scale
    rw [hJ, e] at h2
    have := P231.similar_of_scale hρ G.scale h2
    unfold gm
    rw [S44.geometry_eq _ _ _ _ G.marks, S44.geometry_eq _ _ _ _ G'.marks, hJ, e]
    exact this
  have s1 : P231.Sound d₁ (regap (gm c d J)) := (sound_shift G.sound Q s).regap G.proper
  have s2 := G'.sound.regap G'.proper
  have r := s1.twin s2 k sim.scaled
  have e : branchPath (cutReadout 2 (d₁,gm c d J)) = branchPath (S44.branchInField d' c J') := by
    have e : branchPath (cutReadout 2 (d₁,regap (gm c d J))) = branchPath (cutReadout 2 (d',regap (gm c d' J'))) := by
      refine Prod.ext ?_ (Subtype.ext (funext fun t => ?_))
      · exact r.duration
      · exact congrArg (fun z : LengthPath => z.val t) (s1.lengths_eq s2 k sim.scaled)
    exact (P231.path_regap G.proper).symm.trans (e.trans (P231.path_regap G'.proper))
  have hb := fac_pos a
  have RP : Rescaled (fac a) (branchPath (S44.branchInField d c J)) (branchPath (S44.branchInField d' c J')) := e ▸ R.path
  refine ⟨RP,fun t => ⟨P100.trace_le G'.sound.fin.fair G'.marks _,?_⟩,fun t σ hj => ?_⟩
  · -- the trunk
    have h1 : (S44.branchInField d c J).exploration.geometry.trunk t = (cutReadout 2 (d₁,gm c d J)).exploration.geometry.trunk (fac a * t) := (R.trunk t).symm
    rw [h1, ← P231.trunk_regap G.proper]
    have h2 : (S44.branchInField d' c J').exploration.geometry.trunk (fac a * t) = (cutReadout 2 (d',regap (gm c d' J'))).exploration.geometry.trunk (fac a * t) := (P231.trunk_regap G'.proper _).symm
    rw [h2]
    show autMap A (parentTrace d' (regap (gm c d' J')) (completeAt 2 d' (regap (gm c d' J')) (fac a * t))) = parentTrace d₁ (regap (gm c d J)) (completeAt 2 d₁ (regap (gm c d J)) (fac a * t))
    rw [r.complete, k.trace sim.scaled s1.fin.fair]
  · -- the cut disks
    obtain ⟨x',hx'⟩ := P229.component_some G'.matched hj
    obtain ⟨n,h1,h2,h3⟩ := P1864.component_spec hx'
    obtain ⟨y',hy',rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d' (gm c d' J') n).map (pinchChild 2 d' (gm c d' J')) = some x' from h1)
    have hy := hy'
    rw [← P231.cut_regap G'.proper] at hy
    obtain ⟨i,y,hi,L⟩ := P1991.partner_back k sim.scaled s1.fin s2.fin hy
    rw [P231.cut_regap G.proper] at hi
    have ho : (cutReadout 2 (d₁,gm c d J)).exploration.offspring i = some (pinchChild 2 d₁ (gm c d J) y) := by
      show (rawCut 2 d₁ (gm c d J) i).map _ = _; rw [hi]; rfl
    obtain ⟨x,g1,g2,g3,-,g4⟩ := R.offspring' i _ ho
    have tm : (pinchChild 2 d₁ (gm c d J) y).time = fac a * t := by
      rw [← h2]
      show (quantumClock 2 d₁ (gm c d J) y.time).toNNReal = (quantumClock 2 d' (gm c d' J') y'.time).toNNReal
      rw [L.time, ← P231.clock_regap G.proper, ← P231.clock_regap G'.proper, r.clock]
    have hj' : IsJump (branchPath (S44.branchInField d c J)) (t,σ) := by
      refine ⟨pos_of_mul_pos_right hj.1 zero_le,(RP.lt_life hb t).1 hj.2.1,fun h0 => hj.2.2 ?_⟩
      show sideJump _ σ (fac a * t) = 0
      rw [RP.jump hb, h0, mul_zero]
    refine ⟨x,_,?_,hx',P1991.piece_in G' hx',?_⟩
    · refine P1991.component_eq G.matched g1 ?_ ?_ hj'
      · rw [tm] at g2; exact (mul_left_cancel₀ hb.ne' g2).symm
      · rw [← g3]; exact L.side.trans h3
    · rw [← g4]; exact L.region

/-- **Arcs of the rim.** -/
theorem arc_scaled {D D' : DiskState} {A : DiskAut} (g : GoodDisk D) (g' : GoodDisk D') (hu : unitField 2 D' = shift (MoT.chg 2 dWin (autMap A) (unitField 2 D)) a) {x y x' y' : ℂ}
    (hx : ‖x'‖ = 1) (hy : ‖y'‖ = 1) (ex : autMap A x' = x) (ey : autMap A y' = y) : K13.arc (D'.2.2 : Measure ℂ) x' y' = fac a * K13.arc (D.2.2 : Measure ℂ) x y := by
  have hu₁ : unitField 2 D' = MoT.chg 2 dWin (autMap A) (unitField 2 (resc a D)) := by
    rw [hu, show unitField 2 (resc a D) = shift (unitField 2 D) a from P229.unit_resc a D, MoT.S08J.chg_shift (P88.conf_aut A)]
  have hν := (P229.intr_resc g.intr a).boundary g'.intr hu₁
  have k := P1863.arc_move hν g'.rim.1 hx hy
  rw [ex, ey] at k
  have q : ∀ (ν : Measure ℂ) (x y : ℂ), K13.arc ν x y = (ν (S04.initialArc x (S04.turn x y))).toReal := fun ν x y => by
    unfold K13.arc S04.arcMeasure; rw [Measure.restrict_apply_univ]
  rw [q, q, ← k]
  have e : (((resc a D).2.2 : FiniteMeasure ℂ) : Measure ℂ) = fac a • (D.2.2 : Measure ℂ) := rfl
  rw [e, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]

end CriticalFK.P2008
#print axioms CriticalFK.P2008.run_scaled
#print axioms CriticalFK.P2008.arc_scaled
