import CriticalFK.P2042Pair
import CriticalFK.P1991Cuts

/-! P2042, part 6: **a soft branch stays soft in another chart and after a constant is added to the real field** (`carry`). So the branches of the moved exploration of `P1993.Moved`, of which only
`P1993.Sharp` is known, inherit clock, recovery and pieces from the exploration which was moved. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2042
open S05 S07
open S04 (DiskAut autMap)
open P230 (Shifted fac fac_pos fac_coe resc)
open P231 (GoodNode gm mv Sound regap)

/-- The law of large numbers at every raw time, for the geometry itself. -/
theorem good_of {c : ℝ} {d : MarkedD} {J : Fld dWin} (G : GoodNode c d J) (F : Firm (S44.branchInField d c J)) : P230.Good d (gm c d J) := by
  have M : MatchedJumps (cutReadout 2 (d, gm c d J)) := G.matched
  have U : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d (gm c d J) → S11.UniformClock (branchPath (cutReadout 2 (d, gm c d J))) T := F.clock.1
  exact ⟨G.marks, G.sound.fin.fair, P230.key_of M U (P230.late_of G.marks G.sound.fin.fair M U F.nice.born F.nice.dies F.nice.trunk)⟩

variable {a : ℝ} {d d' : MarkedD} {g : Geometry}

/-- The proof is that of `P229.Able.shift`. -/
theorem sound_shift (S : Sound d g) (G : P230.Good d g) (s : Shifted a d d') : Sound d' g := by
  have r := G.run s
  have hb := fac_pos a
  have e : ∀ t, fac a * ((fac a)⁻¹ * t) = t := mul_inv_cancel_left₀ hb.ne'
  have hdur : ∀ t : ℝ≥0, ((fac a * t : ℝ≥0) : ℝ≥0∞) < duration 2 d' g ↔ (t : ℝ≥0∞) < duration 2 d g := r.path.lt_life hb
  have hcomp : ∀ t, completeAt 2 d' g (fac a * t) = completeAt 2 d g t := r.complete
  refine ⟨S.fin, fun n c hc => ?_, ?_⟩
  · obtain ⟨c', h1, -⟩ := s.symm.raw hc
    have h2 := S.cuts n c' h1
    have hC := (P230.raw_fields h1).1
    have e1 : c.disk.1 = pulledDisk 2 d'.1.1 (componentChart (bornRegion d' g (rationalPoint n))) := by
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hc; rfl
    have e2 : c'.disk.1 = pulledDisk 2 d.1.1 (componentChart (bornRegion d g (rationalPoint n))) := by
      obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 h1; rfl
    rw [e1, (s.geom g).2.2.1, s.pulled (P100.Cht.conf (hC.chart G.marks G.fair) hC.sub), ← e2]
    exact P229.intr_resc h2 a
  · have hm : Measure.QuasiMeasurePreserving (fun t : ℝ => (fac a : ℝ)⁻¹ * t) volume volume := by
      refine ⟨measurable_const_mul _, ?_⟩
      rw [Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hb.ne'))]
      exact Measure.smul_absolutelyContinuous
    filter_upwards [hm.ae S.post] with t ht ht0 hs
    have e3 : t.toNNReal = fac a * ((fac a : ℝ)⁻¹ * t).toNNReal := by
      rw [Real.toNNReal_mul (inv_nonneg.2 (NNReal.coe_nonneg _)), ← NNReal.coe_inv, Real.toNNReal_coe, e]
    rw [e3] at hs ⊢
    rw [hcomp]
    have h1 := ht (mul_pos (inv_pos.2 (NNReal.coe_pos.2 hb)) ht0) ((hdur _).1 hs)
    show P231.Intr (pulledDisk 2 d'.1.1 (componentChart (targetComponent d' g _)))
    rw [(s.geom g).1, s.pulled (P230.target_conf G.marks G.fair _)]
    exact P229.intr_resc h1 a

/-- **The transport.** -/
theorem carry {c : ℝ} {A : DiskAut} {J J' : Fld dWin} (G : GoodNode c d J) (G' : GoodNode c d' J') (F : Firm (S44.branchInField d c J))
    (hu : unitField 2 d'.1.1 = shift (MoT.chg 2 dWin (autMap A) (unitField 2 d.1.1)) a) (hJ : J' = mv A J) (hs : autMap A d'.1.2 = d.1.2) (ht : autMap A d'.2 = d.2) :
    Soft (S44.branchInField d' c J') := by
  let d₁ : MarkedD := ((resc a d.1.1, d.1.2), d.2)
  have s : Shifted a d d₁ := ⟨rfl, rfl, rfl⟩
  have Q := good_of G F
  have R := Q.run s
  have m₁ : P112.Marks d₁ := s.marks G.marks
  have hu₁ : unitField 2 d'.1.1 = MoT.chg 2 dWin (autMap A) (unitField 2 d₁.1.1) := by
    rw [hu, show unitField 2 d₁.1.1 = shift (unitField 2 d.1.1) a from P229.unit_resc a d.1.1, MoT.S08J.chg_shift (P88.conf_aut A)]
  obtain ⟨ρ, hρ, k, hz⟩ := P231.cov_of_marks (d := d₁) (d' := d') m₁ G'.marks hs ht hu₁
  have sim : P231.Similar (ρ ^ 2).toNNReal (gm c d J) (gm c d' J') := by
    have e := P231.chord_dil m₁ G'.marks hρ hz c J
    have h2 := G'.scale
    rw [hJ, e] at h2
    have := P231.similar_of_scale hρ G.scale h2
    unfold gm
    rw [S44.geometry_eq _ _ _ _ G.marks, S44.geometry_eq _ _ _ _ G'.marks, hJ, e]
    exact this
  have s1 : Sound d₁ (regap (gm c d J)) := (sound_shift G.sound Q s).regap G.proper
  have s2 := G'.sound.regap G'.proper
  have r := s1.twin s2 k sim.scaled
  have e : branchPath (cutReadout 2 (d₁, gm c d J)) = branchPath (S44.branchInField d' c J') := by
    have e : branchPath (cutReadout 2 (d₁, regap (gm c d J))) = branchPath (cutReadout 2 (d', regap (gm c d' J'))) := by
      refine Prod.ext ?_ (Subtype.ext (funext fun t => ?_))
      · exact r.duration
      · exact congrArg (fun z : LengthPath => z.val t) (s1.lengths_eq s2 k sim.scaled)
    exact (P231.path_regap G.proper).symm.trans (e.trans (P231.path_regap G'.proper))
  have hb := fac_pos a
  refine ⟨e ▸ P229.rescaled_clock hb R.path F.clock, e ▸ P229.rescaled_recovery hb R.path F.recovery, fun n ch hc => ?_⟩
  obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 (show (rawCut 2 d' (gm c d' J') n).map (pinchChild 2 d' (gm c d' J')) = some ch from hc)
  rw [← P231.cut_regap G'.proper] at hx'
  obtain ⟨i, x, hx, L⟩ := P1991.partner_back k sim.scaled s1.fin s2.fin hx'
  rw [P231.cut_regap G.proper] at hx
  have ho : (cutReadout 2 (d₁, gm c d J)).exploration.offspring i = some (pinchChild 2 d₁ (gm c d J) x) := by
    show (rawCut 2 d₁ (gm c d J) i).map _ = _; rw [hx]; rfl
  obtain ⟨c₀, h1, -, -, -, h2⟩ := R.offspring' i _ ho
  have hreg : Reg (x.chart '' Metric.ball 0 1) := by
    have := F.reg i c₀ h1
    rwa [← h2] at this
  obtain ⟨k1, k2⟩ := P231.raw_conf G'.marks s2.fin hx'
  obtain ⟨k3, -⟩ := P231.raw_conf m₁ s1.fin (by rw [P231.cut_regap G.proper]; exact hx)
  have hin : ∀ {f : ℂ → ℂ}, MoT.Conf f dWin dWin → f '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
    rintro f hf _ ⟨z, hz, rfl⟩
    exact mem_ball_zero_iff.2 (P88.mem_disk.1 (hf.maps (P88.mem_disk.2 (mem_ball_zero_iff.1 hz))))
  have e4 : x'.chart '' Metric.ball 0 1 = autMap (P88.autI A) '' (x.chart '' Metric.ball 0 1) := by
    rw [← L.region, image_image]
    refine (image_id' _).symm.trans (image_congr fun z hz => ?_)
    exact (P100.aut_left A (mem_ball_zero_iff.1 (hin k1 hz)).le).symm
  show Reg (x'.chart '' Metric.ball 0 1)
  rw [e4]
  refine reg_image (P88.autMap_cont _) ?_ ?_ (hin k3) hreg
  · intro z hz v hv h
    have := congrArg (autMap A) h
    rwa [P100.aut_right A (mem_closedBall_zero_iff.1 hz), P100.aut_right A (mem_closedBall_zero_iff.1 hv)] at this
  · rw [P1853.ball_onto]; exact reg_ball

end CriticalFK.P2042
#print axioms CriticalFK.P2042.carry
