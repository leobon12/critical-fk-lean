import CriticalFK.P1853Disk
import CriticalFK.P1991Ready
import CriticalFK.P229Able
import CriticalFK.P1853Pair
import CriticalFK.P467Scale

/-! P2055, part 3: **lengths in another unit.** A good disk, a good rim, a good node stay good if the field of the disk is lowered by a constant (`disk_resc`, `rim_resc`, `node_shift`); the branch is the
same with all lengths and times multiplied (`run_of`). Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2055
open S05
open S07 (cutReadout branchPath MatchedJumps)
open P230 (fac resc Shifted RunScaled fac_pos fac_coe)
open P231 (GoodNode gm)

variable {l : ℝ} {D : S04.DiskState} {ν : Measure ℂ}

theorem fac_top (l : ℝ) : (fac l : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
theorem fac_ofReal (l : ℝ) : (fac l : ℝ≥0∞) = ENNReal.ofReal (Real.exp l) := rfl

theorem length_resc {s : ℝ} (h : S04.CircleLength (D.2.2 : Measure ℂ) s) (l : ℝ) : S04.CircleLength ((resc l D).2.2 : Measure ℂ) (Real.exp l * s) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [P467.resc_len]
  refine ⟨by rw [Measure.smul_apply, h1, smul_zero], by rw [Measure.smul_apply, h2, smul_eq_mul, fac_ofReal, ENNReal.ofReal_mul (Real.exp_pos l).le],
    fun z => by rw [Measure.smul_apply, h3, smul_zero], fun O hO hn => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos (P467.fac_ne l) (h4 O hO hn).ne'

theorem rim_resc (h : P1853.GoodRim (D.2.2 : Measure ℂ)) (l : ℝ) : P1853.GoodRim ((resc l D).2.2 : Measure ℂ) := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨_, mul_pos (Real.exp_pos l) hs, length_resc h l⟩

theorem disk_resc (h : P1863.GoodDisk D) (l : ℝ) : P1863.GoodDisk (resc l D) := by
  obtain ⟨g, p⟩ := (P1853.goodRim_iff _).1 (rim_resc ((P1853.goodRim_iff _).2 ⟨h.rim, h.pos⟩) l)
  refine ⟨P229.intr_resc h.intr l, ⟨?_, ?_⟩, ?_, g, p⟩
  · rw [P230.unitField_resc]
    exact P47.criticalGood_add h.fine.1 continuousOn_const
  · rw [P230.unitField_resc, P52.criticalChaos_shift, ← h.fine.2]
    exact FiniteMeasure.toMeasure_smul _ _
  · conv_lhs => rw [h.read, ← P230.diskState_shift]
    rfl

variable {c : ℝ} {d d' : MarkedD} {J : Fld dWin}

/-- **The run of a good node may be rescaled.** -/
theorem run_good (G : GoodNode c d J) (N : P1860.NiceRun (S44.branchInField d c J))
    (U : ∀ T : ℝ≥0, (T : ℝ≥0∞) < (S44.branchInField d c J).exploration.lifetime → S11.UniformClock (branchPath (S44.branchInField d c J)) T) : P230.Good d (gm c d J) :=
  ⟨G.marks, G.sound.fin.fair, P230.key_of G.matched U (P230.late_of G.marks G.sound.fin.fair G.matched U N.born N.dies N.trunk)⟩

theorem run_of (R : P230.Good d (gm c d J)) (s : Shifted l d d') : RunScaled (fac l) (S44.branchInField d c J) (S44.branchInField d' c J) := by
  have e : gm c d' J = gm c d J := by unfold P231.gm; rw [s.src, s.tgt]
  have := R.run s
  show RunScaled _ (cutReadout 2 (d, gm c d J)) (cutReadout 2 (d', gm c d' J))
  rw [e]; exact this

theorem matched_scaled {b : ℝ≥0} (hb : 0 < b) {B B' : S07.CriticalBranch} (r : RunScaled b B B')
    (hp : ∀ n x x', B.exploration.offspring n = some x → B'.exploration.offspring n = some x' → x'.perimeter = b * x.perimeter) (h : MatchedJumps B) : MatchedJumps B' := by
  have hb' : (0 : ℝ) < b := hb
  have J : ∀ (t : ℝ≥0) a, S07.IsJump (branchPath B') (b * t, a) ↔ S07.IsJump (branchPath B) (t, a) := fun t a => by
    unfold S07.IsJump
    simp only [r.path.lt_life hb, r.path.jump hb, mul_pos_iff_of_pos_left hb, ne_eq, mul_eq_zero, hb'.ne', false_or]
  refine ⟨fun n x' hx' => ?_, fun j hj => ?_⟩
  · obtain ⟨x, hx, h1, h2, h3, -⟩ := r.offspring' n x' hx'
    obtain ⟨a, k1, k2, k3, k4⟩ := h.1 n x hx
    refine ⟨a, k1.trans h2.symm, by rw [h1]; exact (J _ _).2 k2, ?_, ?_⟩
    · rw [h1, r.path.jump hb, abs_mul, abs_of_pos hb', hp n x x' hx hx', k3]
    · rw [h1, r.path.jump hb, h3, k4]; exact (mul_pos_iff_of_pos_left hb').symm
  · obtain ⟨u, a⟩ := j
    obtain ⟨t, rfl⟩ : ∃ t, u = b * t := ⟨b⁻¹ * u, (mul_inv_cancel_left₀ hb.ne' u).symm⟩
    obtain ⟨n, ⟨x, k1, k2, k3⟩, k4⟩ := h.2 (t, a) ((J _ _).1 hj)
    obtain ⟨x', h0, h1, h2, -⟩ := r.offspring n x k1
    refine ⟨n, ⟨x', h0, by rw [h1]; exact congrArg _ k2, h2.trans k3⟩, ?_⟩
    rintro m ⟨y', y0, y1, y2⟩
    obtain ⟨y, hy, i1, i2, -⟩ := r.offspring' m y' y0
    exact k4 m ⟨y, hy, mul_left_cancel₀ hb.ne' (i1.symm.trans y1), i2.symm.trans y2⟩

/-- **A good node in another unit.** -/
theorem node_shift (G : GoodNode c d J) (R : P230.Good d (gm c d J)) (hD : d'.1.1 = resc l d.1.1) (h1 : d'.1.2 = d.1.2) (h2 : d'.2 = d.2) : GoodNode c d' J := by
  have s : Shifted l d d' := ⟨by rw [hD]; rfl, h1, h2⟩
  have e : gm c d' J = gm c d J := by unfold P231.gm; rw [h1, h2]
  have run := run_of R s
  have H := s.clock G.marks R.fair R.key
  have hb := fac_pos l
  have cut : ∀ n x', rawCut 2 d' (gm c d J) n = some x' → ∃ x, rawCut 2 d (gm c d J) n = some x ∧ x'.disk.1 = resc l x.disk.1 := fun n x' hx => by
    obtain ⟨k1, k2, rfl⟩ := P100.raw_iff.1 hx
    have k1' := (s.cuts _).1 k1
    obtain ⟨-, e2, e3, e4, -⟩ := s.geom (gm c d J)
    refine ⟨P100.recd 2 d (gm c d J) (rationalPoint n), P100.raw_iff.2 ⟨k1', by rw [← e3]; exact k2, rfl⟩, ?_⟩
    show pulledDisk 2 d'.1.1 (componentChart (bornRegion d' (gm c d J) (rationalPoint n))) = resc l (pulledDisk 2 d.1.1 (componentChart (bornRegion d (gm c d J) (rationalPoint n))))
    rw [e3]; exact s.pulled (P100.Cht.conf (k1'.chart G.marks R.fair) k1'.sub)
  have snd : P231.Sound d' (gm c d J) := by
    refine ⟨G.sound.fin, fun n x' hx => ?_, ?_⟩
    · obtain ⟨x, hx, e1⟩ := cut n x' hx
      rw [e1]; exact P229.intr_resc (G.sound.cuts n x hx) l
    · have hp := G.sound.post
      have hm : Measure.QuasiMeasurePreserving (fun t : ℝ => (fac l : ℝ)⁻¹ * t) volume volume := by
        refine ⟨measurable_const_mul _, ?_⟩
        rw [Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hb.ne'))]
        exact Measure.smul_absolutelyContinuous
      filter_upwards [hm.ae hp] with t ht h0 hl
      have e0 : ((fac l : ℝ)⁻¹ * t).toNNReal = (fac l)⁻¹ * t.toNNReal := by
        rw [← NNReal.coe_inv, Real.toNNReal_mul (NNReal.coe_nonneg _), Real.toNNReal_coe]
      have e1 : fac l * ((fac l)⁻¹ * t.toNNReal) = t.toNNReal := mul_inv_cancel_left₀ hb.ne' _
      have k := ht (mul_pos (inv_pos.2 (NNReal.coe_pos.2 hb)) h0) (by
        rw [e0]
        rw [← e1, P230.duration_of H, ENNReal.coe_mul] at hl
        exact (ENNReal.mul_lt_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top).1 hl)
      rw [e0] at k
      rw [← e1, P230.complete_of hb H]
      show P231.Intr (pulledDisk 2 d'.1.1 (componentChart (targetComponent d' (gm c d J) _)))
      rw [(s.geom _).1, s.pulled (P230.target_conf G.marks R.fair _)]
      exact P229.intr_resc k l
  obtain ⟨r, r1, r2⟩ := G.len
  refine ⟨s.marks G.marks, by rw [hD]; exact P229.intr_resc G.intr l, ⟨_, mul_pos (Real.exp_pos l) r1, by rw [hD]; exact length_resc r2 l⟩, by rw [h1, h2]; exact G.scale,
    by rw [h1, h2]; exact G.proper, by show P231.Sound d' (gm c d' J); rw [e]; exact snd, ?_, fun j ch hc => ?_⟩
  · refine matched_scaled hb run (fun n x x' hx hx' => ?_) G.matched
    obtain ⟨y, hy, rfl⟩ := P1991.of_child (d := d) (g := gm c d J) rfl hx
    obtain ⟨y', hy', rfl⟩ := P1991.of_child (d := d') (g := gm c d' J) rfl hx'
    rw [e] at hy'
    obtain ⟨c1, -, c3⟩ := P230.raw_fields hy
    obtain ⟨-, -, c3'⟩ := P230.raw_fields hy'
    show y'.perimeter = _ * y.perimeter
    rw [c3, c3', s.size G.marks R.fair c1, fac_coe]
  · obtain ⟨x, hx, k1, k2, k3, k4⟩ := run.offspring' j ch hc
    have := G.const j x hx
    unfold S44.inheritedConstant S44.cutConst at this ⊢
    rw [k2, k3]
    have hA : (S44.signedExploration c d'.1.2 d'.2 J).revealed ((S44.branchInField d' c J).exploration.geometry.complete ch.time) =
        (S44.signedExploration c d.1.2 d.2 J).revealed ((S44.branchInField d c J).exploration.geometry.complete x.time) := by rw [k1, run.complete, h1, h2]
    refine Eq.trans ?_ this
    split_ifs with hp <;> try rfl
    all_goals
      have key : ∀ A B : S10.Layer, A = B → A.label (S10.cellIndexAt dWin A (ch.chart 0)) = B.label (S10.cellIndexAt dWin B (x.chart 0)) := by
        rintro A _ rfl; rw [k4]
      exact key _ _ hA

end CriticalFK.P2055
#print axioms CriticalFK.P2055.node_shift
#print axioms CriticalFK.P2055.disk_resc
#print axioms CriticalFK.P2055.run_good
