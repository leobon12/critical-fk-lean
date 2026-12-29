import CriticalFK.P1975Defs
import CriticalFK.P1943
import CriticalFK.P474ListChildren

/-! P1975: **two targets in one disk**: almost surely `Agree` (the branches have the same increments and pieces before they separate) and the branch to the
first target jumps over the second one (`Met`). Compare `P1943.forkFacts_of` and `P1943.fork_ae`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open P1854 S07 S05 P933 P980
open S44 (levelLaw)
open S48 (Rim)
open P1943 (height twoLaw ForkIn Cross)

/-- `P474.list_children_closed` for two targets. -/
def Closed (d : S05.D) (h : Fld dWin) (u v : ℝ) : Prop := ∀ H : ℝ≥0, (H : ℝ≥0∞) < (ray d h u).exploration.lifetime →
  Unseparated (ray d h u) (ray d h v).parent.target H → ∀ n ch, (ray d h u).exploration.offspring n = some ch → ch.time ≤ H →
    ∃ ch', (ray d h v).exploration.offspring n = some ch' ∧ ch'.time = ch.time ∧ ch'.chart = ch.chart ∧ ch'.disk = ch.disk ∧
      ch'.root = ch.root ∧ ch'.perimeter = ch.perimeter ∧ ch'.positive = ch.positive

theorem closed_ae (ht : S44.Q13_target) (h1 : S44.P5_3) (h10 : S44.P5_3_mixed) : ∀ᵐ x ∂twoLaw, Closed x.1.1 x.1.2 x.2.1 x.2.2 := by
  set f : ℝ × ℝ → ℕ → ℝ := fun q n => if n = 0 then q.1 else q.2 with hf
  have mf : Measurable f := Measurable.of_eval fun n => by
    by_cases h : n = 0
    · simp only [hf, h, ite_true]; exact measurable_fst
    · simp only [hf, h, ite_false]; exact measurable_snd
  have e1 : MeasurePreserving f (P475.un.prod P475.un) ((P475.un.prod P475.un).map f) := ⟨mf,rfl⟩
  have i1 : IsProbabilityMeasure ((P475.un.prod P475.un).map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  have hz : ((1 * (1/2) : ℝ),1 * (1 - 1/2 : ℝ)) ∈ F04.positiveQuadrant := ⟨by norm_num, by norm_num⟩
  have h := P474.list_children_closed ht P463.Q13_transport_of h1 h10 hz 0 _ (ae_all_iff.2 fun n => (ae_map_iff mf.aemeasurable
    (show MeasurableSet {u : ℕ → ℝ | u n ∈ Ioo (0 : ℝ) 1} from (measurable_pi_apply n) measurableSet_Ioo)).2 (P1943.targets_ae.mono fun q hq => by
    by_cases h : n = 0
    · simp only [hf, h, ite_true]; exact hq.1.1
    · simp only [hf, h, ite_false]; exact hq.1.2))
  have eJ : S05.J 2 ((1 * (1/2) : ℝ),1 * (1 - 1/2 : ℝ)) = (S05.K 2 1).map fun d => freshMarked d (1/2) :=
    P474.prescribed_split one_pos (1/2)
  have mg : Measurable fun d : S05.D => freshMarked d (1/2) := P229.measurable_fresh.comp (measurable_id.prodMk measurable_const)
  have e2 : MeasurePreserving (fun d : S05.D => freshMarked d (1/2)) (S05.K 2 1) (S05.J 2 ((1 * (1/2) : ℝ),1 * (1 - 1/2 : ℝ))) := ⟨mg,eJ.symm⟩
  have i2 : IsProbabilityMeasure (S05.J 2 ((1 * (1/2) : ℝ),1 * (1 - 1/2 : ℝ))) := by
    rw [eJ]; exact (Measure.isProbabilityMeasure_map_iff mg.aemeasurable).2 inferInstance
  have e3 := (e1.prod (e2.prod (MeasurePreserving.id (levelLaw 0)))).comp
    (Measure.measurePreserving_swap (μ := (S05.K 2 1).prod (levelLaw 0)) (ν := P475.un.prod P475.un))
  exact (e3.quasiMeasurePreserving.ae h).mono fun x hx => hx 0 1

/-- The window of the rim, from the heights. -/
theorem pass_window {v : CornerPath} {l p : ℝ} (hl : sidePath v .left 0 = l) (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ≥0} {a : S07.Side}
    (h1 : sidePath v a t < height l p a) (h2 : height l p a < S48.lowest v a t) :
    ((Rim.whole []).pass v t a [0]).birth = [] ∧ p ∈ Ioo ((Rim.whole []).pass v t a [0]).lo ((Rim.whole []).pass v t a [0]).hi := by
  have bw : ∀ q, (Rim.whole []).back q = q := fun q => by simp [Rim.back, Rim.whole]
  have hw : p ∈ Ioo (P1946.wLo (Rim.whole []) v (t,a)) (P1946.wHi (Rim.whole []) v (t,a)) := by
    unfold P1946.wLo P1946.wHi
    rw [bw, bw, hl]
    cases a <;> dsimp only [height, Rim.whole] at h1 h2 ⊢
    · exact ⟨max_lt hp.1 (by linarith), lt_min hp.2 (by linarith)⟩
    · exact ⟨max_lt hp.1 (by linarith), lt_min hp.2 (by linarith)⟩
  rcases P1946.pass_cases (Rim.whole []) v (t,a) [0] with ⟨-, Q⟩ | ⟨h, -⟩
  · exact ⟨Q.birth, by rw [Q.lo, Q.hi]; exact hw⟩
  · exact absurd (hw.1.trans hw.2) h

/-- **The crossing of `P1943.forkFacts_of`.** -/
theorem cross_of {w : P650.Smp} {p : ℝ} (H : ForkIn w p) (hp : p ∈ Ioo (0 : ℝ) 1) {t : ℝ≥0} {a : S07.Side} (hj : IsJump (P650.path w) (t,a))
    (h1 : sidePath (P650.path w) a t < height w.1.2.1 p a) (h2 : height w.1.2.1 p a < S48.lowest (P650.path w) a t) :
    Cross (w.1.2.1,1 - w.1.2.1) a (height w.1.2.1 p a) (P1943.inp w) t := by
  have hreg : CornerRegular (P650.path w) := H.base.timed.1
  have h0 : ∀ a s, 0 ≤ sidePath (P650.path w) a s := P1943.side_nonneg hreg
  have hl : sidePath (P650.path w) .left 0 = w.1.2.1 := congrArg Prod.fst H.base.start
  have hn : sideJump (P650.path w) a t < 0 := by
    have := P1943.lowest_left h0 a hj.1
    unfold sideJump; linarith
  obtain ⟨n, hnj⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 hj
  obtain ⟨hb, hp'⟩ := pass_window hl hp h1 h2
  obtain ⟨p1, p2, p3, p4, p5⟩ := P1943.rim_cross h0 hl hj hn hb hp'
  have hred : redirectDisk (w.1.2.1,1 - w.1.2.1) a (height w.1.2.1 p a) (P1943.inp w) = freshMarked w.1.1 p := by
    show freshMarked w.1.1 _ = _
    rw [P1943.side_height]
  have hq := P1943.cut_pos p4.2.1 p4.2.2.1
  obtain ⟨n', ⟨c, a1, a2, a3⟩, -⟩ := H.base.good.matched.2 _ hj
  have hc := P474.jumpComponent_of_offspring H.base.good.matched a1 a3
  rw [show c.time = t from a2] at hc
  have hpc : P650.pc w n = some c := by unfold P650.pc; rw [hnj]; exact hc
  obtain ⟨b, b1, -, b3, b4⟩ := H.base.good.matched.1 _ _ a1
  obtain rfl : b = a := P230.toBool_inj (b1.trans a3)
  rw [show c.time = t from a2] at b3 b4
  have hneg : S44.cutConst 0 c = 0 := by
    unfold S44.cutConst
    rw [ite_eq_right fun h => absurd (b4.1 h) (not_lt.2 hn.le)]
  have hA := H.again n _ c hnj hpc hn hb (by rw [p5]; exact hq)
  have hR := H.redrawn n c hpc
  have hchild : ∀ ch, jumpComponent (S44.branchInField (P1943.inp w).1 0 (P1943.inp w).2) t b = some ch → ch = c := fun ch h => Option.some.inj (h.symm.trans hc)
  have hd : childDisk 0 b (height w.1.2.1 p b) (P1943.inp w) t c = freshMarked c.disk (((Rim.whole []).pass (P650.path w) t b [0]).own p) := by
    show freshMarked c.disk _ = _
    rw [p5]; rfl
  refine ⟨H.base, by rw [hred]; exact H.aim, p2, p3, by rw [hred]; exact H.fork, by rw [hred]; exact H.compat, p4, fun ch h => ?_⟩
  rw [hchild ch h, hd]
  exact ⟨hA.child, P1943.live_redrawn hR hpc hneg hA⟩

/-- **The two branches before the separation.** -/
theorem agree_of {w : P650.Smp} {p : ℝ} (H : ForkIn w p) (hp : p ∈ Ioo (0 : ℝ) 1) (hC : Closed w.1.1 w.1.2.2 w.1.2.1 p) : Agree w.1.1 w.1.2.2 w.1.2.1 p := by
  intro a t hj h1 h2
  have C := cross_of H hp hj h1 h2
  obtain ⟨D⟩ := P1943.forkData_of C
  have hred : redirectDisk (w.1.2.1,1 - w.1.2.1) a (height w.1.2.1 p a) (P1943.inp w) = freshMarked w.1.1 p := by
    show freshMarked w.1.1 _ = _
    rw [P1943.side_height]
  have hred' : redirected (w.1.2.1,1 - w.1.2.1) 0 a (height w.1.2.1 p a) (P1943.inp w) = branchPath (ray w.1.1 w.1.2.2 p) := by
    show branchPath (S44.branchInField (freshMarked w.1.1 _) 0 _) = _
    rw [P1943.side_height]; rfl
  have P := P1943.prefix_of C D
  rw [hred'] at P
  have inc : ∀ s < t, ∀ b, sidePath (branchPath (ray w.1.1 w.1.2.2 p)) b s - sidePath (branchPath (ray w.1.1 w.1.2.2 p)) b 0 =
      sidePath (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) b s - sidePath (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) b 0 := fun s hs b => by
    have := congrArg (coordinate b) (P s hs)
    cases b
    · exact this
    · exact this
  refine ⟨inc, fun s hs b c hJ hc => ?_⟩
  have hsL : (s : ℝ≥0∞) < (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)).1 := (ENNReal.coe_lt_coe.2 hs).trans hj.2.1
  -- the jump of the first branch
  have hJ' : IsJump (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) (s,b) := by
    refine ⟨hJ.1, hsL, ?_⟩
    have hlt := P1946.lt_bot hJ.1
    have l1 := P1946.left_tendsto (branchPath (ray w.1.1 w.1.2.2 p)) b s
    have l2 := P1946.left_tendsto (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) b s
    have e : sideLeft (branchPath (ray w.1.1 w.1.2.2 p)) b s = sideLeft (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) b s +
        (sidePath (branchPath (ray w.1.1 w.1.2.2 p)) b 0 - sidePath (branchPath (ray w.1.1 w.1.2.2 w.1.2.1)) b 0) := by
      refine tendsto_nhds_unique l1 ((l2.add_const _).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with q hq
      linarith [inc q ((show q < s from hq).trans hs) b]
    have h3 := hJ.2.2
    unfold sideJump at h3 ⊢
    intro h4
    refine h3 ?_
    dsimp only at h4 ⊢
    rw [e]; linarith [inc s hs b]
  have hb := H.base.good
  have hcl := P471.clock_continuous hb.matched H.base.clock H.base.late
  have hU := P982.fork_unseparated D hb.marks hb.sound.fin.fair C.aim.good.marks C.aim.good.sound.fin.fair.1 C.cross hcl hs
  rw [hred] at hU
  obtain ⟨n, ⟨x, a1, a2, a3⟩, -⟩ := hb.matched.2 _ hJ'
  have hx : jumpComponent (ray w.1.1 w.1.2.2 w.1.2.1) s b = some x := by
    have := P474.jumpComponent_of_offspring hb.matched a1 a3
    rwa [show x.time = s from a2] at this
  obtain ⟨y, b1, b2, b3, -, -, -, b4⟩ := hC s hsL hU n x a1 a2.le
  obtain ⟨b', c1, c2, -⟩ := H.aim.good.matched.1 n y b1
  rw [b2, show x.time = s from a2] at c2
  have hbb : b' = b := by
    have h7 := H.aim.timed.1.2.2.2.2.2.2 s
    have h8 := hJ.2.2
    have h9 := c2.2.2
    cases b' <;> cases b
    · rfl
    · exact (h7.elim (fun h => h9 h) fun h => h8 h).elim
    · exact (h7.elim (fun h => h8 h) fun h => h9 h).elim
    · rfl
  subst hbb
  have hy := P474.jumpComponent_of_offspring H.aim.good.matched b1 c1.symm
  rw [b2, show x.time = s from a2] at hy
  obtain rfl : y = c := Option.some.inj (hy.symm.trans hc)
  exact ⟨x, hx, b3.symm, b4.symm, hJ'⟩

/-! ### Almost surely -/

section
variable (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
  (h10 : S44.P5_3_mixed) (h12 : S09.LabelInput_critical) (h13 : S44.Q16_source) (hJ : S44.R_jumpNodes) (hF : S44.Q13_fork) (hL : S44.R_lists)
include h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ hF hL

/-- The list of good properties of `P1943.fork_ae`. -/
theorem forkIn_ae : ∀ᵐ x ∂P650.law.prod unif, ForkIn x.1 x.2 := by
  have r : P650.Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  have f : P650.FitsAE := P1718.Gap2_of h6 h2 h1 h4 r
  have m : P650.ChartsMeas := P1719.Gap3_of r f
  have a : P650.FreshAll := P1720.Gap4_of h3 h6 r f m
  have hA := P1943.aim_ae h1 h2 h3 h4 h5 h10 hJ
  have q := P1943.twoLaw_pres.quasiMeasurePreserving
  rw [← P1943.unif_eq] at q
  have k1 : ∀ᵐ w ∂P650.law, P1943.Aim (freshMarked w.1.1 w.1.2.1) w.1.2.2 := P650.pres_inp.quasiMeasurePreserving.ae hA
  have k2 := P1943.redirect_pres.quasiMeasurePreserving.ae hA
  have k3 := P650.explored_ae h1 h10 h12 h13 r.1
  have one := (k1.and k3).and (((P650.disk_ae P1943.disks_ok).and P650.frac_ae).and (P1943.redrawn_ae h1 h2 h4 h6 r))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae one, k2, q.ae (P1943.fork_ae' hF), q.ae (P1943.compat_ae hL),
    P1943.again_ae (P1943.unit_timed h1 h2 h3 h4 h5 h10) hJ r m a] with x b c d e g
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := b
  exact ⟨{ toAim := b1, parent := P1943.parent_of b3.1 b3.2 b4, labels := b2.labels, jumps := b2.jumps, start := b2.start }, c, d, e, b5, g⟩

/-- `Agree` for a disk and two targets. -/
theorem agree_ae (ht : S44.Q13_target) : ∀ᵐ x ∂P650.law.prod unif, Agree x.1.1.1 x.1.1.2.2 x.1.1.2.1 x.2 := by
  have q := P1943.twoLaw_pres.quasiMeasurePreserving
  rw [← P1943.unif_eq] at q
  filter_upwards [forkIn_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 hJ hF hL, q.ae (closed_ae ht h1 h10),
    Measure.quasiMeasurePreserving_snd.ae P1943.unit_ae] with x a b c
  exact agree_of a c b
end

/-- **The branch jumps over the second target.** -/
theorem met_of {w : P650.Smp} {p : ℝ} (H : ForkIn w p) (hp : p ∈ Ioo (0 : ℝ) 1) (hne : w.1.2.1 ≠ p) (hS : Cutting w.1.1 w.1.2.2 w.1.2.1)
    (hs : ∀ n j, jumpEnumeration (P650.path w) n = some j → (∀ a t, 0 ≤ sidePath (P650.path w) a t) →
      height (sidePath (P650.path w) .left 0) p j.2 ≠ S48.lowest (P650.path w) j.2 j.1) : Met w p := by
  have hl : sidePath (P650.path w) .left 0 = w.1.2.1 := congrArg Prod.fst H.base.start
  have h0 := P1943.side_nonneg (v := P650.path w) H.base.timed.1
  obtain ⟨a, ha⟩ : ∃ a, height w.1.2.1 p a ∈ Ioo 0 (coordinate a (w.1.2.1,1 - w.1.2.1)) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨.right, by simp only [height]; linarith, by simp only [height, coordinate]; linarith [hp.2]⟩
    · exact ⟨.left, by simp only [height]; linarith, by simp only [height, coordinate]; linarith [hp.1]⟩
  have e : (parentComponent (freshMarked w.1.1 w.1.2.1)).point (toBool a) (height w.1.2.1 p a) = (freshMarked w.1.1 p).2 := by
    have := parent_point_label (w := P1943.inp w) H.base.parent a (height w.1.2.1 p a)
    refine this.trans ?_
    show (freshMarked w.1.1 _).2 = _
    rw [P1943.side_height]
  obtain ⟨t, t1, t2, t3⟩ := cross_of_fork hS ha (by rw [e]; exact H.fork)
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 (P650.path w)).1 (t,a)).1 t1
  have h4 := hs n _ hn h0
  rw [hl] at h4
  exact ⟨(t,a), t1, t2, lt_of_le_of_ne t3 h4⟩

end CriticalFK.P1975
