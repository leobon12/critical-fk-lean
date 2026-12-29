import CriticalFK.P1943Kids
import CriticalFK.P980Samples
import CriticalFK.P474RandomFork

/-! P1943: **`P1854.Gap4`**: at all addresses of both sides step, rays and forks are good. Here the almost sure facts for the fork are put together. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854 S07 S05
open S44 (levelLaw)
open P650 (dsk fld cht pc path law Smp Inp inpLaw)

theorem unif_eq : unif = P475.un := by
  show volume.restrict (Ico (0 : ℝ) 1) = volume.restrict (Ioo 0 1)
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm

/-- Disk and field, and two targets. -/
abbrev twoLaw : Measure ((S05.D × Fld dWin) × (ℝ × ℝ)) := ((S05.K 2 1).prod (levelLaw 0)).prod (P475.un.prod P475.un)

theorem twoLaw_pres : MeasurePreserving (fun x : Smp × ℝ => (((x.1.1.1,x.1.1.2.2),(x.1.1.2.1,x.2)) : (S05.D × Fld dWin) × (ℝ × ℝ))) (law.prod P475.un) twoLaw := by
  have a1 := (P650.pres_inp).prod (MeasurePreserving.id P475.un)
  have b1 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := P475.un) (ν := levelLaw 0))
  have b2 := (measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) P475.un).symm.comp b1
  have b3 := b2.prod (MeasurePreserving.id P475.un)
  have b4 := measurePreserving_prodAssoc ((S05.K 2 1).prod (levelLaw 0)) P475.un P475.un
  exact b4.comp (b3.comp a1)

theorem targets_ae : ∀ᵐ q ∂P475.un.prod P475.un, (q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2 ∈ Ioo (0 : ℝ) 1) ∧ q.1 ≠ q.2 := by
  refine ((Measure.quasiMeasurePreserving_fst.ae P475.un_ae).and (Measure.quasiMeasurePreserving_snd.ae P475.un_ae)).and ?_
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2 (Eventually.of_forall fun x => ?_)
  exact (ae_restrict_of_ae (Measure.ae_ne volume x)).mono fun y hy => hy.symm

theorem parent_of {d : S05.D} (h1 : P475.OK d) (h2 : S04.CircleLength (d.1.2.2 : Measure ℂ) 1) {l : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) :
    P228.Parent (freshMarked d l) (l,1 - l) := by
  refine ⟨hl.1, sub_pos.2 hl.2, ?_, h1.rootOK.root, ?_⟩
  · show S04.CircleLength (d.1.2.2 : Measure ℂ) (l + (1 - l))
    rwa [add_sub_cancel]
  · show S04.boundaryLabel (d.1.2.2 : Measure ℂ) d.2 l = S04.boundaryLabel (d.1.2.2 : Measure ℂ) d.2 (l / (l + (1 - l)))
    rw [add_sub_cancel, div_one]

theorem targets_ne {d : S05.D} (h1 : P475.OK d) (h2 : S04.CircleLength (d.1.2.2 : Measure ℂ) 1) {l p : ℝ} (hl : l ∈ Ioo (0 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1)
    (h : l ≠ p) : (freshMarked d l).2 ≠ (freshMarked d p).2 := by
  have k : ∀ a, 0 < height l p a → height l p a < coordinate a (l,1 - l) → (freshMarked d l).2 ≠ (freshMarked d p).2 := fun a a1 a2 => by
    have := P980.redirect_ne_target (parent_of h1 h2 hl) a1 a2
    rwa [side_height] at this
  rcases lt_or_gt_of_ne h with h' | h'
  · exact k .right (by simp only [height]; linarith) (by simp only [height, coordinate]; linarith [hp.2])
  · exact k .left (by simp only [height]; linarith) (by simp only [height, coordinate]; linarith [hp.1])

theorem disks_ok : ∀ᵐ d ∂S05.K 2 1, P475.OK d ∧ S04.CircleLength (d.1.2.2 : Measure ℂ) 1 :=
  (P475.ae_OK one_pos).and (P650.ae_diskOK.mono fun _ h => h.len)

/-- The cut which separates two targets. -/
theorem fork_ae' (hF : S44.Q13_fork) : ∀ᵐ x ∂twoLaw,
    P474.ForkAtMarks 0 (x.1.1.2,(freshMarked x.1.1 x.2.1).2,(freshMarked x.1.1 x.2.2).2) x.1.2 := by
  have ma : Measurable fun ω : S05.D × (ℝ × ℝ) => (ω.1.2,(freshMarked ω.1 ω.2.1).2,(freshMarked ω.1 ω.2.2).2) :=
    measurable_fst.snd.prodMk (((P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.fst)).snd).prodMk
      (P229.measurable_fresh.comp (measurable_fst.prodMk measurable_snd.snd)).snd)
  have hg := (Measure.quasiMeasurePreserving_fst (μ := S05.K 2 1) (ν := P475.un.prod P475.un)).ae disks_ok
  have ht := (Measure.quasiMeasurePreserving_snd (μ := S05.K 2 1) (ν := P475.un.prod P475.un)).ae targets_ae
  have h := P474.fork_on_random_marks hF ((S05.K 2 1).prod (P475.un.prod P475.un)) 0 ma (by
    filter_upwards [hg, ht] with ω a b
    exact ⟨P475.ok_marks a.1 b.1.1, P475.ok_marks a.1 b.1.2⟩)
  have h' : ∀ᵐ w ∂((S05.K 2 1).prod (P475.un.prod P475.un)).prod (levelLaw 0),
      P474.ForkAtMarks 0 (w.1.1.2,(freshMarked w.1.1 w.1.2.1).2,(freshMarked w.1.1 w.1.2.2).2) w.2 := by
    filter_upwards [h, Measure.quasiMeasurePreserving_fst.ae (hg.and ht)] with w a b
    exact a (targets_ne b.1.1 b.1.2 b.2.1.1 b.2.1.2 b.2.2)
  have a1 := measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) (P475.un.prod P475.un)
  have a2 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := levelLaw 0) (ν := P475.un.prod P475.un))
  have a3 := (measurePreserving_prodAssoc (S05.K 2 1) (P475.un.prod P475.un) (levelLaw 0)).symm
  exact (a3.comp (a2.comp a1)).quasiMeasurePreserving.ae h'

/-- Two targets in one disk. -/
theorem compat_ae (hL : S44.R_lists) : ∀ᵐ x ∂twoLaw,
    CompatibleBranches (S44.branchInField (freshMarked x.1.1 x.2.1) 0 x.1.2) (S44.branchInField (freshMarked x.1.1 x.2.2) 0 x.1.2) := by
  set f : ℝ × ℝ → ℕ → ℝ := fun q n => if n = 0 then q.1 else q.2 with hf
  have mf : Measurable f := Measurable.of_eval fun n => by
    by_cases h : n = 0
    · simp only [hf, h, ite_true]; exact measurable_fst
    · simp only [hf, h, ite_false]; exact measurable_snd
  have e1 : MeasurePreserving f (P475.un.prod P475.un) ((P475.un.prod P475.un).map f) := ⟨mf,rfl⟩
  have i1 : IsProbabilityMeasure ((P475.un.prod P475.un).map f) := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  have hz : ((1 * (1/2) : ℝ),1 * (1 - 1/2 : ℝ)) ∈ F04.positiveQuadrant := ⟨by norm_num, by norm_num⟩
  have h := hL _ hz 0 _ i1 (ae_all_iff.2 fun n => (ae_map_iff mf.aemeasurable
    (show MeasurableSet {u : ℕ → ℝ | 0 < u n ∧ u n < 1} from (measurable_pi_apply n) measurableSet_Ioo)).2 (targets_ae.mono fun q hq => by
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
  exact (e3.quasiMeasurePreserving.ae h).mono fun x hx => (hx 0 1).1

/-- One target. -/
theorem aim_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h10 : S44.P5_3_mixed)
    (hJ : S44.R_jumpNodes) : ∀ᵐ x ∂inpLaw, Aim (freshMarked x.1 x.2.1) x.2.2 := by
  have k1 : ∀ᵐ w ∂law, Node (freshMarked w.1.1 w.1.2.1) w.1.2.2 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (twoLaw_pres.quasiMeasurePreserving.ae (pair_ae hJ 0))] with w hw
    obtain ⟨q, hq⟩ := hw.exists
    exact hq.1
  filter_upwards [Measure.ae_ae_of_ae_prod ((k1.and (timed_ae h1 h2 h3 h4 h5 h10)).and (P650.ae_mix h5))] with x hx
  obtain ⟨e, he⟩ := hx.exists
  exact { toNode := he.1.1, timed := he.1.2, clock := he.2.2.2.2 }

theorem redrawn_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h4 : S44.Q17_return) (h6 : S44.CritMap_exists) (r : P650.Roots) :
    ∀ᵐ w ∂law, ∀ n c, pc w n = some c → Redrawn w n c := by
  have hR := P650.ae_always (P475.always_reg P201.U6_1a_new P460.Q13_trunk_of h6 h2 P463.Q13_transport_of
    (P460.Q13_loops_of P201.U6_1a_new) h1 h4)
  have hD : ∀ᵐ w ∂law, ∀ n, P475.OK (dsk w n) := by
    have := P650.split_prob r
    refine ae_all_iff.2 fun n => ?_
    have aX : AEMeasurable (fun w => (path w, dsk w)) law := r.1.prodMk (AEMeasurable.of_eval (P650.dsk_meas r))
    have q : ∀ᵐ x ∂law.map (fun w => (path w, dsk w)), P475.OK (x.2 n) := by
      rw [P650.disks_of r]
      exact ((measurePreserving_eval_infinitePi (fun _ : ℕ => S05.K 2 1) n).comp measurePreserving_snd).quasiMeasurePreserving.ae
        (P475.ae_OK one_pos)
    exact ae_of_ae_map aX q
  filter_upwards [hR, hD, P650.class_ae r] with w a d e n c h
  obtain ⟨m, hm⟩ := P1718.pc_kid h
  exact ⟨P1718.piece_of a hm, d n, (e n).1, (e n).2⟩

/-- **`ForkAE`.** -/
theorem fork_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h6 : S44.CritMap_exists)
    (h10 : S44.P5_3_mixed) (h12 : S09.LabelInput_critical) (h13 : S44.Q16_source) (hJ : S44.R_jumpNodes) (hF : S44.Q13_fork) (hL : S44.R_lists) :
    ForkAE := by
  have r : P650.Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  have f : P650.FitsAE := P1718.Gap2_of h6 h2 h1 h4 r
  have m : P650.ChartsMeas := P1719.Gap3_of r f
  have a : P650.FreshAll := P1720.Gap4_of h3 h6 r f m
  have hA := aim_ae h1 h2 h3 h4 h5 h10 hJ
  have q := twoLaw_pres.quasiMeasurePreserving
  rw [← unif_eq] at q
  have k1 : ∀ᵐ w ∂law, Aim (freshMarked w.1.1 w.1.2.1) w.1.2.2 := P650.pres_inp.quasiMeasurePreserving.ae hA
  have k2 := redirect_pres.quasiMeasurePreserving.ae hA
  have k3 := P650.explored_ae h1 h10 h12 h13 r.1
  have one := (k1.and k3).and (((P650.disk_ae disks_ok).and P650.frac_ae).and (redrawn_ae h1 h2 h4 h6 r))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae one, k2, q.ae (fork_ae' hF), q.ae (compat_ae hL),
    again_ae (unit_timed h1 h2 h3 h4 h5 h10) hJ r m a] with x b c d e g
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5⟩ := b
  exact forkFacts_of ⟨{ toAim := b1, parent := parent_of b3.1 b3.2 b4, labels := b2.labels, jumps := b2.jumps, start := b2.start }, c, d, e, b5, g⟩

end CriticalFK.P1943

/-- **Nodes: what holds at all addresses.** -/
theorem CriticalFK.P1943.Gap4_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.TourUnique) (h3 : CriticalFK.S44.Q13_fresh)
    (h4 : CriticalFK.S44.Q17_return) (h5 : CriticalFK.S44.Q17_clock) (h6 : CriticalFK.S44.CritMap_exists) (h7 : CriticalFK.S44.Q13_dense)
    (h8 : CriticalFK.S44.R_coupling) (h9 : CriticalFK.S44.R_marked) (h10 : CriticalFK.S44.P5_3_mixed) (h11 : CriticalFK.S44.Q13_grid)
    (h12 : CriticalFK.S09.LabelInput_critical) (h13 : CriticalFK.S44.Q16_source) (h14 : CriticalFK.S44.R_jumpNodes)
    (h15 : CriticalFK.S44.Q13_fork) (h16 : CriticalFK.S44.R_lists) : CriticalFK.P1854.Gap4 :=
  CriticalFK.P1943.nodes_of (CriticalFK.P1943.step_ae h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    (CriticalFK.P1943.ray_ae h1 h2 h3 h4 h5 h10 h14) (CriticalFK.P1943.fork_ae h1 h2 h3 h4 h5 h6 h10 h12 h13 h14 h15 h16)
#print axioms CriticalFK.P1943.Gap4_of
