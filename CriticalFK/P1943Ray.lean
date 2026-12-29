import CriticalFK.P1943Step
import CriticalFK.P1853Node
import CriticalFK.P1853Disk
import CriticalFK.P229Callers

/-! P1943: a disk scaled to a random length, with a target: the exploration is good, and it is the one of the disk of length 1 in other units (`RayFacts`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1943
open P1854
open S44 (levelLaw)
open S07 (freshMarked branchPath MatchedJumps jumpComponent)
open P231 (GoodNode)

/-! ### Scaling -/

theorem lenProb_scale {s : ℝ} (hs : 0 < s) (d : S04.DiskState) :
    S04.lengthProbability ((S08.scaleDisk (s ^ 2) d).2.2 : Measure ℂ) = S04.lengthProbability (d.2.2 : Measure ℂ) := by
  rw [P494.scaleDisk_eq (pow_pos hs 2)]
  show S04.lengthProbability (((Real.sqrt (s ^ 2)).toNNReal • d.2.2 : FiniteMeasure ℂ) : Measure ℂ) = _
  rw [FiniteMeasure.toMeasure_smul]
  have h : 0 < (Real.sqrt (s ^ 2)).toNNReal := Real.toNNReal_pos.2 (Real.sqrt_pos.2 (pow_pos hs 2))
  exact P104.lenProb_smul (c := ((Real.sqrt (s ^ 2)).toNNReal : ℝ≥0∞)) (by exact_mod_cast h.ne') ENNReal.coe_ne_top _

theorem scaled_meas : Measurable fun x : S05.D × ℝ => scaled x.2 x.1 :=
  (P494.measurable_scaleDisk.comp ((measurable_snd.pow_const 2).prodMk measurable_fst.fst)).prodMk measurable_fst.snd

/-- The rooted disk of length s is the rooted disk of length 1, scaled. -/
theorem K_scaled {s : ℝ} (hs : 0 < s) : S05.K 2 s = (S05.K 2 1).map (scaled s) := by
  have m : Measurable (scaled s) := scaled_meas.comp measurable_prodMk_right
  ext S hS
  rw [Measure.map_apply m hS]
  show S04.sampledRootLaw 2 s S = S04.sampledRootLaw 2 1 (scaled s ⁻¹' S)
  rw [P91.sampled_eq, P91.sampled_eq, P91.graph_apply _ hS, P91.graph_apply _ (m hS), P494.disk_scale hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hS) (P494.measurable_scaleAt _)]
  refine lintegral_congr fun d => ?_
  show S04.lengthProbability ((S08.scaleDisk (s ^ 2) d).2.2 : Measure ℂ) _ = S04.lengthProbability (d.2.2 : Measure ℂ) _
  rw [lenProb_scale hs]; rfl

/-- Positive lengths. -/
def posi (r : ℝ) : ℝ := if 0 < r then r else 1
theorem posi_pos (r : ℝ) : 0 < posi r := by unfold posi; split_ifs with h; exacts [h, one_pos]
theorem posi_meas : Measurable posi := Measurable.ite measurableSet_Ioi measurable_id measurable_const

theorem scaled_law (κ : Measure ℝ) [IsProbabilityMeasure κ] :
    ((S05.K 2 1).prod κ).map (fun x => scaled (posi x.2) x.1) = (κ.map posi).bind (S05.K 2) := by
  have m : Measurable fun x : S05.D × ℝ => scaled (posi x.2) x.1 := scaled_meas.comp (measurable_fst.prodMk (posi_meas.comp measurable_snd))
  have mk : Measurable (S05.K 2) := P475.meas_K
  ext S hS
  rw [Measure.map_apply m hS, Measure.prod_apply_symm (m hS), Measure.bind_apply hS mk.aemeasurable, lintegral_map (f := fun a => S05.K 2 a S) (Measure.measurable_coe hS |>.comp mk) posi_meas]
  refine lintegral_congr fun r => ?_
  have mr : Measurable (scaled (posi r)) := scaled_meas.comp measurable_prodMk_right
  rw [K_scaled (posi_pos r), Measure.map_apply mr hS]
  rfl

/-! ### One event for the scaled disk -/

theorem tour_unique : S44.TourUnique :=
  P462.TourUnique_of P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new)
    (P461.Q13_slow_of P460.Q13_trunk_of (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new))

theorem tree_fine (hJ : S44.R_jumpNodes) {ρ : Measure ℝ} (hρ : P231.LengthLaw ρ) (c : ℝ) : ∀ᵐ w ∂P231.treeMix ρ c, P231.TreeFine c w :=
  P231.ae_nodes hJ P158.l44 P192.intrinsic_version_closed P201.U6_1a_new P460.Q13_trunk_of P1721.crit_map tour_unique P463.Q13_transport_of hρ c

/-- Root of the tree of nodes. -/
theorem root_good (hJ : S44.R_jumpNodes) {ρ : Measure ℝ} (hρ : P231.LengthLaw ρ) :
    ∀ᵐ x ∂((ρ.bind (S05.K 2)).prod (levelLaw 0)).prod P475.un, GoodNode 0 (freshMarked x.1.1 x.2) x.1.2 := by
  have h := tree_fine hJ hρ 0
  have i1 : IsProbabilityMeasure S07.freshTreeUniforms := P157.tree_prob
  have i2 : IsProbabilityMeasure (ρ.bind (S05.K 2)) := P231.rootLaw_prob P158.l44 hρ
  set μ := (ρ.bind (S05.K 2)).prod (levelLaw 0) with hμ
  have m : Measurable fun q : ℝ × (S07.Node → ℝ) => Function.update q.2 ([] : S07.Node) q.1 := by
    refine Measurable.of_eval fun a => ?_
    by_cases ha : a = []
    · subst ha; simpa using measurable_fst
    · simp only [Function.update_of_ne ha]; exact (measurable_pi_apply a).comp measurable_snd
  have e : MeasurePreserving (fun q : ℝ × (S07.Node → ℝ) => Function.update q.2 ([] : S07.Node) q.1) (P475.un.prod S07.freshTreeUniforms)
      S07.freshTreeUniforms := ⟨m, P231.fresh_update.symm⟩
  have h' : ∀ᵐ w ∂μ.prod S07.freshTreeUniforms, P231.TreeFine 0 w := h
  have h1 := ((MeasurePreserving.id μ).prod e).quasiMeasurePreserving.ae h'
  have h2 := (measurePreserving_prodAssoc μ P475.un S07.freshTreeUniforms).quasiMeasurePreserving.ae h1
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with x hx
  obtain ⟨u, hu⟩ := hx.exists
  have g : GoodNode 0 (freshMarked x.1.1 (Function.update u ([] : S07.Node) x.2 [])) x.1.2 := hu.2 [] _ rfl
  rwa [Function.update_self] at g

/-- Input and length, in the order of the tree of nodes. -/
theorem reorder (κ : Measure ℝ) [IsProbabilityMeasure κ] : MeasurePreserving
    (fun x : P650.Inp × ℝ => ((scaled (posi x.2) x.1.1,x.1.2.2),x.1.2.1)) (P650.inpLaw.prod κ)
    ((((κ.map posi).bind (S05.K 2)).prod (levelLaw 0)).prod P475.un) := by
  have a1 := measurePreserving_prodAssoc (S05.K 2 1) (P475.un.prod (levelLaw 0)) κ
  have a2 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := P475.un.prod (levelLaw 0)) (ν := κ))
  have a3 := (measurePreserving_prodAssoc (S05.K 2 1) κ (P475.un.prod (levelLaw 0))).symm
  have m : Measurable fun x : S05.D × ℝ => scaled (posi x.2) x.1 := scaled_meas.comp (measurable_fst.prodMk (posi_meas.comp measurable_snd))
  have a4 : MeasurePreserving (fun x : S05.D × ℝ => scaled (posi x.2) x.1) ((S05.K 2 1).prod κ) ((κ.map posi).bind (S05.K 2)) := ⟨m, scaled_law κ⟩
  have i2 : IsProbabilityMeasure ((κ.map posi).bind (S05.K 2)) := by
    rw [← a4.map_eq]; exact (Measure.isProbabilityMeasure_map_iff m.aemeasurable).2 inferInstance
  have a5 := a4.prod (Measure.measurePreserving_swap (μ := P475.un) (ν := levelLaw 0))
  have a6 := (measurePreserving_prodAssoc ((κ.map posi).bind (S05.K 2)) (levelLaw 0) P475.un).symm
  exact a6.comp (a5.comp (a3.comp (a2.comp a1)))

theorem scaled_good (hJ : S44.R_jumpNodes) (κ : Measure ℝ) [IsProbabilityMeasure κ] : ∀ᵐ x ∂P650.inpLaw.prod κ,
    GoodNode 0 (freshMarked (scaled (posi x.2) x.1.1) x.1.2.1) x.1.2.2 ∧ P1863.GoodDisk (scaled (posi x.2) x.1.1).1 := by
  have hρ : P231.LengthLaw (κ.map posi) := ⟨(Measure.isProbabilityMeasure_map_iff posi_meas.aemeasurable).2 inferInstance,
    (ae_map_iff posi_meas.aemeasurable measurableSet_Ioi).2 (Eventually.of_forall posi_pos)⟩
  have i1 := hρ.1
  have i2 : IsProbabilityMeasure ((κ.map posi).bind (S05.K 2)) := P231.rootLaw_prob P158.l44 hρ
  obtain ⟨A, mA, a1, a2⟩ := P1853.exists_diskSet
  have k1 : ∀ᵐ d ∂(κ.map posi).bind (S05.K 2), d.1 ∈ A := by
    refine P105.ae_bind_of P475.meas_K.aemeasurable (measurable_fst mA) ?_
    filter_upwards [hρ.2] with l hl
    exact ae_of_ae_map (p := fun d => d ∈ A) measurable_fst.aemeasurable (by rw [P158.K_fst hl]; exact a2 l hl)
  have k2 := (Measure.quasiMeasurePreserving_fst (μ := ((κ.map posi).bind (S05.K 2)).prod (levelLaw 0)) (ν := P475.un)).ae
    (Measure.quasiMeasurePreserving_fst.ae k1)
  filter_upwards [(reorder κ).quasiMeasurePreserving.ae ((root_good hJ hρ).and k2)] with x hx
  exact ⟨hx.1, a1 _ hx.2 hx.1.len⟩

theorem unit_good (hJ : S44.R_jumpNodes) : ∀ᵐ x ∂P650.inpLaw, GoodNode 0 (freshMarked x.1 x.2.1) x.2.2 := by
  have hρ : P231.LengthLaw (Measure.dirac (1 : ℝ)) := ⟨inferInstance, P650.one_ae⟩
  have h := root_good hJ hρ
  rw [Measure.dirac_bind P475.meas_K] at h
  have b1 := (MeasurePreserving.id (S05.K 2 1)).prod (Measure.measurePreserving_swap (μ := P475.un) (ν := levelLaw 0))
  exact ((measurePreserving_prodAssoc (S05.K 2 1) (levelLaw 0) P475.un).symm.comp b1).quasiMeasurePreserving.ae h

/-! ### Units -/

theorem scaled_shifted {r : ℝ} (hr : 0 < r) (d : S05.D) (p : ℝ) : P230.Shifted (Real.log r) (freshMarked d p) (freshMarked (scaled r d) p) := by
  refine ⟨?_, rfl, ?_⟩
  · show (S08.scaleDisk (r ^ 2) d.1).1 = _
    rw [P494.scaleDisk_eq (pow_pos hr 2)]
    show shift _ _ = shift _ _
    congr 1; rw [Real.log_pow]; push_cast; ring
  · exact P494.label_scale (pow_pos hr 2) _ _ _

/-- A scaled run follows the run. -/
theorem follows_of_run {r : ℝ} (hr : 0 < r) {b b' : S07.CriticalBranch} (h : P230.RunScaled r.toNNReal b b')
    (hc : ∀ u a c, jumpComponent b u a = some c → c.chart '' Metric.ball 0 1 ⊆ Metric.ball 0 1) : Follows r id id 0 b b' := by
  have hb : 0 < r.toNNReal := Real.toNNReal_pos.2 hr
  have hz : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr.le
  refine ⟨by rw [ENNReal.coe_zero, zero_add]; exact h.path.1, fun a u => ?_, fun u a _ => ?_, fun u a c _ k => ?_⟩
  · rw [zero_add, h.path.side, hz]
  · rw [zero_add]; exact h.trunk u
  · obtain ⟨c', h1, -, h2⟩ := h.component hb k
    rw [zero_add]
    exact ⟨c', h1, hc u a c k, by rw [h2]; exact hc u a c k, by rw [h2]⟩

/-- Charts of the pieces of a good node stay in the disk. -/
theorem chart_ball {c : ℝ} {d : S05.MarkedD} {J : Fld dWin} (h : GoodNode c d J) {u : ℝ≥0} {a : S07.Side} {x : S05.PinchDisk S05.D}
    (hx : jumpComponent (S44.branchInField d c J) u a = some x) : MoT.Conf x.chart dWin dWin ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → ‖x.chart z‖ ≤ 1 := by
  obtain ⟨n, h1, -⟩ := component_spec hx
  obtain ⟨y, h2, rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 d (S44.signedExploration c d.1.2 d.2 J).geometry n).map
    (S05.pinchChild 2 d (S44.signedExploration c d.1.2 d.2 J).geometry) = some x from h1)
  have k := P231.raw_conf h.marks h.sound.fin h2
  exact k

theorem ball_sub {f : ℂ → ℂ} (h : MoT.Conf f dWin dWin) : f '' Metric.ball 0 1 ⊆ Metric.ball 0 1 := by
  have := h.maps.image_subset
  rwa [P189.points_disk] at this

/-- Clock facts of one branch. -/
def Timed (b : S07.CriticalBranch) : Prop :=
  S07.CornerRegular (branchPath b) ∧ S07.CompletedSimpleTrunk b ∧ ∀ T : ℝ≥0, (T : ℝ≥0∞) < (branchPath b).1 → S11.UniformClock (branchPath b) T

theorem units_of {d : S05.D} {h : Fld dWin} {p r : ℝ} (hr : 0 < r) (hg : GoodNode 0 (freshMarked d p) h) (ht : Timed (ray d h p)) :
    Follows r id id 0 (ray d h p) (ray (scaled r d) h p) := by
  set g := (S44.signedExploration 0 (freshMarked d p).1.2 (freshMarked d p).2 h).geometry with hgdef
  have e1 : ray d h p = S07.cutReadout 2 (freshMarked d p, g) := rfl
  have hs := scaled_shifted hr d p
  have e2 : ray (scaled r d) h p = S07.cutReadout 2 (freshMarked (scaled r d) p, g) := by
    show S07.cutReadout 2 (_, (S44.signedExploration 0 (freshMarked (scaled r d) p).1.2 (freshMarked (scaled r d) p).2 h).geometry) = _
    rw [hs.src, hs.tgt]
  have hf := hg.sound.fin.fair
  have hL := P230.late_of hg.marks hf hg.matched ht.2.2 ht.1.1 ht.1.2.1 ht.2.1
  have hK := P230.key_of hg.matched ht.2.2 hL
  have hR := hs.run hg.marks hf hK
  have e3 : P230.fac (Real.log r) = r.toNNReal := by unfold P230.fac; rw [Real.exp_log hr]
  rw [e3, ← e1, ← e2] at hR
  exact follows_of_run hr hR fun u a c hc => ball_sub (chart_ball hg hc).1

theorem path_law (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) :
    AEMeasurable P650.path P650.law ∧ P650.law.map P650.path = S07.uniformSplitLaw 1 := by
  have r : P650.Roots := P1717.Gap1_of h1 h2 h3 h4 h5
  refine ⟨r.1, ?_⟩
  have h := congrArg (Measure.map Prod.fst) (P650.disks_of r)
  rw [Measure.map_fst_prod, measure_univ, one_smul, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
    (r.1.prodMk (AEMeasurable.of_eval (P650.dsk_meas r)))] at h
  exact h

theorem timed_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h10 : S44.P5_3_mixed) :
    ∀ᵐ w ∂P650.law, Timed (P650.br w) := by
  obtain ⟨hp, hl⟩ := path_law h1 h2 h3 h4 h5
  have k : ∀ᵐ v ∂S07.uniformSplitLaw 1, P229.ClockReadout v := by
    refine P229.mix_readout P149.L5_1_of (by fun_prop) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_))
    exact ⟨by simpa using ht.1, by simpa using ht.2⟩
  rw [← hl] at k
  filter_upwards [ae_of_ae_map hp k, P650.ae_mix h5, P650.ae_mix h10] with w a b c
  exact ⟨b.1, c.2.2.1, a.1⟩

/-- **`RayAE`.** -/
theorem ray_ae (h1 : S44.P5_3) (h2 : S44.TourUnique) (h3 : S44.Q13_fresh) (h4 : S44.Q17_return) (h5 : S44.Q17_clock) (h10 : S44.P5_3_mixed)
    (hJ : S44.R_jumpNodes) : RayAE := by
  intro κ hκ
  have k1 : ∀ᵐ x ∂P650.inpLaw, Timed (ray x.1 x.2.2 x.2.1) ∧ (branchPath (ray x.1 x.2.2 x.2.1)).2.val 0 = (x.2.1,1 - x.2.1) := by
    filter_upwards [Measure.ae_ae_of_ae_prod ((timed_ae h1 h2 h3 h4 h5 h10).and (P650.start_ae h1 (path_law h1 h2 h3 h4 h5).1))] with x hx
    obtain ⟨e, he⟩ := hx.exists
    exact he
  filter_upwards [scaled_good hJ κ, Measure.quasiMeasurePreserving_fst.ae (k1.and (unit_good hJ))] with x a b hr
  have e : posi x.2 = x.2 := ite_eq_left hr
  rw [e] at a
  exact ⟨a.2, a.1, units_of hr b.2 b.1.1, congrArg Prod.fst b.1.2, congrArg Prod.snd b.1.2⟩

end CriticalFK.P1943
