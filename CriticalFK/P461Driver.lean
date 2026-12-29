import CriticalFK.P461Loop
import CriticalFK.P461Own
import IGBlueprint.Lib.N11_3FinStpB
import InteractingSLE.Spec.Sec7.R7Aux131Good
import InteractingSLE.Spec.Restart.ClockCap

/-! P461, part 20: the capacity of the path is infinite (from the law of the trunk), and the driver of the path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal
open IGBlueprint (HField pt pole half Side Sph Curve Word Stage halfChord)
open InteractingSLE InteractingSLE.Sec7.Lemma71 InteractingSLE.Sec7.Lemma71C InteractingSLE.Sec7.R7Aux131
open InteractingSLE.Sec7.PocketTraversal (IsDrivenCurve)
namespace CriticalFK.P461
open S05 S44

variable {h : HField}

theorem pt_mem_path {a : Stage} (ha : a.generated) (s : ℝ≥0) : pt (a.η s) ∈ a.path.trace := by
  rw [IGBlueprint.Lib.N9_2Path.trace_path ha]
  have h1 : (0 : ℝ) < 1 + s := by positivity
  refine ⟨(s : ℝ) / (1 + s), Ico_subset_Icc_self (clock_mem s), ?_⟩
  unfold Stage.fromTime
  rw [ite_eq_left (clock_mem s).2]
  have h2 : (s : ℝ) / (1 + s) / (1 - s / (1 + s)) = s := by field_simp; ring
  rw [h2, Real.toNNReal_coe]

/-- **The capacity of the path is not bounded**: the hull of the trunk up to the capacity time `t` is in the hull of the path. -/
theorem Good.clock_unbounded (G : Good h) (hs : (line h).Simple) (hh : halfChord (line h)) {a : Stage} (ha : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0 = 0) (hl : a.life = ⊤) (hp : a.path = line h) (t : ℝ≥0) :
    ∃ u : ℝ≥0, (t : ℝ) ≤ capClock (cv h) u := by
  have hg : IsGeneratingTrace a.W ⊤ a.η := hl ▸ ha.1
  have hc : ContinuousOn a.η (Icc 0 t) := hg.2.1.mono fun s _ => (le_top : (s : ℝ≥0∞) ≤ ⊤)
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hc
  obtain ⟨u0, hu0⟩ := eventually_atTop.1 (G.tend.eventually (eventually_gt_atTop R))
  refine ⟨sB h u0, ?_⟩
  have hsub : a.η '' Icc 0 t ⊆ cv h '' Icc 0 (sB h u0 : ℝ) := by
    rintro _ ⟨s, hs', rfl⟩
    obtain ⟨w, hw⟩ := trace_cases hs hh (hp ▸ pt_mem_path ha s)
    have hwu : w < u0 := not_le.1 fun hle => absurd (hR s hs') (not_le.2 (by rw [← hw]; exact hu0 w hle))
    exact mem_pas.2 ⟨sB h w, ((sB_le_sA w).trans_lt (sA_lt_sB hwu)).le, (G.slow_sB w).trans hw⟩
  have h1 : IsHPHull (fillH (a.η '' Icc 0 t)) := Restart.isHPHull_fillH_image hc (by rw [hg.1]; simp)
  have h2 : IsHPHull (fillH (cv h '' Icc 0 (sB h u0 : ℝ))) :=
    YuanCharacterisation.isHPHull_fillH_image G.cv_cont.continuousOn (sB h u0).2 G.cv_zero
  have h3 : ConformalImage.hcapSet (fillH (a.η '' Icc 0 t)) = 2 * t :=
    Restart.IsGeneratingTrace.hcapSet_fillH_add (w := a.W) (T := ⊤) (x := 0) (by simpa using hg) hW.continuousOn h0 ENNReal.coe_lt_top
  have h4 : ConformalImage.hcapSet (fillH (a.η '' Icc 0 t)) ≤ ConformalImage.hcapSet (fillH (cv h '' Icc 0 (sB h u0 : ℝ))) := by
    rw [ConformalImage.hcapSet_eq h1, ConformalImage.hcapSet_eq h2]
    exact HPHull.hcap_mono (A := ⟨_, h1⟩) (B := ⟨_, h2⟩) (fillH_mono hsub)
  rw [h3] at h4
  show (t : ℝ) ≤ _ / 2
  linarith

/-- The path has local drivers. -/
theorem Good.driven (G : Good h) (K : LoopEnd h) : IsDrivenCurve (cv h) := by
  refine ⟨G.cv_cont.continuousOn, G.cv_zero, fun S hS => ?_⟩
  obtain ⟨W, hW, hW0, σ, hσ0, hσm, hσc, hσ⟩ := G.exists_driver K hS
  have hpos : ∀ t ∈ Icc 0 S, 0 ≤ σ t := fun t ht => hσ0 ▸ hσm.monotoneOn ⟨le_rfl, hS.le⟩ ht ht.1
  have he : ∀ t ∈ Icc 0 S, capClock (cv h) t = σ t := fun t ht => by
    have := hcapSet_eq_of_fwdHull_eq hW hW0 (hpos t ht) (hσ t ht)
    show _ / 2 = _
    rw [this]; ring
  refine ⟨W, hW, hW0, (he 0 ⟨le_rfl, hS.le⟩).trans hσ0, hσm.congr fun t ht => (he t ht).symm, hσc.congr he, fun t ht => ?_⟩
  rw [he t ht]
  exact ⟨hpos t ht, hσ t ht⟩

theorem capLife_top (H : ∀ t : ℝ≥0, ∃ u : ℝ≥0, (t : ℝ) ≤ capClock (cv h) u) (D : IsDrivenCurve (cv h)) : capLife (cv h) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun t => ?_
  obtain ⟨u, hu⟩ := H t
  refine le_trans ?_ (D.ofReal_capClock_lt u.2).le
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hu

/-- **The change to capacity time.** -/
theorem exists_capacity (D : IsDrivenCurve (cv h)) (hL : capLife (cv h) = ⊤) : ∃ θ W, IsCapacity h θ W := by
  have hlt : ∀ s : ℝ, ENNReal.ofReal s < capLife (cv h) := fun s => by rw [hL]; exact ENNReal.ofReal_lt_top
  refine ⟨fun t => (capInv (cv h) t).toNNReal, segDriver (cv h), ?_, fun s t hst => ?_, ?_, ?_, ?_, D.segDriver_spec.1, ?_⟩
  · have h1 : ContinuousOn (capInv (cv h)) (Ici 0) := fun s hs => D.continuousWithinAt_capInv hs (hlt s)
    exact continuous_real_toNNReal.comp (h1.comp_continuous NNReal.continuous_coe fun t => t.2)
  · have h1 := D.capInv_lt_capInv s.2 (NNReal.coe_lt_coe.2 hst) (hlt t)
    exact (Real.toNNReal_lt_toNNReal_iff ((capInv_nonneg _ _).trans_lt h1)).2 h1
  · show (capInv (cv h) ((0 : ℝ≥0) : ℝ)).toNNReal = 0
    rw [D.capInv_of_nonpos (by simp), Real.toNNReal_zero]
  · exact tendsto_real_toNNReal_atTop.comp (tendsto_capInv_of_capLife_eq_top D hL)
  · exact D.continuous_segDriver_of_capLife_eq_top hL
  · exact isGeneratingTrace_top_of_capLife_eq_top D hL

theorem trunkLaw_two : S41.trunkLaw 2 = IGBlueprint.chordal 4 (.adjacent (-1) (-1)) := by
  unfold S41.trunkLaw S41.chainWeight IGBlueprint.adjLaw
  norm_num

/-- The trunk is almost surely the path of a stage with infinite life. -/
theorem ae_stage (h1 : Q13_trunk) : ∀ᵐ h ∂zeroLaw, ∃ a : Stage, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 ∧ a.life = ⊤ ∧ a.path = line h := by
  have hw : (Word.adjacent (-1) (-1)).legal := IGBlueprint.Lib.N7_1.legal_adj (by norm_num) (by norm_num)
  have h2 := IGBlueprint.Lib.N11_3Fin.ae_fine_path (k := 4) ⟨by norm_num, by norm_num⟩ (IGBlueprint.Lib.N5_2.ready_of_legal hw)
  rw [← trunkLaw_two, ← h1.2.2.1] at h2
  filter_upwards [ae_of_ae_map h1.1.aemeasurable h2] with h ⟨a, ha, hp, hl⟩
  exact ⟨a, ha.reg.gen, ha.reg.cont, ha.reg.zero, hl hw, hp⟩

/-- **Q13, capacity and driver.** -/
theorem Q13_driver_of (h1 : S44.Q13_trunk) (h2 : S44.Q13_loops) (h3 : S44.Q13_meet) : S44.Q13_driver := by
  filter_upwards [ae_good h1 h2 h3, ae_loopEnd h1 h2 h3, ae_stage h1, h1.2.2.2] with h G K ⟨a, ha, hW, h0, hl, hp⟩ hS
  have D := G.driven K
  exact exists_capacity D (capLife_top (G.clock_unbounded hS.1.1 hS.1.2.1 ha hW h0 hl hp) D)

end CriticalFK.P461
