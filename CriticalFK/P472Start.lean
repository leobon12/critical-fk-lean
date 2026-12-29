import CriticalFK.P472SeamL
import CriticalFK.P212Birth

/-! P472, part 34: **the state at time zero is the parent**: the same boundary points at the same lengths. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04 P88 S07
open P106 (Gen)
open P114 (sg tch tgt pp Aff lab lift Transports tch_cht tgt_spec conf_tch lab_zero boundary_eq ball_disk)

variable {d : S05.MarkedD} {g : Geometry}

theorem target_start (hd : Marks d) (hg : Gen g) : targetComponent d g 0 = IGBlueprint.D := by
  have e : IGBlueprint.D \ parentTrace d g '' Icc 0 0 = IGBlueprint.D := by
    refine Subset.antisymm sdiff_subset fun w hw => ⟨hw, ?_⟩
    rintro ⟨t, ht, rfl⟩
    have h2 : t = 0 := le_antisymm ht.2 ht.1
    subst h2
    have h3 := mem_ball_zero_iff.1 hw
    rw [P112.trace_zero hd hg.tame hg.full0] at h3
    exact lt_irrefl _ h3
  obtain ⟨z, hz, e'⟩ := (P112.target_spec hd hg.tame 0).1
  have h2 : targetComponent d g 0 = connectedComponentIn (IGBlueprint.D \ parentTrace d g '' Icc 0 0) z := e'
  have hz' : z ∈ IGBlueprint.D \ parentTrace d g '' Icc 0 0 := hz
  rw [e] at h2 hz'
  rw [h2]
  exact Subset.antisymm (connectedComponentIn_subset _ _)
    ((convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn hz' Subset.rfl)

theorem lab_cont {ν : Measure ℂ} {L m : ℝ} (hL : 0 < L) (H : CircleLength ν L) {t : ℂ} (ht : ‖t‖ = 1) (i : Bool) : Continuous (lab ν t m i) := by
  have h1 := P91.label_cont hL H ht
  refine h1.comp (g := S04.boundaryLabel ν t) (f := fun q : ℝ => (if i then q else -q) / m) ?_
  cases i <;> simp <;> fun_prop

/-- **The state at time zero and the parent.** -/
theorem start_labels (hd : Marks d) (hg : Gen g) (hD : DFull d.1.1) (HB : Good4 (P114.kf 2 (stateAt 2 d g 0))) (i : Bool) :
    ∀ q ∈ Icc 0 (P114.mass (stateAt 2 d g 0)), (parentComponent d).point i q = (stateAt 2 d g 0).point i q := by
  have hB : 0 < P114.mass (stateAt 2 d g 0) := (fine_boundary4 HB).2.1
  obtain ⟨l, hl, h1⟩ := hD.good.len
  have hA := good_circle hD.good.atom h1
  rw [hD.len] at hA
  have hU := target_start hd hg
  have hC := tch_cht hd hg.tame hg.full0 0
  rw [hU] at hC
  obtain ⟨eB, nB⟩ := P114.pos_boundary hB
  obtain ⟨ta, tb⟩ := tgt_spec hd hg.tame hg.full0 0
  have hball : IGBlueprint.D = Metric.ball (0 : ℂ) 1 := P104.ball_eq
  have hrim : ∀ x, ‖x‖ = 1 → ‖tch d g 0 x‖ = 1 := by
    obtain ⟨θ, hθ⟩ := P100.exists_aut_ball (f := tch d g 0) hC.diff (hball ▸ hC.bij)
    have h2 : EqOn (tch d g 0) (autMap θ) (Metric.closedBall 0 1) := by
      refine hθ.of_subset_closure hC.cont (P88.autMap_cont θ) Metric.ball_subset_closedBall ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
    intro x hx
    rw [h2 (mem_closedBall_zero_iff.2 hx.le)]
    exact P88.autMap_circle θ hx
  have hR : P114.Rel (tch d g 0) univ d.2 (tgt d g 0) := by
    refine ⟨conf_tch hd hg.tame hg.full0 0, hC.cont, isOpen_univ, ?_, hd.2.1, ta, tb, mem_univ _⟩
    rintro z ⟨-, hz⟩
    exact hC.bij.surjOn (hball ▸ hz)
  have htr : Transports (tch d g 0) univ (d.1.1.2.2 : Measure ℂ) (stateAt 2 d g 0).boundary := fun S hS h1 => by
    rw [eB, ← hD.len]
    refine transport hD.good (conf_tch hd hg.tame hg.full0 0) hC.cont ?_ (cr_ne nB) isOpen_univ (fun x hx _ => hrim x hx) hS h1
    show P114.kf 2 (stateAt 2 d g 0) = _
    rw [P114.kf_state hd hg.tame hg.full0, P100.read_unit 2 d.1.1, MoT.chg_comp 2 P88.conf_cayley (P114.conf_lift (conf_tch hd hg.tame hg.full0 0))]
    refine MoT.S03S2.chg_congr' 2 (fun z hz => ?_) _
    have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
    have h2 := (P114.Rel.maps hR) (mem_ball_zero_iff.2 h1)
    show tch d g 0 (S04.cayley z) = S04.cayley (S04.uncayley (tch d g 0 (S04.cayley z)))
    rw [P88.cayley_uncayley (P88.ne_one_of (mem_ball_zero_iff.1 h2))]
  have hoff : (stateAt 2 d g 0).boundary S04.boundaryCircleᶜ = 0 := by rw [eB]; exact P114.LM_off _ _
  have hm := (ENNReal.ofReal_toReal (measure_ne_top (stateAt 2 d g 0).boundary univ)).symm
  have hle : P114.mass (stateAt 2 d g 0) ≤ l := by
    have h2 : (stateAt 2 d g 0).boundary univ ≤ (d.1.1.2.2 : Measure ℂ) univ := by
      have hS : MeasurableSet S04.boundaryCircle := (isClosed_eq continuous_norm continuous_const).measurableSet
      rw [← measure_add_measure_compl hS, hoff, add_zero, htr _ hS fun x hx => ⟨hx, mem_univ _⟩]
      exact measure_mono (subset_univ _)
    rw [hA.2.1] at h2
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans_eq (ENNReal.toReal_ofReal hl.le)
  have hLA : ((d.1.1.2.2 : Measure ℂ) univ).toReal = l := by rw [hA.2.1, ENNReal.toReal_ofReal hl.le]
  have key : ∀ q ∈ Ico 0 (P114.mass (stateAt 2 d g 0)), (parentComponent d).point i q = (stateAt 2 d g 0).point i q := by
    intro q hq
    show lab (d.1.1.2.2 : Measure ℂ) d.2 ((d.1.1.2.2 : Measure ℂ) univ).toReal i q = tch d g 0 (lab _ (tgt d g 0) _ i q)
    rw [hLA]
    rcases hq.1.eq_or_lt with rfl | h0
    · rw [lab_zero, lab_zero, tb]
    · exact ((P114.labels hR hl hA hoff hm htr h0 (hq.2.trans_le hle) i fun _ _ => mem_univ _).2 q ⟨h0.le, le_rfl⟩).symm
  have e1 : (parentComponent d).point i = lab (d.1.1.2.2 : Measure ℂ) d.2 l i := by
    funext q; show lab (d.1.1.2.2 : Measure ℂ) d.2 ((d.1.1.2.2 : Measure ℂ) univ).toReal i q = _; rw [hLA]
  have c1 : Continuous ((parentComponent d).point i) := by rw [e1]; exact lab_cont hl hA hd.2.1 i
  have c2 : Continuous ((stateAt 2 d g 0).point i) := by
    obtain ⟨-, mB, cB⟩ := fine_boundary4 HB
    refine continuousOn_univ.1 (hC.cont.comp (lab_cont mB cB ta i).continuousOn fun q _ => ?_)
    exact mem_closedBall_zero_iff.2 (P91.label_mem _ ta _).le
  have hcl := (show EqOn _ _ _ from key).closure c1 c2
  rwa [closure_Ico hB.ne] at hcl

/-- At time zero of the clock. -/
theorem Full4.start {h : IGBlueprint.HField} (E : Full4 h d g) (i : Bool) :
    ∀ q ∈ Icc 0 (sideValue ((pinchRun 2 d g).lengths.val 0) i), (parentComponent d).point i q = (P114.stq 2 d g 0).point i q := by
  have hz : completeAt 2 d g 0 = 0 := E.env.smp.complete_zero
  have h0 := E.env.zero
  have hs : Survives (pinchRun 2 d g) 0 := E.env.smp.corner.1
  rw [E.env.raw_zero]
  unfold P114.stq at h0 ⊢
  rw [hz] at h0 ⊢
  exact fun q hq => start_labels E.env.smp.marks E.env.run.snd.gen E.disk h0 i q ⟨hq.1, hq.2.trans (P114.side_le i)⟩

end CriticalFK.P472
