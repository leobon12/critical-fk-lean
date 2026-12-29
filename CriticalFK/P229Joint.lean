import CriticalFK.P104Post
import CriticalFK.P104Cont
import CriticalFK.P100Rem
import CriticalFK.P231Tests
import CriticalFK.P231Intrinsic

/-! P229: along one branch the field of the remaining disk is right-continuous in the quantum time;
hence it is jointly measurable, and a property which holds almost surely at every fixed time holds
almost surely at Lebesgue-almost every time. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT Metric
open scoped NNReal ENNReal
namespace CriticalFK.P229
open S05
open P104 (NChart cap pairJ_tendsto canonD)
open LQGMetric (pairJ CoordJ)
open IGBlueprint.Lib.N40_1Fin (CV cv_of_tluo)
open P100 (state)

/-- The field of a disk, read in the half-plane. -/
def halfField (D : S04.DiskState) : HField := chg 2 hWin S04.cayley (unitField 2 D)

theorem measurable_halfField : Measurable halfField :=
  (measurable_chg 2 P88.conf_cayley).comp P231.measurable_unit

/-- The coordinates of the field of the remaining disk. -/
def tail (e : E) (t : ℝ≥0) : CoordJ → ℝ :=
  (e.remaining t).elim 0 fun c => pairJ hWin (halfField c.disk.1)

theorem measurable_tail (t : ℝ≥0) : Measurable fun e : E => tail e t :=
  P104.measurable_read t 0 (f := fun d : MarkedD => pairJ hWin (halfField d.1.1))
    ((LQGMetric.measurableEmbedding_pairJ hWin).measurable.comp
      (measurable_halfField.comp measurable_fst.fst))

/-- The remaining disk is a function of its field, if it is the disk of a strip field. -/
theorem state_of_half (f : S04.StripField) :
    S04.diskState 2 (chg 2 quantumStrip Complex.exp (halfField (S04.diskState 2 f))) =
      S04.diskState 2 f := by
  congr 1
  have h1 : Conf (fun z => Complex.log (S04.uncayley z)) dWin quantumStrip := P104.conf_strip
  show chg 2 quantumStrip Complex.exp (chg 2 hWin S04.cayley (chg 2 dWin _ f)) = f
  rw [chg_comp 2 P88.conf_cayley S06O2.conf_exp, chg_comp 2 h1 (P88.conf_cayley.comp S06O2.conf_exp)]
  refine (S03S2.chg_congr' 2 (fun u hu => ?_) f).trans (chg_id 2 f)
  show Complex.log (S04.uncayley (S04.cayley (Complex.exp u))) = u
  have hu' : u ∈ points quantumStrip := hu
  have h2 := S06O2.conf_exp.maps hu'
  have h3 : 0 < (Complex.exp u).im := h2
  rw [show S04.uncayley (S04.cayley (Complex.exp u)) = Complex.exp u from P101.uncayley_cayley h3.le]
  have h4 : 0 < u.im ∧ u.im < Real.pi := MoT.Sk08.mem_strip.1 hu
  exact Complex.log_exp (by linarith [Real.pi_pos]) h4.2.le

/-- The readings of the disks with the intrinsic boundary measure. -/
def intrSet : Set (CoordJ → ℝ) := pairJ hWin '' {h : HField |
  P231.Intr (S04.diskState 2 (chg 2 quantumStrip Complex.exp h))}

theorem measurableSet_intrSet : MeasurableSet intrSet := by
  refine (LQGMetric.measurableEmbedding_pairJ hWin).measurableSet_image.2 ?_
  exact ((P101.measurable_diskState 2).comp (measurable_chg 2 S06O2.conf_exp)) P231.measurableSet_intr

theorem mem_intrSet (f : S04.StripField) :
    pairJ hWin (halfField (S04.diskState 2 f)) ∈ intrSet ↔ P231.Intr (S04.diskState 2 f) := by
  constructor
  · rintro ⟨h, h1, h2⟩
    have h3 := (LQGMetric.measurableEmbedding_pairJ hWin).injective h2
    rw [← state_of_half f, ← h3]; exact h1
  · intro h
    exact ⟨_, by show P231.Intr _; rw [state_of_half]; exact h, rfl⟩

/-! ### Right continuity -/

variable {d : MarkedD} {g : Geometry}

theorem remaining_eq (t : ℝ≥0) (h : (t : ℝ≥0∞) < S05.duration 2 d g) :
    (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left h

theorem half_state (hd : P112.Marks d) (hg : P106.Gen g) (s : ℝ≥0) :
    halfField (state 2 d g s).1.1 =
      chg 2 hWin (componentChart (targetComponent d g s) ∘ S04.cayley) (unitField 2 d.1.1) := by
  have h := P100.target_chart hd hg s
  have hU : targetComponent d g s ⊆ IGBlueprint.D :=
    P100.target_sub _ _ hd ⟨hg.tame, hg.full0⟩ _
  have hc : Conf (componentChart (targetComponent d g s)) dWin dWin :=
    P104.comp_conf ⟨h.diff, h.bij⟩ hU
  show chg 2 hWin S04.cayley (unitField 2 (pulledDisk 2 d.1.1 _)) = _
  rw [P104.unit_pulled 2 _ hc, chg_comp 2 hc P88.conf_cayley]

/-- **Right continuity of the field of the remaining disk.** -/
theorem half_tendsto (hd : P112.Marks d) (hg : P106.Gen g) {s : ℝ≥0} {sn : ℕ → ℝ≥0}
    (hs : Tendsto sn atTop (𝓝 s)) (hle : ∀ n, s ≤ sn n) :
    Tendsto (fun n => pairJ hWin (halfField (state 2 d g (sn n)).1.1)) atTop
      (𝓝 (pairJ hWin (halfField (state 2 d g s).1.1))) := by
  have hT : ∀ r, IsTargetComponent d g r (targetComponent d g r) := fun r =>
    P112.target_spec hd hg.tame r
  obtain ⟨⟨ε, hε, k1, k2⟩, k3⟩ := P104.fill hg.tame hd.1 hd.2.1 hd.2.2 hs (hT s) fun n => hT (sn n)
  set U := targetComponent d g s with hUdef
  have hsub : ∀ n, targetComponent d g (sn n) ⊆ U := fun n => P103.target_antitone d g (hle n)
  have hsubD : ∀ r, targetComponent d g r ⊆ IGBlueprint.D := fun r =>
    P100.target_sub _ _ hd ⟨hg.tame, hg.full0⟩ _
  have ho := P104.target_open hg.tame (hT s).1
  have hpr := P112.exists_probe ho.1 ho.2.1.nonempty
  have hw := P104.probe_mem hpr
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, rationalPoint (firstProbe U) ∈ targetComponent d g (sn n) := by
    obtain ⟨V, hV, hev⟩ := k3 _ hw
    exact eventually_atTop.1 (hev.mono fun n hn => hn (mem_of_mem_nhds hV))
  have key : ∀ r, NChart (componentChart (targetComponent d g r))
      (inverseChart (componentChart (targetComponent d g r))) (targetComponent d g r)
        (rationalPoint (firstProbe (targetComponent d g r))) := fun r => by
    have h1 := P100.target_chart hd hg r
    exact (P104.chart_normal (P103.good_target d hg.tame _) ⟨h1.diff, h1.bij⟩).1
  have r1 : ∀ n, NChart (componentChart (targetComponent d g (sn (n + N))))
      (inverseChart (componentChart (targetComponent d g (sn (n + N)))))
        (targetComponent d g (sn (n + N))) (rationalPoint (firstProbe U)) := fun n => by
    have h1 := key (sn (n + N))
    rwa [P104.probe_eq (hsub (n + N)) hpr (hN _ (Nat.le_add_left N n))] at h1
  have hUD : U ⊆ ball 0 1 := by rw [← P104.ball_eq]; exact hsubD s
  have c1 := P104.chart_tendsto (key s) r1 hUD (fun n => hsub _) fun q hq => by
    obtain ⟨V, hV, hev⟩ := k3 q hq
    exact ⟨V, hV, (tendsto_add_atTop_nat N).eventually hev⟩
  have hc : ∀ r, Conf (componentChart (targetComponent d g r)) dWin dWin := fun r => by
    have h1 := P100.target_chart hd hg r
    exact P104.comp_conf ⟨h1.diff, h1.bij⟩ (hsubD r)
  have e : points dWin = ball (0 : ℂ) 1 := P104.ptsD
  have h4 : CV (ball 0 1) _ _ := cv_of_tluo c1 isOpen_ball (by rw [← e]; exact (hc s).diff.continuousOn)
  have h5 : CV IGBlueprint.H (fun n => componentChart (targetComponent d g (sn (n + N))) ∘ S04.cayley)
      (componentChart U ∘ S04.cayley) := by
    refine h4.comp_cv (fun w hw => ?_) fun w hw => ?_
    · have hc1 : ContinuousAt S04.cayley w :=
        (P88.conf_cayley.diff.differentiableAt (hWin.isOpen.mem_nhds hw)).continuousAt
      exact hc1.tendsto.comp tendsto_snd
    · rw [← e]; exact P88.conf_cayley.maps hw
  rw [← tendsto_add_atTop_iff_nat N]
  refine pairJ_tendsto fun φ => ?_
  rw [half_state hd hg s]
  simp only [half_state hd hg]
  exact P104.chg_tendsto 2 (.of_forall fun n => (hc _).comp P88.conf_cayley)
    ((hc s).comp P88.conf_cayley) h5 _ φ

theorem tail_eq {t : ℝ≥0} (h : (t : ℝ≥0∞) < S05.duration 2 d g) :
    tail (pinchRun 2 d g) t = pairJ hWin (halfField (state 2 d g (completeAt 2 d g t)).1.1) := by
  unfold tail; rw [remaining_eq t h]; rfl

theorem tail_tendsto (hd : P112.Marks d) (hg : P106.Gen g) {t : ℝ≥0}
    (h : (t : ℝ≥0∞) < S05.duration 2 d g) :
    Tendsto (fun N => tail (pinchRun 2 d g) (dyadicAbove N t)) atTop
      (𝓝 (tail (pinchRun 2 d g) t)) := by
  have h1 : Tendsto (fun N => ((dyadicAbove N t : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 (t : ℝ≥0∞)) :=
    ENNReal.tendsto_coe.2 (P104.tendsto_dyadic t)
  obtain ⟨N0, hN⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds h))
  have hN' : ∀ n, ((dyadicAbove (n + N0) t : ℝ≥0) : ℝ≥0∞) < S05.duration 2 d g := fun n =>
    hN _ (Nat.le_add_left N0 n)
  rw [← tendsto_add_atTop_iff_nat N0, tail_eq h]
  simp only [fun n => tail_eq (hN' n)]
  have hle : ∀ n, t ≤ dyadicAbove (n + N0) t := fun n => (P104.lt_dyadic _ _).le
  exact half_tendsto hd hg
    (P104.completeAt_tendsto ((tendsto_add_atTop_iff_nat N0).2 (P104.tendsto_dyadic t)) hle h hN')
    fun n => P103.completeAt_mono 2 d g (hle n) (hN' n)

/-! ### Fubini -/

theorem measurable_dyadicAbove (N : ℕ) : Measurable (dyadicAbove N) := by
  unfold dyadicAbove; fun_prop

theorem measurable_joint (N : ℕ) : Measurable fun q : E × ℝ => tail q.1 (dyadicAbove N q.2.toNNReal) := by
  have hr : Measurable fun q : E × ℝ => dyadicAbove N q.2.toNNReal :=
    (measurable_dyadicAbove N).comp (measurable_real_toNNReal.comp measurable_snd)
  have hc : (range (dyadicAbove N)).Countable := by
    refine (countable_range fun k : ℕ => (((k : ℝ≥0) + 1) / 2 ^ N : ℝ≥0)).mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨⌈(2 : ℝ) ^ N * (t : ℝ)⌉₊, by unfold dyadicAbove; push_cast; rfl⟩
  intro B hB
  have e : (fun q : E × ℝ => tail q.1 (dyadicAbove N q.2.toNNReal)) ⁻¹' B =
      ⋃ v ∈ range (dyadicAbove N), ((fun q : E × ℝ => dyadicAbove N q.2.toNNReal) ⁻¹' {v} ∩
        (fun q : E × ℝ => tail q.1 v) ⁻¹' B) := by
    ext q
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_singleton_iff, exists_prop]
    exact ⟨fun h => ⟨_, ⟨_, rfl⟩, rfl, h⟩, fun ⟨v, _, h1, h2⟩ => h1 ▸ h2⟩
  rw [e]
  exact MeasurableSet.biUnion hc fun v _ => (hr (measurableSet_singleton _)).inter
    (((measurable_tail v).comp measurable_fst) hB)

/-- **From every fixed time to almost every time.** -/
theorem ae_times {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ] {X : Ω → E}
    (hX : AEMeasurable X μ) {T : Set (CoordJ → ℝ)} (hT : MeasurableSet T)
    (hr : ∀ᵐ ω ∂μ, ∀ t, Survives (X ω) t →
      Tendsto (fun N => tail (X ω) (dyadicAbove N t)) atTop (𝓝 (tail (X ω) t)))
    (hf : ∀ t, ∀ᵐ ω ∂μ, Survives (X ω) t → tail (X ω) t ∈ T) :
    ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ, Survives (X ω) t.toNNReal → tail (X ω) t.toNNReal ∈ T := by
  obtain ⟨Y, hY, hXY⟩ := hX
  let L : E × ℝ → CoordJ → ℝ := fun q => limUnder atTop fun N => tail q.1 (dyadicAbove N q.2.toNNReal)
  have hL : Measurable L :=
    (StronglyMeasurable.limUnder fun N => (measurable_joint N).stronglyMeasurable).measurable
  have hS : MeasurableSet {q : E × ℝ | ((q.2.toNNReal : ℝ≥0) : ℝ≥0∞) < q.1.lifetime} :=
    measurableSet_lt (measurable_real_toNNReal.comp measurable_snd).coe_nnreal_ennreal
      (P114.measurable_lifetime.comp measurable_fst)
  let B : Set (Ω × ℝ) := (fun q : Ω × ℝ => (Y q.1, q.2)) ⁻¹'
    ({q : E × ℝ | ((q.2.toNNReal : ℝ≥0) : ℝ≥0∞) < q.1.lifetime} ∩ L ⁻¹' Tᶜ)
  have hB : MeasurableSet B := (hY.comp measurable_fst |>.prodMk measurable_snd)
    (hS.inter (hL hT.compl))
  have h1 : ∀ᵐ t : ℝ, ∀ᵐ ω ∂μ, (ω, t) ∉ B := .of_forall fun t => by
    filter_upwards [hXY, hr, hf t.toNNReal] with ω a1 a2 a3 hb
    obtain ⟨b1, b2⟩ := hb
    have b1' : Survives (X ω) t.toNNReal := by rw [a1]; exact b1
    refine b2 ?_
    show limUnder atTop (fun N => tail (Y ω) (dyadicAbove N t.toNNReal)) ∈ T
    rw [← a1, (a2 _ b1').limUnder_eq]
    exact a3 b1'
  have h2 : ∀ᵐ ω ∂μ, ∀ᵐ t : ℝ, (ω, t) ∉ B := by
    have := (Measure.ae_ae_comm (μ := μ) (ν := (volume : Measure ℝ)) (p := fun ω t => (ω, t) ∉ B)
      hB.compl).2 h1
    exact this
  filter_upwards [h2, hXY, hr] with ω a1 a2 a3
  filter_upwards [a1] with t a4 hs
  by_contra hn
  refine a4 ⟨by rw [a2] at hs; exact hs, ?_⟩
  show limUnder atTop (fun N => tail (Y ω) (dyadicAbove N t.toNNReal)) ∉ T
  rw [← a2, (a3 _ hs).limUnder_eq]
  exact hn

end CriticalFK.P229
