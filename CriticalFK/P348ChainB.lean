import CriticalFK.P348Chain

/-! P348: the failure of the trial of the level just passed, in the noise law; the bound of one step. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Ch
open MoT.S03S2 S10 S15
variable {e : Env} {V : Type*} [MeasurableSpace V] {C : Ch e V} {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞}

theorem confU (O : C.Ok M' mm δ) (j : ℕ) : MoT.Conf (aff (C.vc j) 1) C.U e.D :=
  ⟨(diff_aff _ _).differentiableOn, (inj_aff one_pos).injOn, fun y hy => e.mem_D.2 (by
    unfold aff; rw [Complex.ofReal_one, one_mul]; exact (O.U j y hy).1)⟩

theorem measurable_read (O : C.Ok M' mm δ) (j : ℕ) (i : ℤ) :
    Measurable fun p : (Fld e.D × Fld e.D) × (Fld e.D × Fld e.D) => C.read j i p.1 p.2 := by
  have mc := MoT.S03F1.measurable_comp (confU O j)
  refine Measurable.prodMk ?_ ?_
  · exact (Lib.N25_2.measurable_add_fld _).comp (mc.comp (meas_add (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)))
  · exact (Lib.N21_2Fin.measurable_reduce _).comp
      (mc.comp (meas_add (measurable_snd.comp measurable_fst) (measurable_snd.comp measurable_snd)))

theorem measurable_fails (O : C.Ok M' mm δ) (j : ℕ) (i : ℤ) : MeasurableSet {p : (Fld e.D × Fld e.D) × e.Z | C.fails j i p.1 p.2} := by
  refine (MeasurableSet.const (i ∈ C.G)).inter (?_ : MeasurableSet {p : (Fld e.D × Fld e.D) × e.Z | _})
  have h1 : Measurable fun p : (Fld e.D × Fld e.D) × e.Z => (C.read j i p.1 p.2.1, p.2.2 i) :=
    ((measurable_read O j i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
  exact h1 (measurable_failSet O.tB i)

theorem measurable_φ (O : C.Ok M' mm δ) (j : ℕ) : MeasurableSet {p : e.Q × e.Z | C.φ j p.1 p.2} := by
  have h : {p : e.Q × e.Z | C.φ j p.1 p.2} = ⋃ l : ℕ, {p | p.1.1.l = l} ∩ {p | C.fails j (C.lab (l - 1)) p.1.2 p.2} := by
    ext p; simp [φ]
  rw [h]
  refine MeasurableSet.iUnion fun l => MeasurableSet.inter ?_ ?_
  · exact (St.measurable_l.comp (measurable_fst.comp measurable_fst)) (measurableSet_singleton l)
  · exact ((measurable_snd.comp measurable_fst).prodMk measurable_snd) (measurable_fails O j _)

theorem measurable_nx (O : C.Ok M' mm δ) (j : ℕ) : Measurable fun p : e.Q × e.Z => C.nx j p.1 p.2 := by
  have mc := MoT.S03F1.measurable_comp e.conf
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact C.P.meas_next (measurable_fst.comp measurable_fst) (measurable_ξ.comp measurable_snd)
      ((e.measurable_Nf _).comp (measurable_fst.comp measurable_snd))
  · exact mc.comp (meas_add (measurable_fst.comp (measurable_snd.comp measurable_fst)) (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  · exact mc.comp (meas_add (measurable_snd.comp (measurable_snd.comp measurable_fst)) (measurable_snd.comp (measurable_fst.comp measurable_snd)))

/-- The shell sees only the coarse part. -/
theorem comp_w (O : C.Ok M' mm δ) (j : ℕ) : ∀ᵐ h ∂S01.diskLaw 0 e.ϱ,
    MoT.S03F1.comp C.U (aff (C.vc j) 1) (e.w h) = MoT.S03F1.comp C.U (aff (C.vc j) 1) h := by
  let W : Window := ⟨Metric.ball 0 e.ϱ \ Metric.closedBall 0 (e.ϱ / e.m), Metric.isOpen_ball.sdiff Metric.isClosed_closedBall⟩
  have hW : W ≤ e.D := fun y hy => hy.1
  have hd : Disjoint (points W) (Metric.closedBall 0 (1 / e.m * e.ϱ)) := by
    rw [show 1 / e.m * e.ϱ = e.ϱ / e.m by ring]; exact disjoint_left.2 fun y hy => hy.2
  have hc : MoT.Conf (aff (C.vc j) 1) C.U W := ⟨(diff_aff _ _).differentiableOn, (inj_aff one_pos).injOn, fun y hy => by
    have h1 := O.U j y hy
    have h2 : aff (C.vc j) 1 y = C.vc j + y := by unfold aff; rw [Complex.ofReal_one, one_mul]
    rw [h2]
    exact ⟨mem_ball_zero_iff.2 h1.1, fun h => absurd (mem_closedBall_zero_iff.1 h) (not_le.2 h1.2)⟩⟩
  filter_upwards [e.patch.out] with h hh
  rw [← comp_rest hc hW, hh W hW hd, comp_rest hc hW]

/-- **The trial of the level just passed**, in the noise law. -/
theorem φ_small (O : C.Ok M' mm δ) {j : ℕ} {q : e.Q} (hq : C.Inv j q) (hfr : q.1.fr) (hp : q.1.p ≤ C.P.w / 8) :
    e.nu {z | C.φ j q z} ≤ δ := by
  have hP := P53.disk_probability 0 e.hϱ
  have := e.prob_w
  have hw : 0 < C.P.w := by linarith [O.good.ok.w]
  obtain ⟨h1, h2, -, g, g', hg, hg', hr, h0, hosc⟩ := hq
  obtain ⟨-, h3⟩ := h2 hfr
  set i := C.lab (q.1.l - 1) with hi
  by_cases hG : i ∈ C.G
  swap
  · have : {z | C.φ j q z} = ∅ := by ext z; simp only [φ, fails, mem_setOf_eq, mem_empty_iff_false, iff_false]; exact fun h => hG h.1
    rw [this, measure_empty]; exact zero_le
  set c : ℝ := C.τ i - 2 * e.T * j with hc
  have hκ0 : ‖(0 : ℂ)‖ ≤ e.κ := by rw [norm_zero]; linarith [e.hκ]
  have hcg : InnerProductSpace.HarmonicOnNhd (fun z => g z + c) (points e.D) := fun z hz => (hg z hz).add (InnerProductSpace.harmonicAt_const _)
  have htr := O.tr j i hG (fun z => g z + c) g' hcg hg' (fun z hz => by
      have b1 := (hosc z hz).1
      have b2 : g 0 + c = -(q.1.x - C.P.u (q.1.l - 1)) := by rw [h0, hc, hi, O.lab]; ring
      rw [abs_le] at b1 h3 ⊢
      constructor <;> linarith [b1.1, b1.2, h3.1, h3.2]) (fun z hz => ((hosc z hz).2.trans hp).trans (by linarith))
  let Ψ : (Fld e.D × Fld e.D) × Seeds → e.Z := Prod.map (fun p => (e.w p.1, e.w p.2)) id
  have mpΨ : MeasurePreserving Ψ (((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod seedLaw) e.nu := e.mp_pair.prod (MeasurePreserving.id _)
  let Φ : (Fld e.D × Fld e.D) × Seeds → (Fld e.D × Fld e.D) × (ℕ → ℝ) := Prod.map id (fun s => s i)
  have mpΦ : MeasurePreserving Φ (((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod seedLaw)
      (((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod slotLaw) :=
    (MeasurePreserving.id _).prod (measurePreserving_eval_infinitePi (fun _ : ℤ => slotLaw) i)
  have mS : MeasurableSet {z | C.φ j q z} := measurable_prodMk_left (measurable_φ O j)
  have mc := MoT.S03F1.measurable_comp (confU O j)
  have mA : MeasurableSet {p : (Fld e.D × Fld e.D) × (ℕ → ℝ) | (pairAt C.U (C.vc j)
      (regular e.D (fun z => g z + c) + p.1.1, regular e.D g' + p.1.2), p.2) ∈ failSet C.t i} := by
    refine (Measurable.prodMk ((measurable_pairAt (confU O j)).comp (Measurable.prodMk ?_ ?_)) measurable_snd) (measurable_failSet O.tB i)
    · exact meas_add measurable_const (measurable_fst.comp measurable_fst)
    · exact meas_add measurable_const (measurable_snd.comp measurable_fst)
  rw [← mpΨ.measure_preimage mS.nullMeasurableSet]
  refine le_trans (measure_mono_ae ?_) ((mpΦ.measure_preimage mA.nullMeasurableSet).le.trans htr)
  have hw2 := comp_w O j
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hw2),
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hw2)] with p hp1 hp2 hpS
  obtain ⟨-, hf⟩ : C.fails j i q.2 (Ψ p) := hpS
  have e1 : C.read j i q.2 (Ψ p).1 = pairAt C.U (C.vc j) (regular e.D (fun z => g z + c) + p.1.1, regular e.D g' + p.1.2) := by
    have hcf := confU O j
    have cg : ContinuousOn g (points e.D) := harm_cont hg
    refine Prod.ext ?_ ?_
    · change shift (MoT.S03F1.comp C.U _ (q.2.1 + e.w p.1.1)) c = MoT.S03F1.comp C.U _ (regular e.D (fun z => g z + c) + p.1.1)
      rw [hr, comp_add' hcf, comp_add' hcf, hp1, comp_reg' hcf cg, comp_reg' hcf (u := fun z => g z + c) (cg.add continuousOn_const),
        ← reg_add' (f := fun z => g (aff (C.vc j) 1 z)) (g := fun _ => c) (cg.comp hcf.diff.continuousOn hcf.maps) continuousOn_const]
      unfold shift; abel
    · change reduceField _ (MoT.S03F1.comp C.U _ (q.2.2 + e.w p.1.2)) = reduceField _ (MoT.S03F1.comp C.U _ (regular e.D g' + p.1.2))
      rw [hr, comp_add' hcf, comp_add' hcf, hp2]
  change (pairAt C.U (C.vc j) (regular e.D (fun z => g z + c) + p.1.1, regular e.D g' + p.1.2), p.2 i) ∈ failSet C.t i
  rw [← e1]; exact hf

end CriticalFK.P348.Ch
