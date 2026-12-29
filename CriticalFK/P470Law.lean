import CriticalFK.P470Fine
import CriticalFK.P104Main
import CriticalFK.P130State

/-! P470, part 3: a critical disk with two marks is a function of its canonical field and its split; the disks of all splits are images of one
law; the integrals of continuous tests are continuous in the split. (`P104Rep`, `P104Law`, `P104Cont` at `γ = 2`.) -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P470
open S04 P91
open MoT.Anc6 (toStrip ofStrip)
open P88 (autI)
open P104 (canonD model GoodD area mk1 mk1_eq smp thet ctest jInt canon cont_autMap aut_onto mark_aut Parent total_pos)
open S05 (Split MarkedD total positiveSplits J)
open LQGMetric (pairJ CoordJ)

theorem measurable_model : Measurable (model 2) := by
  have h1 : Measurable fun p : HField × Split => diskState 2 (chg 2 quantumStrip Complex.exp p.1) :=
    (P130.measurable_state 2).comp ((measurable_chg 2 S06O2.conf_exp).comp measurable_fst)
  have h2 : Measurable fun p : HField × Split => p.2.2 / total p.2 := by unfold S05.total; fun_prop
  refine (h1.prodMk ?_).prodMk measurable_const
  exact measurable_label.comp (h1.snd.snd.prodMk (measurable_const.prodMk h2))

theorem supported {f : StripField} (H : Fine (ofStrip 2 f)) : S05.DiskDataSupported (diskState 2 f) := by
  refine ⟨?_, ?_⟩
  · rw [state_area H]
    exact measure_mono_null (compl_subset_compl.2 Metric.ball_subset_closedBall) (AM_ball _)
  · rw [state_len H]; exact H.circ.2.1

/-- **The representation.** -/
theorem rep {d : MarkedD} {f : StripField} (hd : d.1.1 = diskState 2 f) (H : Fine (ofStrip 2 f)) (hx : ‖d.1.2‖ = 1) (hy : ‖d.2‖ = 1)
    (hne : d.1.2 ≠ d.2) {z : Split} (h1 : (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal = z.1)
    (h2 : ((d.1.1.2.2 : Measure ℂ) univ).toReal = total z) :
    GoodD d ∧ ∀ F : MarkedD → ℝ≥0∞, S05.MarkInvariant 2 F → F d = F (model 2 (canonD 2 d, z)) := by
  obtain ⟨g, hg, hg1⟩ := P104.canon_moved hd hy
  set k := ofStrip 2 f with hk
  have H' : Fine (P88.moved 2 g k) := H.moved g
  have ha : area d = AM k := by show ((d.1.1.2.1 : FiniteMeasure ℂ) : Measure ℂ) = _; rw [hd]; exact state_area H
  have hl : (d.1.1.2.2 : Measure ℂ) = LM k := by rw [hd]; exact state_len H
  refine ⟨⟨hy, by rw [ha]; exact AM_ball _, by rw [ha]; exact AM_ne H⟩, fun F hF => ?_⟩
  set c := canonD 2 d with hc
  set f' : StripField := chg 2 quantumStrip Complex.exp c with hf'
  have hk' : ofStrip 2 f' = P88.moved 2 g k := by rw [hf', hg]; exact S06P9.ofStrip_toStrip 2 _
  have H1 : Fine (ofStrip 2 f') := by rw [hk']; exact H'
  have ha' : ((diskState 2 f').2.1 : Measure ℂ) = AM (P88.moved 2 g k) := by rw [state_area H1, hk']
  have hl' : ((diskState 2 f').2.2 : Measure ℂ) = LM (P88.moved 2 g k) := by rw [state_len H1, hk']
  have hcov : (LM (P88.moved 2 g k)).map (autMap g) = LM k := H.rim.cov g
  have hx' : ‖autMap (autI g) d.1.2‖ = 1 := P88.autMap_circle _ hx
  have hgx : autMap g (autMap (autI g) d.1.2) = d.1.2 := P88.autMap_autI g hx.le
  have hne' : autMap (autI g) d.1.2 ≠ 1 := fun h0 => hne (by rw [← hgx, h0, hg1])
  obtain ⟨p1, p2⟩ := H'.circ
  have q0 : LM (P88.moved 2 g k) univ = (d.1.1.2.2 : Measure ℂ) univ := by
    rw [hl, ← hcov, Measure.map_apply (P88.measurable_autMap g) MeasurableSet.univ, preimage_univ]
  have q1 : (LM (P88.moved 2 g k) (initialArc (autMap (autI g) d.1.2) (turn (autMap (autI g) d.1.2) 1))).toReal = z.1 := by
    rw [← P104.arc_mass g p2.1 hx' norm_one hne', hcov, hgx, hg1, ← h1, hl]
    unfold arcMeasure; rw [Measure.restrict_apply_univ]
  have hs : boundaryLabel (LM (P88.moved 2 g k)) 1 (z.2 / total z) = autMap (autI g) d.1.2 := by
    have := P104.label_back p1 p2 hx' norm_one hne' q1 (b := z.2) (by rw [q0, h2]; rfl)
    rwa [q0, h2] at this
  have hm : model 2 (c, z) = ((diskState 2 f', autMap (autI g) d.1.2), 1) := by
    unfold P104.model; simp only
    rw [← hf', hl', hs]
  rw [hm]
  refine hF d _ (autMap g) ?_ (supported H1) (aut_onto g) (fun w hw => (cont_autMap g (mem_closedBall_zero_iff.1 hw)).continuousWithinAt) ?_ ?_ ?_
  · rw [hd]; exact supported H
  · unfold S05.markedSurface Srf.pull
    have e1 : S05.unitField 2 (diskState 2 f') = chg 2 dWin (autMap g) (S05.unitField 2 d.1.1) := by
      rw [P104.unit_eq rfl, P104.unit_eq hd, hk', unit_moved]
    have e2 : (![bdryMark dWin (autMap (autI g) d.1.2), bdryMark dWin 1] : Fin 2 → Filter ℂ) =
        fun i => (![bdryMark dWin d.1.2, bdryMark dWin d.2] i).comap (autMap g) ⊓ 𝓟 (points dWin) := by
      funext i; fin_cases i
      · have := mark_aut g hx'.le; rw [hgx] at this; exact this
      · have := mark_aut g (x := 1) norm_one.le; rw [hg1] at this; exact this
    simp only
    rw [e1, e2]
  · show area d = ((diskState 2 f').2.1 : Measure ℂ).map _
    rw [ha, ha', AM_cov H g]
  · show (d.1.1.2.2 : Measure ℂ) = ((diskState 2 f').2.2 : Measure ℂ).map _
    rw [hl, hl', hcov]

/-! ### Good samples -/

/-- The samples for which the disks of all perimeters are good. -/
structure GoodW (A : Set HField) (ω : StripNoise) : Prop where
  mem : ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) ∈ A
  sh : ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) = IGBlueprint.shift (ofStrip 2 (S04.diskField 2 1 ω)) (Real.log s)
  one : CircleLength (LM (ofStrip 2 (S04.diskField 2 1 ω))) 1

variable {A : Set HField}

theorem goodW_ae (hA : ∀ᵐ ω ∂shapeLaw 2, ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) ∈ A) : ∀ᵐ ω ∂shapeLaw 2, GoodW A ω := by
  have h2 := ae_of_ae_map (measurable_half 1).aemeasurable (P88.half_good (Or.inr rfl) one_pos ((P158.l44 1 one_pos).2.1.mono fun d hd => hd.1))
  filter_upwards [hA, sample_shift, h2] with ω k1 k2 k3
  exact ⟨k1, k2, circleLength_of k3.2.1 (fun O hO hn _ => k3.2.2 O hO hn) k3.1⟩

theorem GoodW.len (hAF : ∀ k ∈ A, Fine k) {ω : StripNoise} (H : GoodW A ω) {s : ℝ} (hs : 0 < s) :
    ((smp 2 s ω).2.2 : Measure ℂ) = ENNReal.ofReal (Real.exp (Real.log s)) • ((smp 2 1 ω).2.2 : Measure ℂ) := by
  unfold P104.smp
  rw [state_len (hAF _ (H.mem s hs)), state_len (hAF _ (H.mem 1 one_pos)), H.sh s hs, LM_shift]

theorem GoodW.area (hAF : ∀ k ∈ A, Fine k) {ω : StripNoise} (H : GoodW A ω) {s : ℝ} (hs : 0 < s) :
    ((smp 2 s ω).2.1 : Measure ℂ) = ENNReal.ofReal (Real.exp (2 * Real.log s)) • ((smp 2 1 ω).2.1 : Measure ℂ) := by
  unfold P104.smp
  rw [state_area (hAF _ (H.mem s hs)), state_area (hAF _ (H.mem 1 one_pos)), H.sh s hs, AM_shift (hAF _ (H.mem 1 one_pos)).bulk]

theorem GoodW.circ (hAF : ∀ k ∈ A, Fine k) {ω : StripNoise} (H : GoodW A ω) {s : ℝ} (hs : 0 < s) : CircleLength (smp 2 s ω).2.2 s := by
  rw [H.len hAF hs]
  have := circle_smul H.one (Real.log s)
  rw [Real.exp_log hs, mul_one] at this
  rw [Real.exp_log hs]
  unfold P104.smp
  rwa [state_len (hAF _ (H.mem 1 one_pos))]

theorem measurable_smp (s : ℝ) : Measurable (smp 2 s) := P88.measurable_state 2 s

theorem measurable_thet (z : Split) : Measurable (thet 2 z) := by
  have h1 : Measurable fun q : StripNoise × ℂ => smp 2 (total z) q.1 := (measurable_smp _).comp measurable_fst
  exact (h1.prodMk measurable_snd).prodMk (measurable_label.comp (h1.snd.snd.prodMk (measurable_snd.prodMk measurable_const)))

theorem lam_eq : P104.lam 2 = (shapeLaw 2).bind fun ω => (lenOf (smp 2 1) (measurable_smp 1) ω).map (Prod.mk ω) := rfl

theorem circ_one : ∀ᵐ ω ∂shapeLaw 2, CircleLength (smp 2 1 ω).2.2 1 := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine
  exact (goodW_ae hA).mono fun ω H => H.circ hAF one_pos

theorem len_one : ∀ᵐ ω ∂shapeLaw 2, lenOf (smp 2 1) (measurable_smp 1) ω univ = 1 :=
  circ_one.mono fun _ k => lenOf_one one_pos _ _ k

theorem lam_prob : IsProbabilityMeasure (P104.lam 2) := by
  have := P88.shape_prob (γ := 2) (Or.inr rfl)
  rw [lam_eq]; exact graph_prob _ len_one

theorem lam_fst {p : StripNoise → Prop} (hp : ∀ᵐ ω ∂shapeLaw 2, p ω) : ∀ᵐ q ∂P104.lam 2, p q.1 := by
  have e : (P104.lam 2).map Prod.fst = shapeLaw 2 := by rw [lam_eq]; exact graph_fst _ len_one
  rw [← e] at hp
  exact ae_of_ae_map measurable_fst.aemeasurable hp

theorem lam_circle : ∀ᵐ q ∂P104.lam 2, q.2 ∈ boundaryCircle := by
  rw [lam_eq]
  exact ae_graph _ (measurableSet_circle.preimage measurable_snd) (circ_one.mono fun ω k => lengthProbability_circle k)

theorem lint_J {z : Split} (hz : z ∈ positiveSplits) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F d ∂J 2 z = ∫⁻ q, F (thet 2 z q) ∂P104.lam 2 := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine
  have hs := total_pos hz
  have m1 : Measurable fun p : RootedState => F (p, boundaryLabel p.1.2.2 p.2 (z.1 / total z)) := hF.comp (measurable_mark _)
  have m2 := measurable_graph (lenOf id measurable_id)
  have m3 := measurable_graph (lenOf (smp 2 1) (measurable_smp 1))
  have m4 : Measurable fun d : DiskState => ∫⁻ x, F (x, boundaryLabel x.1.2.2 x.2 (z.1 / total z)) ∂((lenOf id measurable_id d).map (Prod.mk d)) :=
    (Measure.measurable_lintegral m1).comp m2
  have m5 : Measurable fun q : StripNoise × ℂ => F (thet 2 z q) := hF.comp (measurable_thet z)
  show ∫⁻ d, F d ∂(sampledRootLaw 2 (total z)).map _ = _
  rw [lintegral_map hF (measurable_mark _), sampled_eq, Measure.lintegral_bind m2.aemeasurable m1.aemeasurable]
  unfold diskLaw
  rw [lintegral_map m4 (P88.measurable_state 2 _), lam_eq,
    Measure.lintegral_bind m3.aemeasurable m5.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [goodW_ae hA] with ω H
  rw [lintegral_map m1 measurable_prodMk_left, lintegral_map m5 measurable_prodMk_left, lenOf_apply, lenOf_apply]
  have e : lengthProbability ((smp 2 (total z) ω).2.2 : Measure ℂ) = lengthProbability ((smp 2 1 ω).2.2 : Measure ℂ) := by
    rw [H.len hAF hs, P104.lenProb_smul (P104.exp_ne _).1 (P104.exp_ne _).2]
  rw [← e]; rfl

/-! ### The canonical field of a sample, and continuity in the split -/

theorem canon_thet (hAF : ∀ k ∈ A, Fine k) {z : Split} (hz : z ∈ positiveSplits) {q : StripNoise × ℂ} (H : GoodW A q.1) (hx : q.2 ∈ boundaryCircle) :
    GoodD (thet 2 z q) ∧ canonD 2 (thet 2 z q) = IGBlueprint.shift (canon 2 (S05.unitField 2 (smp 2 1 q.1)) ((smp 2 1 q.1).2.1 : Measure ℂ)
      (boundaryLabel (smp 2 1 q.1).2.2 q.2 (z.1 / total z))) (Real.log (total z)) := by
  have hs := total_pos hz
  have hy := (P104.thet_facts hz (H.circ hAF hs) hx).1
  have e1 : (thet 2 z q).2 = boundaryLabel (smp 2 1 q.1).2.2 q.2 (z.1 / total z) := by
    show boundaryLabel _ _ _ = _
    rw [H.len hAF hs, P104.label_smul (P104.exp_ne _).1 (P104.exp_ne _).2]
  have ha : P104.area (thet 2 z q) = AM (ofStrip 2 (S04.diskField 2 (total z) q.1)) := state_area (hAF _ (H.mem _ hs))
  refine ⟨⟨hy, by rw [ha]; exact AM_ball _, by rw [ha]; exact AM_ne (hAF _ (H.mem _ hs))⟩, ?_⟩
  have e2 : P104.area (thet 2 z q) = _ := H.area hAF hs
  have e3 : S05.unitField 2 (thet 2 z q).1.1 = IGBlueprint.shift (S05.unitField 2 (smp 2 1 q.1)) (Real.log (total z)) := by
    show S05.unitField 2 (diskState 2 (S04.diskField 2 (total z) q.1)) = _
    rw [P104.unit_eq rfl, H.sh _ hs, unit_shift]
    congr 1; exact (P104.unit_eq rfl).symm
  unfold P104.canonD
  rw [e3, P104.canon_shift 2 _ _ hy, e2, P104.canon_smul 2 _ _ _ (P104.exp_ne _).1 (P104.exp_ne _).2, e1]

/-- **The kernel is continuous in the split** on the continuous tests. -/
theorem jInt_cont (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : ContinuousOn (jInt 2 (ctest 2 Φ)) positiveSplits := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine
  have := lam_prob
  intro z hz
  refine tendsto_of_seq_tendsto fun w hw => ?_
  obtain ⟨hw1, hw2⟩ := tendsto_nhdsWithin_iff.1 hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hw2
  rw [← tendsto_add_atTop_iff_nat N]
  have hwn : ∀ n, w (n + N) ∈ positiveSplits := fun n => hN _ (Nat.le_add_left N n)
  have hw3 : Tendsto (fun n => w (n + N)) atTop (𝓝 z) := (tendsto_add_atTop_iff_nat N).2 hw1
  have hm := P104.measurable_ctest 2 Φ
  have e : ∀ n, (jInt 2 (ctest 2 Φ) ∘ w) (n + N) = ∫⁻ q, ctest 2 Φ (thet 2 (w (n + N)) q) ∂P104.lam 2 := fun n => lint_J (hwn n) hm
  show Tendsto (fun n => (jInt 2 (ctest 2 Φ) ∘ w) (n + N)) atTop (𝓝 (∫⁻ d, _ ∂_))
  simp only [e]
  rw [lint_J hz hm]
  refine tendsto_lintegral_of_dominated_convergence' (fun _ => (nndist Φ 0 : ℝ≥0∞)) (fun n => (hm.comp (measurable_thet _)).aemeasurable)
    (fun n => .of_forall fun q => P104.ctest_le 2 Φ _) (by rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)) ?_
  filter_upwards [lam_circle, lam_fst (goodW_ae hA)] with q hx H
  obtain ⟨a1, a2⟩ := canon_thet hAF hz H hx
  have b := fun n => canon_thet hAF (hwn n) H hx
  have c1 : ctest 2 Φ (thet 2 z q) = Φ (pairJ hWin (canonD 2 (thet 2 z q))) := ite_eq_left a1
  have c2 : ∀ n, ctest 2 Φ (thet 2 (w (n + N)) q) = Φ (pairJ hWin (canonD 2 (thet 2 (w (n + N)) q))) := fun n => ite_eq_left (b n).1
  simp only [c1, c2]
  refine ENNReal.tendsto_coe.2 ((Φ.continuous.tendsto _).comp (P104.pairJ_tendsto fun φ => ?_))
  rw [a2]; simp only [(b _).2, S03F1.shift_eval]
  have ht : Tendsto (fun n => total (w (n + N))) atTop (𝓝 (total z)) := ((continuous_fst.tendsto z).comp hw3).add ((continuous_snd.tendsto z).comp hw3)
  have hy : Tendsto (fun n => boundaryLabel ((smp 2 1 q.1).2.2 : Measure ℂ) q.2 ((w (n + N)).1 / total (w (n + N)))) atTop
      (𝓝 (boundaryLabel ((smp 2 1 q.1).2.2 : Measure ℂ) q.2 (z.1 / total z))) :=
    ((label_cont one_pos (H.circ hAF one_pos) hx).tendsto _).comp (((continuous_fst.tendsto z).comp hw3).div ht (total_pos hz).ne')
  have ha : ((smp 2 1 q.1).2.1 : Measure ℂ) = AM (ofStrip 2 (S04.diskField 2 1 q.1)) := state_area (hAF _ (H.mem 1 one_pos))
  refine (P104.canon_mark 2 _ (by rw [ha]; exact AM_ne (hAF _ (H.mem 1 one_pos))) (by rw [ha]; exact AM_ball _) (fun n => label_mem _ hx _) (label_mem _ hx _) hy φ).add ?_
  exact ((ht.log (total_pos hz).ne')).mul_const _

end CriticalFK.P470
