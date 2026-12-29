import CriticalFK.P766JStops
import CriticalFK.P472Real
import CriticalFK.P766JRem
import CriticalFK.P155Push

/-! Copy of `P858Nice` for the path `jumpReadout` (P766).
P858: what is used of one exploration, and the passage of almost sure facts from the samples `sL z` to the law `S44.cutLaw z`. The sigma-algebra
of `S05.Geometry` does not see all coordinates, so a fact which is not measurable passes only up to `P114.Same` (the branch reads no more). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P858
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P100 (state)
open P104 (cn ctest rd model)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ pairJ pairJInv)

/-- The exploration of a good sample. -/
def Nice (e : E) : Prop := ∃ (h : HField) (d : MarkedD) (g : Geometry), Good h d g ∧ P158.Fine d.1.1 ∧ e = pinchRun 2 d g

theorem Nice.pos {e : E} (H : Nice e) {t : ℝ≥0} (ht : Survives e t) : e.lengths.val t ∈ positiveSplits := by
  obtain ⟨h, d, g, G, -, rfl⟩ := H
  exact G.reg.2.2.2.1 t ht

theorem Nice.alive {e : E} (H : Nice e) {t : ℝ≥0} (ht : e.lengths.val t ∈ positiveSplits) : Survives e t := by
  obtain ⟨h, d, g, G, -, rfl⟩ := H
  by_contra hc
  have h2 := G.reg.2.2.2.2.2.1 t (not_lt.1 hc)
  change (pinchRun 2 d g).lengths.val t = 0 at h2
  rw [h2] at ht; exact lt_irrefl _ ht.1

theorem rd_run {d : MarkedD} {g : Geometry} {t : ℝ≥0} (ht : Survives (pinchRun 2 d g) t) :
    P104.rd 2 (pinchRun 2 d g) t = pairJ hWin (cn 2 (state 2 d g (completeAt 2 d g t))) := by
  unfold P104.rd
  have e : (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left ht
  rw [e]; rfl

theorem Nice.test {e : E} (H : Nice e) {t : ℝ≥0} (ht : Survives e t) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : postValue e t (ctest 2 Φ) = Φ (P104.rd 2 e t) := by
  obtain ⟨h, d, g, G, F, rfl⟩ := H
  rw [rd_run ht]; exact post_ctest (G.raw F) ht Φ

/-- The canonical field of the remaining disk is continuous from the right. -/
theorem Nice.right {e : E} (H : Nice e) {t : ℝ≥0} (ht : Survives e t) :
    Tendsto (fun N => P104.rd 2 e (P114.up N t)) atTop (𝓝 (P104.rd 2 e t)) := by
  obtain ⟨h, d, g, G, F, rfl⟩ := H
  have R := G.raw F
  have h0 : (t : ℝ≥0∞) < duration 2 d g := ht
  have h1 : ∀ᶠ n in atTop, (P114.up n t : ℝ≥0∞) < duration 2 d g := ((ENNReal.continuous_coe.tendsto t).comp (P114.tendsto_up t)).eventually (gt_mem_nhds h0)
  let sn : ℕ → ℝ≥0 := fun n => if (P114.up n t : ℝ≥0∞) < duration 2 d g then P114.up n t else t
  have e1 : ∀ᶠ n in atTop, P114.up n t = sn n := h1.mono fun n hn => (ite_eq_left hn).symm
  have l1 : ∀ n, t ≤ sn n := fun n => by simp only [sn]; split_ifs; exacts [(P114.lt_up n t).le, le_rfl]
  have l2 : ∀ n, (sn n : ℝ≥0∞) < duration 2 d g := fun n => by simp only [sn]; split_ifs with hn; exacts [hn, h0]
  have h2 := P104.completeAt_tendsto ((P114.tendsto_up t).congr' e1) l1 h0 l2
  have h5 := P104.pairJ_tendsto fun φ => cn_tendsto R.marks R.fin R.fine h2 (fun n => P103.completeAt_mono 2 d g (l1 n) (l2 n)) φ
  rw [rd_run ht]
  refine h5.congr' ?_
  filter_upwards [e1] with n hn
  rw [hn, rd_run (l2 n)]

/-- The remaining disk is a function of its canonical field and its split, for invariant tests. -/
theorem Nice.represent {e : E} (H : Nice e) {B : Set HField} (hBF : ∀ k ∈ B, Fine k) {t : ℝ≥0} (ht : Survives e t)
    (hW : pairJInv hWin (P104.rd 2 e t) ∈ B) (hraw : remSplit e t = e.lengths.val t) {F : MarkedD → ℝ≥0∞} (hF : MarkInvariant 2 F) :
    postValue e t F = F (model 2 (pairJInv hWin (P104.rd 2 e t), e.lengths.val t)) := by
  obtain ⟨h, d, g, G, hf, rfl⟩ := H
  have R := G.raw hf
  set s := completeAt 2 d g t with hsdef
  obtain ⟨m1, -, -, m4, m5⟩ := P229.state_marks R.marks R.fin.gen s
  have hd : (state 2 d g s).1.1 = S04.diskState 2 (chg 2 quantumStrip (componentChart (targetComponent d g s) ∘ S04.compactify) (S05.unitField 2 d.1.1)) := rfl
  have ec : cn 2 (state 2 d g s) = P104.canonD 2 (state 2 d g s) := by unfold P104.cn P104.canonD; rw [P104.mk1_eq m1]
  rw [rd_run ht, LQGMetric.pairJInv_pairJ] at hW ⊢
  rw [ec] at hW ⊢
  obtain ⟨A, k1, -⟩ := P104.canon_moved hd m1
  have hfine := (fine_moved A _).1 (hBF _ (k1 ▸ hW))
  have hl : (pinchRun 2 d g).lengths.val t = ownSplit (state 2 d g s) := by
    rw [← hraw, rem_run ht]; unfold gs; exact ite_eq_left (show FineD (state 2 d g s).1.1 from hfine)
  have hp : postValue (pinchRun 2 d g) t F = F (state 2 d g s) := by
    unfold postValue
    have e : (pinchRun 2 d g).remaining t = some (stateAt 2 d g (completeAt 2 d g t)) := ite_eq_left ht
    rw [e]; rfl
  rw [hp]
  refine (rep hd hfine m4 m1 m5 ?_ ?_).2 F hF
  · rw [hl]; rfl
  · rw [hl]
    show _ = (splitAt 2 d g s).1 + (splitAt 2 d g s).2
    unfold splitAt
    exact (add_sub_cancel _ _).symm

theorem Nice.post {e : E} (H : Nice e) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (t : ℝ≥0) :
    Tendsto (fun N => postValue e (P114.up N t) (ctest 2 Φ)) atTop (𝓝 (postValue e t (ctest 2 Φ))) := by
  obtain ⟨h, d, g, G, F, rfl⟩ := H
  exact post_right (G.raw F) Φ (P114.tendsto_up t) fun N => (P114.lt_up N t).le

/-! ### From the samples to the law of the cuts -/

/-- The branch with the path of the jumps reads only the coordinates of `P114.Same`. -/
theorem same_read {d : MarkedD} {g g' : Geometry} (h : P114.Same g g') : cutReadout 2 (d, g) = cutReadout 2 (d, g') := by
  obtain ⟨a, b, c, e⟩ := h
  cases g; cases g'
  simp only at a b c e
  subst a b c e
  rfl

theorem steady_ae {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ p ∂S44.cutLaw z, Steady p.2 := by
  have := critLaw_prob
  have := J_prob hz
  have h1 : ∀ᵐ g ∂critLaw, Steady g := S44.ae_critLaw measurableSet_steady.nullMeasurableSet (ae_of_all _ steady_crit)
  exact (Measure.quasiMeasurePreserving_snd (μ := J 2 z) (ν := critLaw)).ae h1

theorem sep_std (Y : Type) [MeasurableSpace Y] (_ : StandardBorelSpace Y) : Sep Y := Sep.of Y

/-- **An almost sure fact on the samples holds for almost every cut**, up to the coordinates which the branch does not read. -/
theorem ae_cut (H : Hyp) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) {P : CutSample → Prop} (h : ∀ᵐ w ∂sL z, P (S44.signedSample 0 w)) :
    ∀ᵐ p ∂S44.cutLaw z, ∃ g₀, P114.Same p.2 g₀ ∧ P (p.1, g₀) := by
  have s1 : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have s2 : StandardBorelSpace MarkedD := P155.marked_standard
  have s3 : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have := J_prob hz
  have hfin : IsFiniteMeasure (sL z) := by
    show IsFiniteMeasure ((J 2 z).prod (levelLaw 0)); infer_instance
  obtain ⟨m, e⟩ := H.trans.2.2 z hz 0
  let q : CutSample → MarkedD × (ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) := fun p => (p.1, P472.rds p.2)
  have mq : Measurable q := measurable_fst.prodMk (P472.rds_meas.comp measurable_snd)
  have hs := steady_ae hz
  rw [← e] at hs
  have h1 : ∀ᵐ w ∂sL z, (fun y => ∃ p₀ : CutSample, q p₀ = y ∧ Steady p₀.2 ∧ P p₀) ((q ∘ S44.signedSample 0) w) := by
    filter_upwards [h, ae_of_ae_map m hs] with w a b
    exact ⟨_, rfl, b, a⟩
  have i1 : StandardBorelSpace (ℝ≥0 × ℝ≥0) := inferInstance
  have i2 : StandardBorelSpace (ℕ × (ℝ≥0 × ℝ≥0)) := inferInstance
  have i3 : StandardBorelSpace (ℝ × ℕ × (ℝ≥0 × ℝ≥0)) := inferInstance
  have i4 : StandardBorelSpace (ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) := inferInstance
  have i5 : StandardBorelSpace (ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) := inferInstance
  have i6 : StandardBorelSpace (ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) := @StandardBorelSpace.pi_countable ℕ _ _ _ fun _ => i5
  have hY : Sep (MarkedD × (ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0))) := (sep_std MarkedD s2).prod (sep_std _ i6)
  have h2 := ae_map_of hY (mq.comp_aemeasurable m) (p := fun y => ∃ p₀ : CutSample, q p₀ = y ∧ Steady p₀.2 ∧ P p₀) h1
  rw [← AEMeasurable.map_map_of_aemeasurable mq.aemeasurable m, e] at h2
  rw [e] at hs
  filter_upwards [ae_of_ae_map mq.aemeasurable h2, hs] with p ⟨p₀, a, b, c⟩ d
  have a1 : p₀.1 = p.1 := congrArg (fun y : MarkedD × (ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) => y.1) a
  exact ⟨p₀.2, P472.same_of_rds (congrArg (fun y : MarkedD × (ℕ → ℂ × ℝ × ℝ × ℕ × (ℝ≥0 × ℝ≥0)) => y.2) a).symm d b, by rw [← a1]; exact c⟩

theorem ae_nice (H : Hyp) {z : ℝ × ℝ} (T : Typ z) {R : E → Prop} (hR : ∀ᵐ w ∂sL z, R (ex w)) :
    ∀ᵐ p ∂S44.cutLaw z, Nice (cutReadout 2 p).exploration ∧ R (cutReadout 2 p).exploration := by
  have h := ae_cut H T.pos (P := fun p => Nice (cutReadout 2 p).exploration ∧ R (cutReadout 2 p).exploration) (by
    filter_upwards [H.ae_smp T, hR] with w S h
    exact ⟨⟨_, _, _, S.good, S.dok.fine, rfl⟩, h⟩)
  filter_upwards [h] with p ⟨g₀, a, b⟩
  have e : cutReadout 2 p = cutReadout 2 (p.1, g₀) := same_read a
  rw [e]; exact b

end CriticalFK.P766.J.P858
