import CriticalFK.P766JPlan
import CriticalFK.P472Split
import CriticalFK.P475Near

/-! Copy of `P856Inner` for the path `jumpReadout` (P766).
P856, part 1: the frozen path at a passage; the readouts of a disk with a fresh field depend only on its canonical field and its split. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P856
open CriticalFK.P470
open S05 S07 S11 S44 P470
open P104 (cn ctest GoodD jInt model)
open F04 (positiveQuadrant)
open LQGMetric (CoordJ)

/-! ### The frozen path -/

/-- The lengths at the passage, read from the frozen path. -/
def V (a : Bool) (r : ℝ) (p : LengthPath) : Split := p.val (hit a r p).toNNReal

variable {a : Bool} {r : ℝ}

theorem measurable_V : Measurable (V a r) := P104.measurable_eval measurable_id (measurable_hit a r).ennreal_toNNReal

theorem fr_val (v : LengthPath) (t : ℝ≥0) : (fr a r v).val t = v.val (min t (hit a r v).toNNReal) := by
  unfold fr
  rcases lt_or_ge t (hit a r v).toNNReal with h | h
  · rw [glueL_lt h, min_eq_left h.le]
  · rw [glueL_ge h, min_eq_right h]; rfl

theorem measurable_fr : Measurable (fr a r) := by
  refine measurable_lp fun t => ?_
  simp only [fr_val]
  exact P104.measurable_eval measurable_id (measurable_const.min (measurable_hit a r).ennreal_toNNReal)

theorem fr_agree {v : LengthPath} {e : ℝ≥0} (h : hit a r v = e) : Agree e v (fr a r v) := fun s hs => by
  rw [fr_val, h, ENNReal.toNNReal_coe, min_eq_left hs]

theorem V_fr {v : LengthPath} {e : ℝ≥0} (h : hit a r v = e) : V a r (fr a r v) = v.val e := by
  have h1 : hit a r (fr a r v) = e := hit_eq.2 ((hit_eq.1 h).agree (fr_agree h))
  unfold V
  rw [h1, ENNReal.toNNReal_coe, ← fr_agree h e le_rfl]

theorem fr_stable {v v' : LengthPath} {e : ℝ≥0} (h : hit a r v = e) (k : Agree e v v') : fr a r v' = fr a r v := by
  have h1 : hit a r v' = e := hit_eq.2 ((hit_eq.1 h).agree k)
  refine Subtype.ext (funext fun t => ?_)
  rw [fr_val, fr_val, h, h1, ENNReal.toNNReal_coe]
  exact (k _ (min_le_right _ _)).symm

/-! ### Fresh fields -/

/-- **The readouts with a fresh field depend only on the canonical field and the split.** -/
theorem mob (M : Mobius) {d : MarkedD} {v : Split} (hv : v ∈ positiveQuadrant) (D : DOK d) (S : HasSplit d v)
    (R : ∀ᵐ k ∂levelLaw 0, RawOK (cF (d, k)) d (gE (d, k))) {G : Rd → ℝ≥0∞}
    (hG : AEMeasurable (fun k => G (rd0 v d (gE (d, k)))) (levelLaw 0)) :
    ∫⁻ k, G (rd0 v d (gE (d, k))) ∂levelLaw 0 = ∫⁻ k, G (rd0 v (model 2 (cn 2 d, v)) (gE (model 2 (cn 2 d, v), k))) ∂levelLaw 0 := by
  obtain ⟨A, hA⟩ := M d v hv D S
  have e : (fun k => G (rd0 v d (gE (d, k)))) =ᵐ[levelLaw 0]
      fun k => G (rd0 v (model 2 (cn 2 d, v)) (gE (model 2 (cn 2 d, v), P231.mv A k))) := by
    filter_upwards [hA, R] with k h1 h2
    exact congrArg G (h1 h2 v)
  have s : StandardBorelSpace (Fld dWin) := LQGMetric.standardBorelSpace_distOn _
  have m := P475.measurable_mv A
  have h1 := aem_map_of (μ := levelLaw 0) (Sep.of (Fld dWin)) m.aemeasurable
    (f := fun k => G (rd0 v (model 2 (cn 2 d, v)) (gE (model 2 (cn 2 d, v), k)))) (hG.congr e)
  rw [lintegral_congr_ae e, ← lintegral_map' h1 m.aemeasurable, P475.mv_law]

theorem ae_split {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ d ∂J 2 z, HasSplit d z := by
  filter_upwards [P472.J_split hz] with d hd
  have h1 := congrArg Prod.fst hd.2
  have h2 := congrArg Prod.snd hd.2
  change (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal = z.1 at h1
  change ((d.1.1.2.2 : Measure ℂ) univ).toReal - (S04.arcMeasure (d.1.1.2.2 : Measure ℂ) d.1.2 d.2 univ).toReal = z.2 at h2
  refine ⟨h1, ?_⟩
  unfold S05.total
  linarith

theorem ae_goodD {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ d ∂J 2 z, GoodD d := by
  obtain ⟨A, hAm, hAF, -, hA⟩ := exists_fine
  exact (parent_ae hAm hAF hA hz).mono fun d h => parent_good hAF h

/-- The readouts from the start are the raw readouts. -/
theorem rd_zero {z : ℝ × ℝ} {w : MarkedD × Fld dWin} (S : Smp z w) : rd (ex w) 0 = rd0 z w.1 (gE w) := by
  have h0 : (pinchRun 2 w.1 (gE w)).lengths.val 0 = z := S.pok.start
  have h1 := rawLen_good S.good S.raw
  rw [h0] at h1
  unfold rd rd0
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · show shiftL (pinchRun 2 w.1 (gE w)).lengths 0 = rawLen z w.1 (gE w)
    rw [h1]
    exact Subtype.ext (funext fun t => by rw [shiftL_val, zero_add])
  · funext q G
    simp only [zero_add]; rfl
  · funext t Φ
    simp only [zero_add]; rfl
  · funext t
    simp only [zero_add]; rfl

/-- The remaining disk at the passage. -/
theorem post_cS {z : ℝ × ℝ} {w : MarkedD × Fld dWin} (S : Smp z w) {e : ℝ≥0} (h : hit a r (Ln w) = e) (hl : (e : ℝ≥0∞) < (ex w).lifetime)
    (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    postValue (ex w) (hit a r (Ln w)).toNNReal (ctest 2 Φ) = Φ (LQGMetric.pairJ hWin (cn 2 (cS a r w))) := by
  have h2 : ((hit a r (Ln w)).toNNReal : ℝ≥0∞) < duration 2 w.1 (gE w) := by rw [h, ENNReal.toNNReal_coe]; exact hl
  exact post_ctest S.raw h2 Φ

/-- **A sample from its start**, in terms of the canonical field of the disk. -/
theorem back (H : Hyp) (M : Mobius) {v : ℝ × ℝ} (T : Typ v) {G : Rd → ℝ≥0∞} (hG : AEMeasurable (fun w => G (rd (ex w) 0)) (sL v)) :
    ∫⁻ w, G (rd (ex w) 0) ∂sL v =
      ∫⁻ d, ∫⁻ k, G (rd0 v (model 2 (cn 2 d, v)) (gE (model 2 (cn 2 d, v), k))) ∂levelLaw 0 ∂J 2 v := by
  have := J_prob T.pos
  have hS := H.ae_smp T
  have e : (fun w => G (rd (ex w) 0)) =ᵐ[sL v] fun w => G (rd0 v w.1 (gE w)) := hS.mono fun w S => congrArg G (rd_zero S)
  have m := hG.congr e
  rw [lintegral_congr_ae e]
  change AEMeasurable _ ((J 2 v).prod (levelLaw 0)) at m
  change ∀ᵐ w ∂(J 2 v).prod (levelLaw 0), _ at hS
  refine (lintegral_prod _ m).trans (lintegral_congr_ae ?_)
  filter_upwards [ae_dok T.pos, ae_split T.pos, Measure.ae_ae_of_ae_prod hS, Measure.ae_ae_of_ae_prod m.ae_eq_mk] with d h1 h2 h3 h4
  exact mob M T.pos h1 h2 (h3.mono fun k S => S.raw) ⟨_, m.measurable_mk.comp measurable_prodMk_left, h4⟩

end CriticalFK.P766.J.P856
