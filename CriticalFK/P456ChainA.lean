import CriticalFK.P456SysF
import CriticalFK.P456SysD
import MoT.S04J1

/-! # P456. The chain of the beads of the bridge has the law of the free chain -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open S42 (Masses IsChainKernel IsBeadKernel IsBridge IsCauchySide bridgeLaw lens freeChain)
open MoT (pointMeasure poissonSeq lab Chain RawChain)
open MoT.POIA (nexp nexp_add nexp_le_one nexp_zero measurable_nexp)

variable {n1 n3 : ℝ → ℝ → ℝ≥0∞} {c : ℝ} {u : ℝ} {r : ℕ → Option X3}

/-! ## Change of the labels -/

lemma upTo_eq (u : ℝ) (r : ℕ → Option X3) : (S41.upTo u r : ℕ → Option X3) = fun n => (r n).bind fun z => if z.1 ≤ u then some z else none := by
  funext n
  unfold S41.upTo
  cases h : r n with
  | none => simp
  | some z =>
    have : lab r n = z.1 := by simp [lab, h]
    rw [this]; rfl

lemma meas_up : Measurable fun p : ℝ × (ℕ → Option X3) => (S41.upTo p.1 p.2 : ℕ → Option X3) := by
  simp only [upTo_eq]
  refine measurable_pi_iff.2 fun n => ?_
  exact measurable_bind ((measurable_pi_apply n).comp measurable_snd) (f := fun (p : ℝ × (ℕ → Option X3)) (z : X3) => if z.1 ≤ p.1 then some z else none)
    (.ite (measurableSet_le (by fun_prop) (by fun_prop)) (MoT.S06P1B.measurable_some'.comp measurable_snd) measurable_const)

/-- Two lists with the same marks at the same places and the same order of the labels. -/
lemma mk_congr {r s : ℕ → Option X3} (h1 : ∀ n, (r n).map Prod.snd = (s n).map Prod.snd)
    (h2 : ∀ m n z w z' w', r m = some z → r n = some w → s m = some z' → s n = some w' → (z.1 < w.1 ↔ z'.1 < w'.1)) : mk' r = mk' s := by
  have hi : ∀ n, (r n).isSome ↔ (s n).isSome := fun n => by
    have := congrArg Option.isSome (h1 n); simpa using this
  refine Quotient.sound ⟨⟨fun n => ⟨n.1, (hi _).1 n.2⟩, fun n => ⟨n.1, (hi _).2 n.2⟩, fun _ => rfl, fun _ => rfl⟩, fun n => ?_, fun n m => ?_⟩
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ((hi _).1 n.2)
    have := h1 n
    rw [hz, hw] at this
    simp only [Equiv.coe_fn_mk, hz, hw, Option.get_some]
    simpa using this
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.1 ((hi _).1 n.2)
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 ((hi _).1 m.2)
    simp only [Equiv.coe_fn_mk, hz, hz', hw, hw', Option.get_some]
    exact h2 _ _ _ _ _ _ hz hw hz' hw'

lemma Gl.tB_lt_iff (h : Gl r) {m n : ℕ} {z w : X3} (hz : r m = some z) (hw : r n = some w) :
    tB 0 (pointMeasure r) z.1 < tB 0 (pointMeasure r) w.1 ↔ z.1 < w.1 := by
  have key : ∀ {m n : ℕ} {z w : X3}, r m = some z → r n = some w → z.1 < w.1 → tB 0 (pointMeasure r) z.1 < tB 0 (pointMeasure r) w.1 := by
    intro m n z w hz hw hl
    rw [h.tB_add hz hl]
    have h1 := (h.pos m z hz).2.2
    have h2 : 0 ≤ tB z.1 (pointMeasure r) w.1 := ENNReal.toReal_nonneg
    linarith
  refine ⟨fun hl => ?_, key hz hw⟩
  rcases lt_trichotomy z.1 w.1 with h1 | h1 | h1
  · exact h1
  · rw [h1] at hl; exact absurd hl (lt_irrefl _)
  · exact absurd hl (key hw hz h1).not_gt

lemma Gl.mk_fl (h : Gl r) (u : ℝ) : mk' (S41.upTo u r) = mk' (fl u r) := by
  rw [upTo_eq]
  refine mk_congr (fun n => ?_) fun m n z w z' w' h1 h2 h3 h4 => ?_
  · unfold fl
    cases hz : r n with
    | none => rfl
    | some z => simp only [Option.bind_some]; split_ifs <;> rfl
  · obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨b, hb, hb'⟩ := Option.bind_eq_some_iff.1 h2
    unfold fl at h3 h4
    rw [ha] at h3
    rw [hb] at h4
    simp only [Option.bind_some] at h3 h4
    split_ifs at ha' hb' h3 h4
    cases ha'; cases hb'; cases h3; cases h4
    exact (h.tB_lt_iff ha hb).symm

/-- The total lengths of a point measure. -/
def Le (N : Measure X3) : ℝ × ℝ := ((∫⁻ z, ENNReal.ofReal z.2.1 ∂N).toReal, Tr N)
lemma meas_Le : Measurable Le := ((Measure.measurable_lintegral (by fun_prop)).ennreal_toReal).prodMk meas_Tr

lemma lens_eq (r : ℕ → Option X3) : lens r = Le (pointMeasure r) := by
  unfold S42.lens S42.outer S42.trunk Le Tr
  rw [MoT.S04J0.lintegral_pointMeasure r (f := fun z : X3 => ENNReal.ofReal z.2.1) (by fun_prop),
    MoT.S04J0.lintegral_pointMeasure r (f := fun z : X3 => ENNReal.ofReal z.2.2) (by fun_prop)]

lemma lens_fl (u : ℝ) (r : ℕ → Option X3) : lens (S41.upTo u r) = lens (fl u r) := by
  have h : ∀ n, ∀ f : ℝ × ℝ → ℝ≥0∞, ((S41.upTo u r : ℕ → Option X3) n).elim 0 (fun p => f p.2) = (fl u r n).elim 0 fun p => f p.2 := fun n f => by
    rw [upTo_eq]; unfold fl
    beta_reduce
    cases hz : r n with
    | none => rfl
    | some z => simp only [Option.bind_some]; split_ifs <;> rfl
  unfold S42.lens S42.outer S42.trunk
  exact Prod.ext (congrArg ENNReal.toReal (tsum_congr fun n => h n fun p => ENNReal.ofReal p.1)) (congrArg ENNReal.toReal (tsum_congr fun n => h n fun p => ENNReal.ofReal p.2))

/-- The weight in terms of the lengths. -/
lemma wt_Le {N : Measure X3} (hp : ∀ᵐ z ∂N, 0 ≤ z.2.1 ∧ 0 ≤ z.2.2) (hf : ∫⁻ z, lin z.2 ∂N ≠ ⊤) : wt N = ex2 1 1 (Le N) := by
  have m1 : Measurable fun z : X3 => ENNReal.ofReal z.2.1 := by fun_prop
  have e : ∫⁻ z, lin z.2 ∂N = ∫⁻ z, ENNReal.ofReal z.2.1 ∂N + ∫⁻ z, ENNReal.ofReal z.2.2 ∂N := by
    rw [← lintegral_add_left m1]
    exact lintegral_congr_ae (hp.mono fun z hz => ENNReal.ofReal_add hz.1 hz.2)
  rw [e] at hf
  obtain ⟨f1, f2⟩ := ENNReal.add_ne_top.1 hf
  rw [wt, MoT.POIA.nexp_of_ne_top (by rw [e]; exact hf), e, ENNReal.toReal_add f1 f2, ex2, Le, Tr]
  simp

lemma Gl.wt_Le (h : Gl r) (u : ℝ) : wt (pointMeasure (fl u r)) = ex2 1 1 (Le (pointMeasure (fl u r))) := by
  have ml : Measurable fun z : X3 => lin z.2 := meas_lin.comp measurable_snd
  have a1 : MeasurableSet {z : X3 | 0 ≤ z.2.1} := measurableSet_le measurable_const (by fun_prop)
  have a2 : MeasurableSet {z : X3 | 0 ≤ z.2.2} := measurableSet_le measurable_const (by fun_prop)
  refine P456.wt_Le ((ae_pm (a1.inter a2)).2 fun n z hz => ?_) ?_
  · unfold fl at hz
    obtain ⟨w, hw, hw'⟩ := Option.bind_eq_some_iff.1 hz
    split_ifs at hw' with hu
    cases hw'
    exact ⟨(h.pos n w hw).2.1.le, (h.pos n w hw).2.2.le⟩
  · rw [lint_fl h u (g := fun z => lin z.2) ml, Kk_eq h.nice]
    exact (h.fin u).ne

/-- Integrals over the free chain. -/
lemma lint_free (hm : Masses n1 n3 c) {G : ℝ × ℝ → ℝ≥0∞} {F : Ch → ℝ≥0∞} (hG : Measurable G) (hF : Measurable F) :
    ∫⁻ r, G (lens r) * F (Chain.mk r) ∂freeChain n3 =
      ∫⁻ u in Ioi (0 : ℝ), ∫⁻ r, G (Le (pointMeasure (fl u r))) * F (mk' (fl u r)) ∂Pq n3 := by
  have m0 : Measurable fun r : ℕ → Option X3 => G (lens r) * F (mk' r) := by
    simp only [lens_eq]
    exact (hG.comp (meas_Le.comp mpm)).mul (hF.comp meas_mk')
  have hd : freeChain n3 = ((volume.restrict (Ioi (0 : ℝ))).prod (Pq n3)).map fun p : ℝ × (ℕ → Option X3) => (S41.upTo p.1 p.2 : ℕ → Option X3) := rfl
  have m1 : Measurable fun p : ℝ × (ℕ → Option X3) => G (lens (S41.upTo p.1 p.2)) * F (mk' (S41.upTo p.1 p.2)) := m0.comp meas_up
  have h1 : ∫⁻ r, G (lens r) * F (mk' r) ∂freeChain n3 = ∫⁻ p, G (lens (S41.upTo p.1 p.2)) * F (mk' (S41.upTo p.1 p.2)) ∂(volume.restrict (Ioi (0 : ℝ))).prod (Pq n3) := by
    rw [hd]; exact lintegral_map m0 meas_up
  refine h1.trans ((lintegral_prod _ m1.aemeasurable).trans (lintegral_congr fun u => lintegral_congr_ae ((ae_GL hm).mono fun r hr => ?_)))
  dsimp only
  rw [lens_fl, lens_eq, hr.mk_fl u]

end CriticalFK.P456
