import CriticalFK.P281Len
import MoT.S13XE
import MoT.S08IK
import MoT.S08LA

/-! P281, part C: `Q3_reflect_chain`. The chain with prescribed length of a bank is a function of the points of a Poisson process
which does not see the enumeration; a reflection of the beads (with the reversal `u ↦ 1 - u` of the labels for the turn) keeps the
intensity. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41

variable {γ : ℝ}

/-! ### Functions of lists -/

section Lists
variable {X Y Z : Type}

theorem measurable_elim₂ [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] [MeasurableSpace Z] (c : Z) {f : X × Y → Z}
    (hf : Measurable f) : Measurable fun q : Option X × Y => q.1.elim c fun x => f (x, q.2) := by
  have h1 : Measurable fun o : Option X => o.elim default id := S04J0.measurable_elim default measurable_id
  have h2 : Measurable fun o : Option X => o.elim False fun _ => True := S04J0.measurable_elim False measurable_const
  have h3 : MeasurableSet {q : Option X × Y | q.1.elim False fun _ => True} := measurableSet_setOfPred.2 (h2.comp measurable_fst)
  classical
  have h4 : Measurable fun q : Option X × Y => if q.1.elim False (fun _ => True) then f (q.1.elim default id, q.2) else c :=
    Measurable.ite h3 (hf.comp ((h1.comp measurable_fst).prodMk measurable_snd)) measurable_const
  refine cast (congrArg Measurable ?_) h4
  funext q
  obtain ⟨_ | x, y⟩ := q <;> simp

/-- A change of the entries. -/
theorem samePoints_elim (g : X → Option Y) {r s : ℕ → Option X} (h : Sk04.SamePoints r s) :
    Sk04.SamePoints (fun n => (r n).elim none g) (fun n => (s n).elim none g) := by
  obtain ⟨e, he⟩ := h
  have key : ∀ (n : {n // (r n).isSome}), r n = s (e n) := fun n => by
    rw [← Option.some_get n.2, he n, Option.some_get]
  have key' : ∀ (n : {n // (s n).isSome}), s n = r (e.symm n) := fun n => by rw [key (e.symm n), Equiv.apply_symm_apply]
  have up : ∀ (t : ℕ → Option X) n, ((t n).elim none g).isSome → (t n).isSome := fun t n h => by
    cases ht : t n with
    | none => rw [ht] at h; exact h
    | some x => rfl
  refine ⟨⟨fun n => ⟨(e ⟨n.1, up r _ n.2⟩).1, ?_⟩, fun n => ⟨(e.symm ⟨n.1, up s _ n.2⟩).1, ?_⟩, fun n => by simp, fun n => by simp⟩, fun n => ?_⟩
  · have h1 : ((r n.1).elim none g).isSome := n.2
    have h2 : r n.1 = s _ := key ⟨n.1, up r _ n.2⟩
    rw [h2] at h1; exact h1
  · have h1 : ((s n.1).elim none g).isSome := n.2
    have h2 : s n.1 = r _ := key' ⟨n.1, up s _ n.2⟩
    rw [h2] at h1; exact h1
  · simp only [Equiv.coe_fn_mk]
    congr 2
    exact key ⟨n.1, up r _ n.2⟩

theorem tsum_same (g : X → ℝ≥0∞) {r s : ℕ → Option X} (h : Sk04.SamePoints r s) :
    ∑' n, (r n).elim 0 g = ∑' n, (s n).elim 0 g := by
  obtain ⟨e, he⟩ := h
  have hs : ∀ t : ℕ → Option X, ∑' n, (t n).elim 0 g = ∑' n : {n // (t n).isSome}, (t n).elim 0 g := fun t =>
    (tsum_subtype_eq_of_support_subset (s := {n | (t n).isSome}) (f := fun n => (t n).elim 0 g) fun n hn => by
      show (t n).isSome
      cases h : t n with
      | none => exact absurd (by show (t n).elim 0 g = 0; rw [h]; rfl) hn
      | some x => rfl).symm
  rw [hs r, hs s, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  have : r n = s (e n) := by rw [← Option.some_get n.2, he n, Option.some_get]
  rw [this]

end Lists

/-! ### The chain up to 1, scaled, as a function of the list -/

/-- Length of the bank `s` of the beads up to 1. -/
def upLen (γ : ℝ) (s : Side) (r : RawChain HField) : ℝ≥0∞ :=
  ∑' n, (r n).elim 0 fun p => if p.1 ≤ 1 then len γ s p.2 else 0

/-- One entry of the scaled chain. -/
def cutE (a : ℝ) (p : ℝ × HField) : Option (ℝ × HField) := if p.1 ≤ 1 then some (p.1, IGBlueprint.shift p.2 a) else none

def amt (γ T : ℝ) (L : ℝ≥0∞) : ℝ := 2 / γ * Real.log (T / L.toReal)

theorem chainLen_up (γ : ℝ) (s : Side) (r : RawChain HField) : chainLen γ s (upTo 1 r) = upLen γ s r := by
  unfold chainLen upLen upTo lab
  refine tsum_congr fun n => ?_
  cases r n with
  | none => simp
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h]

theorem setChain_up (γ : ℝ) (s : Side) (T : ℝ) (r : RawChain HField) :
    setChainLen γ s T (upTo 1 r) = fun n => (r n).elim none (cutE (amt γ T (upLen γ s r))) := by
  unfold setChainLen
  rw [chainLen_up]
  funext n
  unfold RawChain.map upTo lab cutE amt
  cases r n with
  | none => simp
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h]

theorem measurable_upLen (γ : ℝ) (s : Side) : Measurable (upLen γ s) := by
  refine Measurable.tsum fun n => ?_
  refine (S04J0.measurable_elim 0 ?_).comp (measurable_pi_apply n)
  classical
  exact Measurable.ite (measurableSet_le measurable_fst measurable_const) ((measurable_len γ s).comp measurable_snd) measurable_const

theorem measurable_setChain (γ : ℝ) (s : Side) (T : ℝ) :
    Measurable fun r : RawChain HField => setChainLen γ s T (upTo 1 r) := by
  simp only [setChain_up]
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : (ℝ × HField) × ℝ => cutE q.2 q.1 := by
    unfold cutE
    classical
    refine Measurable.ite (measurableSet_le measurable_fst.fst measurable_const) (measurable_some.comp ?_) measurable_const
    exact measurable_fst.fst.prodMk (S08I.measurable_shiftBy measurable_fst.snd measurable_snd)
  have h2 : Measurable fun r : RawChain HField => amt γ T (upLen γ s r) :=
    measurable_const.mul (Real.measurable_log.comp (measurable_const.div (measurable_upLen γ s).ennreal_toReal))
  exact (measurable_elim₂ none h1).comp ((measurable_pi_apply n).prodMk h2)

/-- The integrand on the other side of the statement. -/
def Qs (γ b T : ℝ) (s : Side) (F : Chain (Bead γ) → ℝ≥0∞) (r : RawChain HField) : ℝ≥0∞ :=
  upLen γ s r ^ (-b) * F (plainBeads γ (setChainLen γ s T (upTo 1 r)))

theorem measurable_Qs {b T : ℝ} (s : Side) {F : Chain (Bead γ) → ℝ≥0∞} (hF : Measurable F) : Measurable (Qs γ b T s F) :=
  ((measurable_upLen γ s).pow_const _).mul (hF.comp ((measurable_plainBeads γ).comp (measurable_setChain γ s T)))

theorem Qs_same {b T : ℝ} (s : Side) (F : Chain (Bead γ) → ℝ≥0∞) (r r' : RawChain HField) (h : Sk04.SamePoints r r') :
    Qs γ b T s F r = Qs γ b T s F r' := by
  have h1 : upLen γ s r = upLen γ s r' := tsum_same _ h
  unfold Qs
  rw [h1, setChain_up, setChain_up, h1]
  congr 2
  exact S13X.plainBeads_inv γ _ _ (samePoints_elim _ h)

/-- Integrals against `chainBy`. -/
theorem lintegral_chainBy (γ W : ℝ) (s : Side) (T : ℝ) {G : RawChain HField → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ r, G r ∂chainBy γ W s T = ENNReal.ofReal (rate γ (γ ^ 2 - W) * T ^ (rate γ (γ ^ 2 - W) - 1)) *
      ∫⁻ r, upLen γ s r ^ (-rate γ (γ ^ 2 - W)) * G (setChainLen γ s T (upTo 1 r)) ∂chainLaw γ W := by
  unfold chainBy
  rw [lintegral_smul_measure, lintegral_map hG (measurable_setChain γ s T)]
  simp only [chainLen_up]
  exact congrArg _ (lintegral_withDensity_eq_lintegral_mul (chainLaw γ W) ((measurable_upLen γ s).pow_const (-rate γ (γ ^ 2 - W)))
    (hG.comp (measurable_setChain γ s T)))

/-! ### The intensity -/

theorem drift_pos (h : Near γ) : 0 < wedgeDrift γ (γ ^ 2 - chainWeight γ) := by
  have h0 := near_pos h
  unfold wedgeDrift chainWeight
  exact div_pos (by ring_nf; norm_num) h0

theorem sigma_bead {W : ℝ} (h : 0 < wedgeDrift γ W) : SigmaFinite (beadLaw γ W) := by
  have h1 : SigmaFinite (beadMeasure γ (wedgeDrift γ W)) := SRO3.sigmaFinite_bead γ h
  have e : beadMeasure γ (wedgeDrift γ W) = ENNReal.ofReal (wedgeDrift γ W) • beadLaw γ W := diskField_eq h.le
  have h2 : beadLaw γ W = (Real.toNNReal (wedgeDrift γ W))⁻¹ • beadMeasure γ (wedgeDrift γ W) := by
    rw [e]
    ext A _
    simp only [Measure.smul_apply, smul_eq_mul, ENNReal.smul_def]
    rw [← mul_assoc, ENNReal.coe_inv (Real.toNNReal_pos.2 h).ne', show ((wedgeDrift γ W).toNNReal : ℝ≥0∞) = ENNReal.ofReal _ from rfl,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 h).ne' ENNReal.ofReal_ne_top, one_mul]
  rw [h2]; infer_instance

/-- **The transfer**: a map of the points which keeps the intensity. -/
theorem transfer {W : ℝ} (hW : 0 < wedgeDrift γ (γ ^ 2 - W)) {Φ : ℝ × HField → ℝ × HField} (hΦ : Measurable Φ)
    (hμ : ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - W))).map Φ = (volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - W)))
    {Q : RawChain HField → ℝ≥0∞} (hQ : Measurable Q) (hs : ∀ r s, Sk04.SamePoints r s → Q r = Q s) :
    ∫⁻ r, Q (fun n => (r n).map Φ) ∂chainLaw γ W = ∫⁻ r, Q r ∂chainLaw γ W := by
  have := sigma_bead hW
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  unfold chainLaw
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - W)) with hμd
  have h1 := POIA.image (S04J0.isPoisson_poissonSeq μ) hΦ
  rw [hμ] at h1
  have h2 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure (fun n => (r n).map Φ)) μ (poissonSeq μ) := by
    refine cast ?_ h1
    congr 1
    funext r
    exact (S13X.pointMeasure_map hΦ r).symm
  have mΦ : Measurable fun r : RawChain HField => (fun n => (r n).map Φ : RawChain HField) :=
    measurable_pi_iff.2 fun n => (measurable_option_map hΦ).comp (measurable_pi_apply n)
  have h3 := S04J1.law_of_samePoints mΦ.aemeasurable h2 hQ hs
  calc ∫⁻ r, Q (fun n => (r n).map Φ) ∂poissonSeq μ = ∫⁻ x, x ∂(poissonSeq μ).map fun r => Q (fun n => (r n).map Φ) :=
        (lintegral_map measurable_id (hQ.comp mΦ)).symm
    _ = ∫⁻ x, x ∂(poissonSeq μ).map Q := by rw [h3.2]
    _ = _ := lintegral_map measurable_id hQ

end CriticalFK.P281
