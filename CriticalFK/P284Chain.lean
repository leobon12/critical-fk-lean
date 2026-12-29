import CriticalFK.P284Sym
import CriticalFK.P284Mecke
import CriticalFK.P284Nu
import CriticalFK.S41StatementsBeads
import MoT.SRO3

/-! P284: **`Q3_chain`** from `Q3_lengths` and `Q3_density`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ b : ℝ} {ν : Measure HField}

theorem sf_smul (μ : Measure HField) [SigmaFinite μ] {c : ℝ≥0∞} (hc : c ≠ ⊤) : SigmaFinite (c • μ) := by
  lift c to ℝ≥0 using hc
  exact SMul.sigmaFinite c

/-- Clause 2. -/
theorem ae_infinite [SigmaFinite ν] (B : BD γ b ν) : ∀ᵐ r ∂PP ν, ∀ u : ℝ, 0 < u → {n | (upTo u r n).isSome}.Infinite :=
  (ae_full B).mono fun _ hr _ hu => hr.infinite hu

/-- A density which is positive and symmetric. -/
theorem lens_of_density {n : ℝ × ℝ → ℝ≥0∞} (hn : Measurable n) (h : ν.map (sideLens γ) = (volume.restrict quadrant).withDensity n)
    (hp : ∀ᵐ p ∂volume.restrict quadrant, 0 < n p ∧ n p < ⊤ ∧ n p.swap = n p) :
    ν.map (sideLens γ) ≪ volume ∧ volume.restrict quadrant ≪ ν.map (sideLens γ) ∧ (ν.map (sideLens γ)).map Prod.swap = ν.map (sideLens γ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h]; exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  · rw [h]; exact withDensity_absolutelyContinuous' hn.aemeasurable (hp.mono fun p hp => hp.1.ne')
  · rw [h]
    have eq : (Prod.swap ⁻¹' quadrant : Set (ℝ × ℝ)) = quadrant := by ext p; exact and_comm
    have hs : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict quadrant) (volume.restrict quadrant) := by
      have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).restrict_preimage measurableSet_quadrant
      rwa [eq] at this
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply measurable_swap hA, withDensity_apply _ (measurable_swap hA), withDensity_apply _ hA]
    have h1 := hs.setLIntegral_comp_preimage hA hn
    rw [← h1]
    exact lintegral_congr_ae (ae_restrict_of_ae (hp.mono fun p hp => hp.2.2.symm))

theorem lawL_DL [SigmaFinite ν] (B : BD γ b ν) (h : ν.map (sideLens γ) ≪ volume ∧ volume.restrict quadrant ≪ ν.map (sideLens γ) ∧
    (ν.map (sideLens γ)).map Prod.swap = ν.map (sideLens γ)) : DL b (lawL γ ν) where
  sf := lawL_sigmaFinite B
  ac := lawL_ac B h.1
  compl := lawL_compl B
  pos := fun _ hA hQ h0 => lawL_pos B h.2.1 hA hQ h0
  swap := lawL_swap (symL_of B h.2.2)
  scale := fun _ ht _ hg => lawL_scale B ht hg

/-! ## The speed of the label -/

theorem speed [SigmaFinite ν] {c : ℝ} (hc : 0 < c) [SFinite (ENNReal.ofReal c • ν)] :
    (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal c • ν))).map (plainBeads γ) = (PP ν).map (plainBeads γ) := by
  have := std_field
  let τ : ℝ × HField → ℝ × HField := fun p => (c⁻¹ * p.1, IGBlueprint.shift p.2 0)
  have e0 : τ = Prod.map (fun x => c⁻¹ * x) id := by
    funext p; exact Prod.ext rfl (shift_zero' _)
  have mτ : Measurable τ := by rw [e0]; exact (measurable_const_mul _).prodMap measurable_id
  have e1 : (S04J0.labelled ν).map τ = (volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal c • ν) := by
    rw [e0, ← Measure.map_prod_map _ _ (measurable_const_mul _) measurable_id, S04C2B.map_mul_vol (inv_pos.2 hc), inv_inv, Measure.map_id,
      Measure.prod_smul_left, Measure.prod_smul_right]
  have : SigmaFinite (ENNReal.ofReal c • ν) := sf_smul ν ENNReal.ofReal_ne_top
  have h1 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure fun n => (r n).map τ) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal c • ν)) (PP ν) := by
    have h2 := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq (S04J0.labelled ν)) mτ
    rw [e1] at h2
    have e : (fun r : RawChain HField => pointMeasure fun n => (r n).map τ) = fun r => (pointMeasure r).map τ :=
      funext fun r => S04C2B.pointMeasure_map r mτ
    rw [e]; exact h2
  have mr : Measurable fun (r : RawChain HField) n => (r n).map τ := measurable_pi_iff.2 fun n => (measurable_option_map mτ).comp (measurable_pi_apply n)
  have h3 := (S04J1.law_of_samePoints mr.aemeasurable h1 (measurable_plainBeads γ) (Sk04.plainBeads_inv γ)).2
  rw [← h3]
  congr 1
  funext r
  rw [Sk04.plainBeads_relabel γ (inv_pos.2 hc) 0 r]
  exact congrArg _ (allShift_zero r)

/-- Clause 9. -/
theorem thin_eq {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hc : 0 < wedgeDrift γ (γ ^ 2 - W)) :
    (chainLaw γ W).map (plainBeads γ) = (thinRaw γ W).map (plainBeads γ) := by
  have h1 := SRO3.sigmaFinite_beadMeasure hγ hc
  have h2 : beadMeasure γ (wedgeDrift γ (γ ^ 2 - W)) = ENNReal.ofReal (wedgeDrift γ (γ ^ 2 - W)) • beadLaw γ (γ ^ 2 - W) := diskField_eq hc.le
  have h3 : beadLaw γ (γ ^ 2 - W) = (ENNReal.ofReal (wedgeDrift γ (γ ^ 2 - W)))⁻¹ • beadMeasure γ (wedgeDrift γ (γ ^ 2 - W)) := by
    rw [h2, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top, one_smul]
  have h4 : SigmaFinite (beadLaw γ (γ ^ 2 - W)) := by
    rw [h3]; exact sf_smul _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  rw [thinRaw_eq_disk]
  have h5 : diskField γ (γ ^ 2 - W) = ENNReal.ofReal (wedgeDrift γ (γ ^ 2 - W)) • beadLaw γ (γ ^ 2 - W) := diskField_eq hc.le
  have h6 : poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (diskField γ (γ ^ 2 - W))) =
      poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal (wedgeDrift γ (γ ^ 2 - W)) • beadLaw γ (γ ^ 2 - W))) := by
    congr 2
  rw [h6, speed hc]
  rfl

/-! ## The statement -/

theorem sq_sub (γ : ℝ) : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring

/-- **`Q3_chain`** (Lemma 4.4, chains). -/
theorem Q3_chain_of (h1 : CriticalFK.S41.Q3_lengths) (h2 : CriticalFK.S41.Q3_density) : CriticalFK.S41.Q3_chain := by
  intro γ hγ w
  have B := bead_bd h1 hγ
  have S := B.sf
  have D := h2 beadWeight (Or.inr rfl) γ hγ
  have L := lawL_DL B (lens_of_density (Measure.measurable_rnDeriv _ _) D.1 D.2.1)
  have e0 : γ ^ 2 - w = beadWeight γ := sq_sub γ
  have eL : chainLaw γ w = PP (beadLaw γ (beadWeight γ)) := by unfold chainLaw; congr 2; rw [e0]
  have eU : chainUpTo γ w = upToν (beadLaw γ (beadWeight γ)) := by unfold chainUpTo upToν; rw [eL]
  have eB : ∀ s T, chainBy γ w s T = byν γ (rate γ (beadWeight γ)) (beadLaw γ (beadWeight γ)) s T := fun s T => by
    unfold chainBy byν; rw [eL, e0]
  have eD : chainDensity γ w = (lawL γ (beadLaw γ (beadWeight γ))).rnDeriv volume := by unfold chainDensity lawL; rw [eU]
  have sq := near_sq hγ
  refine ⟨?_, ?_, fun s T hT => ?_, fun s F hF => ?_, ?_, ?_, fun t ht => ?_, ?_, fun hlt W hW => ?_⟩
  · rw [eU]; exact upTo_props B
  · rw [eL]; exact ae_infinite B
  · rw [eB]; exact by_props B s hT
  · rw [eU]; simp only [eB]; exact by_law B s hF
  · rw [eD, eU]; exact L.eq_quad
  · rw [eD]
    filter_upwards [L.dens_pos, ae_restrict_of_ae L.dens_lt, ae_restrict_of_ae L.dens_swap] with p a c d using ⟨a, c, d⟩
  · rw [eD]; exact ae_restrict_of_ae (L.dens_scale ht)
  · rw [eU]
    have := std_chain
    have : SFinite (upToν (beadLaw γ (beadWeight γ))) := by unfold upToν; infer_instance
    exact kernel_of (measurable_chainLens γ) L
  · refine thin_eq ⟨near_pos hγ, hlt⟩ ?_
    rcases hW with rfl | hW
    · rw [e0]; unfold wedgeDrift beadWeight; exact div_pos (by linarith) (near_pos hγ)
    · rw [show W = 2 * w from hW]
      unfold wedgeDrift
      refine div_pos ?_ (near_pos hγ)
      show 0 < γ ^ 2 - 2 * chainWeight γ - γ ^ 2 / 2
      unfold chainWeight; nlinarith [near_pos hγ]

end CriticalFK.P284
