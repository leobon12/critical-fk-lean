import CriticalFK.P475Fun
import CriticalFK.P184Time

/-! P475: **a branch with the law of a critical cut of random size** (`Nd`), and what follows from it: the marked kernels of the cut disks. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath IsJump sideJump toBool FullMarkedLaw MarkedPastLaw
  branchJumpPayload branchJumpKernel)
open S44 (levelLaw critLaw signedSample cutLaw)

/-- **A branch like a critical cut of random size**: the disk is similar to critical disks with the length law `ρ`, fraction and exploration are
independent of it. -/
structure Nd (ρ : Measure ℝ) {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) (X : Ω → CriticalBranch) : Prop where
  out : ∃ (μ : Measure S05.D) (Y : Ω → Cs), IsFiniteMeasure μ ∧ Sim ρ μ ∧ AEMeasurable Y ν ∧ ν.map Y = (mkd μ).prod critLaw ∧
    ∀ᵐ ω ∂ν, X ω = cutReadout 2 (Y ω)
  reg : ∀ᵐ ω ∂ν, MatchedJumps (X ω) ∧ CornerRegular (branchPath (X ω))

theorem mix_inner {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hρ : ∀ᵐ l ∂ρ, 0 < l) {H : Cs → ℝ≥0∞}
    (hH : AEMeasurable H ((mkd (ρ.bind (S05.K 2))).prod critLaw)) : AEMeasurable (fun q => ∫⁻ p, H p ∂cutLaw (sp q)) (ρ.prod un) := by
  rw [mix_eq hρ] at hH
  exact ((Measure.aemeasurable_lintegral hH).comp_measurable S44.measurable_cutLaw).comp_measurable measurable_sp

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → CriticalBranch}

theorem quad_sp {q : ℝ × ℝ} (h : 0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1) : sp q ∈ F04.positiveQuadrant := ⟨mul_pos h.1 h.2.1, mul_pos h.1 (by linarith [h.2.2])⟩

/-- **Integrals of allowed functionals.** -/
theorem Nd.int (I : Inp) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) {G : S05.D → ℝ → Fld dWin → Prop} {Φ : E → ℝ≥0∞} (hΦ : Nice G Φ)
    (hG : ∀ (κ : Measure S05.D) [IsFiniteMeasure κ], Near ρ κ → ∀ᵐ w ∂κ.prod (un.prod (levelLaw 0)), G w.1 w.2.1 w.2.2) :
    ∫⁻ ω, Φ (X ω).exploration ∂ν = ∫⁻ q, ∫⁻ p, Φ (cutReadout 2 p).exploration ∂cutLaw (sp q) ∂ρ.prod un := by
  obtain ⟨μ, Y, _, hs, mY, eY, hX⟩ := h.out
  have m1 : AEMeasurable (fun p => Φ (cutReadout 2 p).exploration) (ν.map Y) := by
    rw [eY]; exact hΦ.ae I.map (mkd_marks (hs.near.ok hρ))
  calc ∫⁻ ω, Φ (X ω).exploration ∂ν = ∫⁻ ω, Φ (cutReadout 2 (Y ω)).exploration ∂ν := lintegral_congr_ae (hX.mono fun ω h => by
        show Φ (X ω).exploration = _; rw [h])
    _ = ∫⁻ p, Φ (cutReadout 2 p).exploration ∂ν.map Y := (lintegral_map' m1 mY).symm
    _ = _ := by
        rw [eY]
        exact (hΦ.transfer I.map I.transport hρ hs hG).trans (mix_lint hρ (H := fun p => Φ (cutReadout 2 p).exploration)
          (hΦ.ae I.map (mkd_marks (ae_OK_bind hρ))))

theorem path_ae (I : Inp) {κ : Measure MarkedD} [IsFiniteMeasure κ] (hκ : ∀ᵐ d ∂κ, P112.Marks d) :
    AEMeasurable (fun p => branchPath (cutReadout 2 p)) (κ.prod critLaw) :=
  cs_ae I.map (fun d g => ePath (P463.clE (pinchRun 2 d g))) (fun _ _ _ h => meas_ePath.comp h.run) hκ

theorem Nd.path (I : Inp) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) : AEMeasurable (fun ω => branchPath (X ω)) ν := by
  obtain ⟨μ, Y, _, hs, mY, eY, hX⟩ := h.out
  have m1 : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (ν.map Y) := by rw [eY]; exact path_ae I (mkd_marks (hs.near.ok hρ))
  exact (m1.comp_aemeasurable mY).congr (hX.mono fun ω h => congrArg branchPath h.symm)

theorem cut_path (I : Inp) {q : ℝ × ℝ} (h : 0 < q.1 ∧ 0 < q.2 ∧ q.2 < 1) : AEMeasurable (fun p => branchPath (cutReadout 2 p)) (cutLaw (sp q)) :=
  S07.measurable_branchPath.comp_aemeasurable (I.cut q.1 q.2 h.1 h.2.1 h.2.2).1.1

theorem VisS.null {A : Set E} (hA : VisS A) (h : AEMeasurable (fun ω => branchPath (X ω)) ν) : NullMeasurableSet {ω | (X ω).exploration ∈ A} ν := by
  let s : CornerPath → E := fun v => ⟨emptyGeometry, v.2, v.1, fun _ => none, fun _ => none⟩
  have ms : Measurable s := by
    refine measurable_comap_iff.2 ?_
    have h : Measurable fun v : CornerPath => (emptyGeometry, v.2, v.1, (fun _ => none : ℝ≥0 → Option (Component S05.D)), (fun _ => none : Offspring S05.D)) :=
      measurable_const.prodMk (measurable_snd.prodMk (measurable_fst.prodMk (measurable_const.prodMk measurable_const)))
    exact h
  have h1 := h.nullMeasurableSet_preimage (ms hA.meas)
  convert h1 using 1
  ext ω
  exact hA.iff _ _ rfl rfl

/-- Integrals over events of the path. -/
theorem VisS.int {A : Set E} (hA : VisS A) (h : AEMeasurable (fun ω => branchPath (X ω)) ν) (g : E → ℝ≥0∞) :
    ∫⁻ ω in {ω | (X ω).exploration ∈ A}, g (X ω).exploration ∂ν = ∫⁻ ω, A.indicator g (X ω).exploration ∂ν := by
  rw [← lintegral_indicator₀ (hA.null h)]; rfl

/-- **Almost sure events of the path** hold for almost every critical cut. -/
theorem Nd.down (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) {B : Set E} (hB : VisS B)
    (hae : ∀ᵐ ω ∂ν, (X ω).exploration ∈ B) : ∀ᵐ q ∂ρ.prod un, ∀ᵐ p ∂cutLaw (sp q), (cutReadout 2 p).exploration ∈ B := by
  have v1 : Vis (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) := hB.compl.ind ⟨measurable_const, fun _ _ _ _ => rfl⟩
  have N : Nice (Gp 0) (Bᶜ.indicator fun _ => (1 : ℝ≥0∞)) := nice_vis hL v1 fun e => ind_le (fun _ => le_rfl) e
  have e := h.int I hρ N fun κ _ hκ => near_gp0 I hc hL hρ hκ 0
  have z : ∫⁻ ω, Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (X ω).exploration ∂ν = 0 :=
    (lintegral_congr_ae (g := fun _ => 0) (hae.mono fun ω hω => indicator_of_notMem (s := Bᶜ) (not_not_intro hω) _)).trans lintegral_zero
  rw [z] at e
  filter_upwards [(lintegral_eq_zero_iff' (mix_inner hρ (N.ae I.map (mkd_marks (ae_OK_bind hρ))))).1 e.symm, mix_ae hρ] with q hq h1
  have m : AEMeasurable (fun p => Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (cutReadout 2 p).exploration) (cutLaw (sp q)) :=
    P463.cut_ae I.map (fun d g => Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (pinchRun 2 d g)) N.meas (quad_sp h1)
  filter_upwards [(lintegral_eq_zero_iff' m).1 hq] with p hp
  by_contra hn
  have : Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (cutReadout 2 p).exploration = 1 := indicator_of_mem hn _
  exact one_ne_zero (this.symm.trans hp)

/-! ## The cut disks -/

theorem side_jump (v : CornerPath) (a : S07.Side) (t : ℝ≥0) : sideJump v a t = sideValue (jump v.2 t) (toBool a) :=
  (P184.jump_eq v a t).symm

theorem ker_eq (b : CriticalBranch) (j : ℝ≥0 × S07.Side) (f : S05.D → ℝ≥0∞) : branchJumpKernel b j f = jumpKernel 2 b.exploration (j.1, toBool j.2) f := by
  unfold branchJumpKernel jumpKernel; rw [side_jump]; rfl

theorem Nd.full (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) : FullMarkedLaw ν X := by
  intro n pick mp hi f mf hf f1 A mA hA
  have hA' := visS_path mA
  let pick' : E → Fin n → ℝ≥0 × Bool := fun e i => ((pick (ePath e) i).1, toBool (pick (ePath e) i).2)
  have mB : Measurable toBool := measurable_from_top
  have hp : Vis pick' := by
    refine vis_path (f := fun v i => ((pick v i).1, toBool (pick v i).2)) (measurable_pi_iff.2 fun i => ?_)
    have h1 := (measurable_pi_apply i).comp mp
    exact h1.fst.prodMk (mB.comp h1.snd)
  have N1 := nice_pay hL hA' hp mf hf f1
  have N2 : Nice (Gp 0) ((ePath ⁻¹' A).indicator fun e => ∏ i, jumpKernel 2 e (pick' e i) (f i)) :=
    nice_vis hL (hA'.ind (vis_ker hp mf)) (ind_le fun e => ker_le e f1)
  -- the two sides
  have conv : ∀ {Ω' : Type} [MeasurableSpace Ω'] {ν' : Measure Ω'} {X' : Ω' → CriticalBranch}, AEMeasurable (fun ω => branchPath (X' ω)) ν' →
      (∫⁻ ω in (fun ω => branchPath (X' ω)) ⁻¹' A, ∏ i, branchJumpPayload (X' ω) (pick (branchPath (X' ω)) i) (f i) ∂ν') =
        ∫⁻ ω, (ePath ⁻¹' A).indicator (fun e => ∏ i, jumpPayload e (pick' e i) (f i)) (X' ω).exploration ∂ν' ∧
      (∫⁻ ω in (fun ω => branchPath (X' ω)) ⁻¹' A, ∏ i, branchJumpKernel (X' ω) (pick (branchPath (X' ω)) i) (f i) ∂ν') =
        ∫⁻ ω, (ePath ⁻¹' A).indicator (fun e => ∏ i, jumpKernel 2 e (pick' e i) (f i)) (X' ω).exploration ∂ν' := by
    intro Ω' _ ν' X' m
    refine ⟨hA'.int m fun e => ∏ i, jumpPayload e (pick' e i) (f i), ?_⟩
    simp only [ker_eq]
    exact hA'.int m fun e => ∏ i, jumpKernel 2 e (pick' e i) (f i)
  obtain ⟨c1, c2⟩ := conv (h.path I hρ)
  rw [c1, c2, h.int I hρ N1 fun κ _ hκ => near_gp0 I hc hL hρ hκ 0, h.int I hρ N2 fun κ _ hκ => near_gp0 I hc hL hρ hκ 0]
  refine lintegral_congr_ae ((mix_ae hρ).mono fun q hq => ?_)
  obtain ⟨d1, d2⟩ := conv (cut_path I hq)
  show ∫⁻ p, _ ∂cutLaw (sp q) = ∫⁻ p, _ ∂cutLaw (sp q)
  rw [← d1, ← d2]
  exact (I.cut q.1 q.2 hq.1 hq.2.1 hq.2.2).2.1.2.2.2.1 n pick mp hi f mf hf f1 A mA hA

end CriticalFK.P475
