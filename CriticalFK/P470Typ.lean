import CriticalFK.P470Scale
import CriticalFK.P470Kern
import CriticalFK.S44Bridge

/-! P470: the facts on one split, and that they do not depend on the total length. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P470
open S07 S44 P230
open S05 (MarkedD Geometry PinchDisk rawCut pinchRun duration jumpPayload K J RootInvariant total)
open F04 (positiveQuadrant)
open P156 (dz dz_quad)

/-- The common sample space: a marked disk and a free field. -/
abbrev sL (z : ℝ × ℝ) : Measure (MarkedD × Fld dWin) := signedInputLaw z 0
/-- The branch of a sample. -/
def bR (w : MarkedD × Fld dWin) : CriticalBranch := cutReadout 2 (S44.signedSample 0 w)

/-- What is used of one split. -/
structure Typ (z : ℝ × ℝ) : Prop where
  pos : z ∈ positiveQuadrant
  path : (sL z).map (fun p => branchPath (bR p)) = cornerLaw z
  matched : ∀ᵐ p ∂sL z, MatchedJumps (bR p)
  full : FullMarkedLaw (sL z) bR

/-! ### Laws -/

theorem scale_emb (l : ℝ) : MeasurableEmbedding (scaleInput l) :=
  (⟨⟨scaleInput l, scaleInput l⁻¹, scale_inv, fun w => by simpa using scale_inv (l := l⁻¹) w⟩,
    measurable_scaleInput l, measurable_scaleInput l⁻¹⟩ : (MarkedD × Fld dWin) ≃ᵐ (MarkedD × Fld dWin)).measurableEmbedding

theorem J_scale (h : Q14_scale) {l : ℝ≥0} (hl : 0 < l) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    J 2 (dz l z) = (J 2 z).map fun d : MarkedD => ((resc (Real.log l) d.1.1, d.1.2), d.2) := by
  have h1 := (h l hl z hz 0).1
  have h2 := congrArg (Measure.map Prod.fst) h1
  have m : Measurable fun d : MarkedD => ((resc (Real.log l) d.1.1, d.1.2), d.2) :=
    (((P230.measurable_resc _).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  have := J_prob hz; have := J_prob ((dz_quad hl z).2 hz)
  have hp : IsProbabilityMeasure (gffLaw dWin fun _ => (0 : ℝ)) := inferInstance
  rw [Measure.map_map measurable_fst (measurable_scaleInput _)] at h2
  have e : Prod.fst ∘ scaleInput l = (fun d : MarkedD => (((resc (Real.log l) d.1.1, d.1.2), d.2) : MarkedD)) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map m measurable_fst] at h2
  have e1 : ∀ z, (signedInputLaw z 0).map Prod.fst = J 2 z := fun z => by
    show ((J 2 z).prod (gffLaw dWin fun _ => (0 : ℝ))).map Prod.fst = _
    exact Measure.map_fst_prod.trans (by rw [measure_univ, one_smul])
  rw [e1] at h2
  exact ((e1 (dz l z)).symm.trans h2.symm)

theorem K_scale (h : Q14_scale) {l : ℝ≥0} (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    K 2 (l * s) = (K 2 s).map (reD (Real.log l)) := by
  have hz : (s / 2, s / 2) ∈ positiveQuadrant := ⟨by simpa using hs, by simpa using hs⟩
  have h1 := congrArg (Measure.map Prod.fst) (J_scale h hl hz)
  have m : Measurable fun d : MarkedD => ((resc (Real.log l) d.1.1, d.1.2), d.2) :=
    (((P230.measurable_resc _).comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk measurable_snd
  rw [Measure.map_map measurable_fst m] at h1
  have e : Prod.fst ∘ (fun d : MarkedD => (((resc (Real.log l) d.1.1, d.1.2), d.2) : MarkedD)) = reD (Real.log l) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map (measurable_reD _) measurable_fst] at h1
  have t1 : total (s / 2, s / 2) = s := by show s / 2 + s / 2 = s; ring
  have t2 : total (dz l (s / 2, s / 2)) = l * s := by show (l : ℝ) * (s / 2) + l * (s / 2) = _; ring
  have k := h1
  rw [P91.prescribed_fst, P91.prescribed_fst, t1, t2] at k
  exact k

/-! ### Invariance -/

/-- A constant added to a surface. -/
def sSrf (c : ℝ) {n : ℕ} (S : Srf n) : Srf n := ⟨S.dom, IGBlueprint.shift S.field c, S.mark⟩

theorem pull_shift (c : ℝ) {n : ℕ} (S : Srf n) {V : Window} {f : ℂ → ℂ} (hf : Conf f V S.dom) :
    sSrf c (S.pull 2 V f) = (sSrf c S).pull 2 V f := by
  obtain ⟨U, h, m⟩ := S
  show (⟨V, IGBlueprint.shift (chg 2 V f h) c, _⟩ : Srf n) = ⟨V, chg 2 V f (IGBlueprint.shift h c), _⟩
  rw [S08J.chg_shift hf]; rfl

theorem aem_closed {f : ℂ → ℂ} (hc : ContinuousOn f (Metric.closedBall 0 1)) {m : Measure ℂ} (h : m (Metric.closedBall 0 1)ᶜ = 0) :
    AEMeasurable f m := by
  have h1 := hc.aemeasurable (μ := m) Metric.isClosed_closedBall.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h)] at h1

theorem root_re (a : ℝ) {V : Type} {G : S05.D → V} (hG : RootInvariant 2 G) : RootInvariant 2 fun S => G (reD a S) := by
  intro d d' f h1 h2 hf hc hs hA hL
  have hsup : ∀ D : S04.DiskState, S05.DiskDataSupported D → S05.DiskDataSupported (resc a D) := by
    intro D hD
    constructor
    · show (((fac (2 * a) • D.2.1 : FiniteMeasure ℂ)) : Measure ℂ) _ = 0
      rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, hD.1, smul_zero]
    · show (((fac a • D.2.2 : FiniteMeasure ℂ)) : Measure ℂ) _ = 0
      rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, hD.2, smul_zero]
  refine hG _ _ f (hsup _ h1) (hsup _ h2) hf hc ?_ ?_ ?_
  · have h3 := congrArg (sSrf a) hs
    have e : ∀ d : S05.D, S05.rootSurface 2 (reD a d) = sSrf a (S05.rootSurface 2 d) := fun d => by
      show (⟨dWin, S05.unitField 2 (resc a d.1), _⟩ : Srf 1) = ⟨dWin, IGBlueprint.shift (S05.unitField 2 d.1) a, _⟩
      rw [P230.unitField_resc]; rfl
    show S05.rootSurface 2 (reD a d') = Srf.pull 2 (S05.rootSurface 2 (reD a d)) dWin f
    rw [e, e, h3]
    exact pull_shift a _ hf.conf
  · show (((fac (2 * a) • d.1.2.1 : FiniteMeasure ℂ)) : Measure ℂ) = (((fac (2 * a) • d'.1.2.1 : FiniteMeasure ℂ)) : Measure ℂ).map f
    rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul, Measure.map_smul _ (aem_closed hc h2.1), hA]
  · show (((fac a • d.1.2.2 : FiniteMeasure ℂ)) : Measure ℂ) = (((fac a • d'.1.2.2 : FiniteMeasure ℂ)) : Measure ℂ).map f
    rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul, Measure.map_smul _ (aem_closed hc (measure_mono_null (compl_subset_compl.2 fun z hz => ?_) h2.2)), hL]
    have : ‖z‖ = 1 := by simpa [S04.boundaryCircle] using hz
    simp [this]

/-! ### One split -/

theorem scP_eq {l : ℝ≥0} (hl : 0 < l) {v w : CornerPath} (h : Rescaled l v w) : w = scP hl v := by
  refine Prod.ext h.1 (Subtype.ext (funext fun t => ?_))
  have h1 := h.2 (t / l)
  rw [mul_div_cancel₀ t hl.ne'] at h1
  rw [h1]; rfl

theorem fac_log {l : ℝ≥0} (hl : 0 < l) : fac (Real.log l) = l := by
  apply NNReal.eq; rw [fac_coe, Real.exp_log (by exact_mod_cast hl)]

theorem jump_iff {l : ℝ≥0} (hl : 0 < l) (v : CornerPath) (t : ℝ≥0) (a : S07.Side) :
    (IsJump (scP hl v) (l * t, a) ↔ IsJump v (t, a)) ∧ sideJump (scP hl v) a (l * t) = l * sideJump v a t := by
  have hr : Rescaled l v (scP hl v) := ⟨rfl, fun t => scP_val hl v t⟩
  have h1 := hr.jump hl a t
  refine ⟨and_congr (by simp [hl]) (and_congr (scP_lt hl v t) ?_), h1⟩
  show sideJump (scP hl v) a (l * t) ≠ 0 ↔ _
  rw [h1]
  exact ⟨fun h h0 => h (by rw [h0, mul_zero]), fun h => mul_ne_zero (by exact_mod_cast hl.ne') h⟩

theorem matched_scale {l : ℝ≥0} (hl : 0 < l) {p : MarkedD × Fld dWin} (G : P230.Good p.1 (S44.signedSample 0 p).2) (hM : MatchedJumps (bR p)) :
    MatchedJumps (bR (scaleInput l p)) := by
  have hf := fac_log hl
  have hS := scaled_input l p
  have hR : RunScaled l (bR p) (bR (scaleInput l p)) := by
    have := G.run hS
    rwa [hf] at this
  have hv := scP_eq hl hR.path
  have hc : ∀ n c, (bR p).exploration.offspring n = some c → ∃ c', (bR (scaleInput l p)).exploration.offspring n = some c' ∧
      c'.time = l * c.time ∧ c'.side = c.side ∧ c'.positive = c.positive ∧ c'.perimeter = l * c.perimeter := by
    intro n c h1
    obtain ⟨c', k1, k2, k3, k4, -, k5⟩ := child_scale hS G.marks G.fair G.key h1
    rw [hf] at k2 k5
    exact ⟨c', k1, k2, k3, k4, k5⟩
  have hl' : (0 : ℝ) < l := hl
  constructor
  · intro n c' h1
    obtain ⟨c, h2, -⟩ := hR.offspring' n c' h1
    obtain ⟨c'', k1, k2, k3, k4, k5⟩ := hc n c h2
    obtain rfl : c'' = c' := Option.some.inj (k1.symm.trans h1)
    obtain ⟨a, a1, a2, a3, a4⟩ := hM.1 n c h2
    obtain ⟨j1, j2⟩ := jump_iff hl (branchPath (bR p)) c.time a
    refine ⟨a, a1.trans k3.symm, ?_, ?_, ?_⟩
    · rw [hv, k2]; exact j1.2 a2
    · rw [hv, k2, j2, k5, a3, abs_mul, abs_of_pos hl']
    · rw [hv, k2, j2, k4, a4, mul_pos_iff_of_pos_left hl']
  · rintro ⟨t', a⟩ hj
    have ht : t' = l * (t' / l) := (mul_div_cancel₀ t' hl.ne').symm
    rw [ht, hv, (jump_iff hl _ _ _).1] at hj
    obtain ⟨n, ⟨c, h1, h2, h3⟩, hu⟩ := hM.2 _ hj
    obtain ⟨c', k1, k2, k3, -⟩ := hc n c h1
    refine ⟨n, ⟨c', k1, by rw [k2, h2]; exact ht.symm, k3.trans h3⟩, ?_⟩
    rintro m ⟨e', m1, m2, m3⟩
    obtain ⟨e, h4, h5, h6, -⟩ := hR.offspring' m e' m1
    refine hu m ⟨e, h4, ?_, h6.symm.trans m3⟩
    change e'.time = t' at m2
    rw [m2, ht] at h5
    exact (mul_left_cancel₀ hl.ne' h5).symm

/-- **The facts on a split pass to its multiples.** -/
theorem typ_scale (h : Q14_scale) (hG : ∀ z ∈ positiveQuadrant, (sL z).map (fun p => branchPath (bR p)) = cornerLaw z →
      (∀ᵐ p ∂sL z, MatchedJumps (bR p)) → ∀ᵐ p ∂sL z, P230.Good p.1 (S44.signedSample 0 p).2)
    (hm : ∀ z ∈ positiveQuadrant, AEMeasurable bR (sL z)) {l : ℝ≥0} (hl : 0 < l) {z : ℝ × ℝ} (T : Typ z) : Typ (dz l z) := by
  have hz := T.pos
  have hz' := (dz_quad hl z).2 hz
  have hg := hG z hz T.path T.matched
  have hL : sL (dz l z) = (sL z).map (scaleInput l) := (h l hl z hz 0).1.symm
  have hE := scale_emb (l : ℝ)
  have hrun : ∀ᵐ p ∂sL z, RunScaled l (bR p) (bR (scaleInput l p)) := by
    filter_upwards [hg] with p hp
    have := hp.run (scaled_input l p)
    rwa [fac_log hl] at this
  have hbp : ∀ᵐ p ∂sL z, branchPath (bR (scaleInput l p)) = scP hl (branchPath (bR p)) := by
    filter_upwards [hrun] with p hp using scP_eq hl hp.path
  have hmz := hm z hz
  have hmb : AEMeasurable (fun p => branchPath (bR p)) (sL z) := measurable_branchPath.comp_aemeasurable hmz
  refine ⟨hz', ?_, ?_, ?_⟩
  · have h1 : AEMeasurable (fun p => branchPath (bR p)) ((sL z).map (scaleInput l)) := by
      rw [← hL]; exact measurable_branchPath.comp_aemeasurable (hm _ hz')
    rw [corner_scale hl hz, ← T.path, hL, AEMeasurable.map_map_of_aemeasurable h1 (measurable_scaleInput _).aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (measurable_scP hl).aemeasurable hmb]
    exact Measure.map_congr hbp
  · rw [hL]
    refine (hE.ae_map_iff).2 ?_
    filter_upwards [hg, T.matched] with p hp hM using matched_scale hl hp hM
  · intro n pick hpm hinj f hf hfi hf1 A hA hj
    set pick' : CornerPath → Fin n → ℝ≥0 × S07.Side := fun v i => (l⁻¹ * (pick (scP hl v) i).1, (pick (scP hl v) i).2) with hpick
    have hmS := measurable_scP hl
    have hpm' : Measurable pick' := by
      refine measurable_pi_iff.2 fun i => ?_
      have := (measurable_pi_iff.1 hpm i).comp hmS
      exact (this.fst.const_mul _).prodMk this.snd
    have hback : ∀ v i, pick (scP hl v) i = (l * (pick' v i).1, (pick' v i).2) := fun v i => by
      show _ = (l * (l⁻¹ * _), _)
      rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
    have hF := T.full n pick' hpm' (fun v i j h => hinj (scP hl v) (by rw [hback, hback, h])) (fun i S => f i (reD (Real.log l) S))
      (fun i => (hf i).comp (measurable_reD _)) (fun i => root_re _ (hfi i)) (fun i S => hf1 i _) (scP hl ⁻¹' A) (hmS hA)
      (fun v hv i => by
        have := hj _ hv i
        rw [hback] at this
        exact (jump_iff hl _ _ _).1.1 this)
    have hset : (scaleInput l) ⁻¹' ((fun p => branchPath (bR p)) ⁻¹' A) =ᵐ[sL z] (fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A) := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [hbp] with p hp
      show branchPath (bR (scaleInput l p)) ∈ A ↔ _
      rw [hp]; rfl
    have key : ∀ F : (MarkedD × Fld dWin) → ℝ≥0∞, ∫⁻ p in (fun p => branchPath (bR p)) ⁻¹' A, F p ∂sL (dz l z) =
        ∫⁻ p in (fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A), F (scaleInput l p) ∂sL z := by
      intro F
      rw [hL, hE.restrict_map, hE.lintegral_map]
      exact setLIntegral_congr hset
    rw [key, key]
    have hN : NullMeasurableSet ((fun p => branchPath (bR p)) ⁻¹' (scP hl ⁻¹' A)) (sL z) := hmb.nullMeasurable (hmS hA)
    refine Eq.trans ?_ (hF.trans ?_)
    · refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hg, hbp] with p hp hb
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hb, hback]
      have := payload_scale (scaled_input l p) hp.marks hp.fair hp.key (pick' (branchPath (bR p)) i).1
        (toBool (pick' (branchPath (bR p)) i).2) (f i)
      rwa [fac_log hl] at this
    · refine lintegral_congr_ae ((ae_restrict_iff'₀ hN).2 ?_)
      filter_upwards [hbp] with p hb hA'
      refine Finset.prod_congr rfl fun i _ => ?_
      have hJ := hj _ hA' i
      rw [hback] at hJ
      unfold branchJumpKernel
      rw [hb, hback, (jump_iff hl _ _ _).2, abs_mul, abs_of_nonneg l.coe_nonneg,
        K_scale h hl (abs_pos.2 ((jump_iff hl _ _ _).1.1 hJ).2.2), lintegral_map (hf i) (measurable_reD _)]

end CriticalFK.P470
