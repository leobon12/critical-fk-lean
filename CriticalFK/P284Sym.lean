import CriticalFK.P284Small

/-! P284: the law of the lengths is symmetric and homogeneous. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ b : ℝ} {ν : Measure HField}

/-! ## Symmetry -/

/-- The two lengths of a bead have a symmetric law. -/
def SymL (γ : ℝ) (ν : Measure HField) : Prop :=
  ∀ G : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞, Measurable G → ∫⁻ h, G (len γ .left h, len γ .right h) ∂ν = ∫⁻ h, G (len γ .right h, len γ .left h) ∂ν

theorem symL_of (B : BD γ b ν) (h : (ν.map (sideLens γ)).map Prod.swap = ν.map (sideLens γ)) : SymL γ ν := by
  intro G hG
  have m1 := measurable_sideLens' γ
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => G (ENNReal.ofReal p.1, ENNReal.ofReal p.2)
  have mg : Measurable g := hG.comp ((ENNReal.measurable_ofReal.comp measurable_fst).prodMk (ENNReal.measurable_ofReal.comp measurable_snd))
  have e : ∀ᵐ h ∂ν, ∀ s, ENNReal.ofReal (len γ s h).toReal = len γ s h := B.ok.mono fun k hk s => ENNReal.ofReal_toReal (hk.1 s).2.ne
  calc ∫⁻ h, G (len γ .left h, len γ .right h) ∂ν = ∫⁻ h, g (sideLens γ h) ∂ν :=
        lintegral_congr_ae (e.mono fun k hk => by simp only [g, sideLens, hk])
    _ = ∫⁻ p, g p ∂(ν.map (sideLens γ)).map Prod.swap := by rw [h, lintegral_map mg m1]
    _ = ∫⁻ h, g (sideLens γ h).swap ∂ν := by rw [lintegral_map mg measurable_swap, lintegral_map (f := fun p : ℝ × ℝ => g p.swap) (mg.comp measurable_swap) m1]
    _ = _ := lintegral_congr_ae (e.mono fun k hk => by simp only [g, sideLens, Prod.swap, hk])

/-- The lengths of the two banks `e` of the list up to `u`. -/
def pr (γ u : ℝ) (e : Bool → Side) (r : RawChain HField) : Bool → ℝ≥0∞ := fun i => chainLen γ (e i) (upTo u r)

theorem measurable_pr (γ u : ℝ) (e : Bool → Side) : Measurable (pr γ u e) :=
  measurable_pi_iff.2 fun i => (measurable_chainLen γ (e i)).comp (measurable_upTo' u)

theorem pr_lap [SigmaFinite ν] (u : ℝ) (e : Bool → Side) (k : Bool → ℕ) :
    ∫⁻ r, POIA.nexp (∑ i, k i * pr γ u e r i) ∂PP ν =
      POIA.nexp (∫⁻ q, (1 - POIA.nexp (if q.1 ≤ u then k true * len γ (e true) q.2 + k false * len γ (e false) q.2 else 0)) ∂S04J0.labelled ν) := by
  let f : ℝ × HField → ℝ≥0∞ := fun q => if q.1 ≤ u then k true * len γ (e true) q.2 + k false * len γ (e false) q.2 else 0
  have mf : Measurable f := Measurable.ite (measurableSet_le measurable_fst measurable_const)
    ((((P285.measurable_len γ _).comp measurable_snd).const_mul _).add (((P285.measurable_len γ _).comp measurable_snd).const_mul _)) measurable_const
  rw [← POIA.laplace (S04J0.isPoisson_poissonSeq (S04J0.labelled ν)) mf]
  refine lintegral_congr fun r => congrArg POIA.nexp ?_
  rw [Fintype.sum_bool]
  unfold pr
  rw [chainLen_lam, chainLen_lam, lam, lam, ← lintegral_const_mul _ (measurable_term γ _ u), ← lintegral_const_mul _ (measurable_term γ _ u),
    ← lintegral_add_left ((measurable_term γ (e true) u).const_mul _)]
  refine lintegral_congr fun q => ?_
  by_cases h : q.1 ≤ u <;> simp [f, h]

def sideOf' : Bool → Side := fun i => bif i then .left else .right
def sideOf'' : Bool → Side := fun i => bif i then .right else .left

theorem pr_symm [SigmaFinite ν] (S : SymL γ ν) (u : ℝ) : (PP ν).map (pr γ u sideOf') = (PP ν).map (pr γ u sideOf'') := by
  have : IsFiniteMeasure ((PP ν).map (pr γ u sideOf')) := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ((PP ν).map (pr γ u sideOf'')) := Measure.isFiniteMeasure_map _ _
  refine POIA.ext_pi fun k => ?_
  have mn : Measurable fun x : Bool → ℝ≥0∞ => POIA.nexp (∑ i, k i * x i) := by
    refine POIA.measurable_nexp.comp (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).const_mul _)
  rw [lintegral_map mn (measurable_pr γ u _), lintegral_map mn (measurable_pr γ u _), pr_lap, pr_lap]
  congr 1
  have mG : ∀ l : ℝ, Measurable fun p : ℝ≥0∞ × ℝ≥0∞ => 1 - POIA.nexp (if l ≤ u then k true * p.1 + k false * p.2 else 0) := fun l => by
    refine measurable_const.sub (POIA.measurable_nexp.comp ?_)
    by_cases hl : l ≤ u
    · simp only [hl, ite_true]; exact (measurable_fst.const_mul _).add (measurable_snd.const_mul _)
    · simp only [hl, ite_false]; exact measurable_const
  have mm : ∀ s t : Side, Measurable fun q : ℝ × HField => 1 - POIA.nexp (if q.1 ≤ u then k true * len γ s q.2 + k false * len γ t q.2 else 0) := fun s t =>
    measurable_const.sub (POIA.measurable_nexp.comp (Measurable.ite (measurableSet_le measurable_fst measurable_const)
      ((((P285.measurable_len γ _).comp measurable_snd).const_mul _).add (((P285.measurable_len γ _).comp measurable_snd).const_mul _)) measurable_const))
  refine (lintegral_prod _ (mm _ _).aemeasurable).trans (Eq.trans ?_ (lintegral_prod _ (mm _ _).aemeasurable).symm)
  refine lintegral_congr fun l => ?_
  exact S _ (mG l)

theorem lens_swap [SigmaFinite ν] (S : SymL γ ν) (u : ℝ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    PP ν {r | chainLens γ (upTo u r) ∈ A} = PP ν {r | (chainLens γ (upTo u r)).swap ∈ A} := by
  let t : (Bool → ℝ≥0∞) → ℝ × ℝ := fun x => ((x true).toReal, (x false).toReal)
  have mt : Measurable t := (measurable_pi_apply true).ennreal_toReal.prodMk (measurable_pi_apply false).ennreal_toReal
  have h := congrArg (fun m : Measure (Bool → ℝ≥0∞) => m (t ⁻¹' A)) (pr_symm S u)
  simp only [Measure.map_apply (measurable_pr γ u _) (mt hA)] at h
  exact h

theorem lawL_swap [SigmaFinite ν] (S : SymL γ ν) : (lawL γ ν).map Prod.swap = lawL γ ν := by
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply measurable_swap hA, lawL_apply (measurable_swap hA), lawL_apply hA]
  exact lintegral_congr fun u => (lens_swap S u hA).symm

/-! ## Homogeneity -/

theorem chainLens_allShift (γ a : ℝ) (r : RawChain HField) :
    chainLens γ (allShift a r) = (Real.exp (γ / 2 * a) * (chainLens γ r).1, Real.exp (γ / 2 * a) * (chainLens γ r).2) := by
  unfold chainLens
  rw [chainLen_allShift, chainLen_allShift, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem chainLens_big (a : ℝ) (r : RawChain HField) : chainLens γ (big γ b a r) = chainLens γ (allShift a r) := by
  have e : ∀ s, chainLen γ s (big γ b a r) = chainLen γ s (allShift a r) := fun s => by
    unfold chainLen big allShift RawChain.map
    refine tsum_congr fun n => ?_
    cases r n <;> rfl
  unfold chainLens; rw [e, e]

theorem lens_scale [SigmaFinite ν] (B : BD γ b ν) {t : ℝ} (ht : 0 < t) (u : ℝ) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r, g (chainLens γ (upTo (t ^ b * u) r)) ∂PP ν = ∫⁻ r, g (t * (chainLens γ (upTo u r)).1, t * (chainLens γ (upTo u r)).2) ∂PP ν := by
  have hγ := B.γpos
  set a := 2 / γ * Real.log t with ha
  have e1 : Real.exp (γ / 2 * a) = t := by rw [ha, show γ / 2 * (2 / γ * Real.log t) = Real.log t by field_simp, Real.exp_log ht]
  have e2 : Real.exp (γ / 2 * b * a) = t ^ b := by
    rw [Real.rpow_def_of_pos ht, ha]; congr 1; field_simp
  have mQ : Measurable fun r : RawChain HField => chainLens γ (upTo (t ^ b * u) r) := (measurable_chainLens γ).comp (measurable_upTo' _)
  have h := scale_law B a mQ fun r r' H => by rw [lens_two, lens_two, pointMeasure_same H]
  calc ∫⁻ r, g (chainLens γ (upTo (t ^ b * u) r)) ∂PP ν = ∫⁻ p, g p ∂(PP ν).map fun r => chainLens γ (upTo (t ^ b * u) r) := (lintegral_map hg mQ).symm
    _ = ∫⁻ p, g p ∂(PP ν).map fun r => chainLens γ (upTo (t ^ b * u) (big γ b a r)) := by rw [h]
    _ = ∫⁻ r, g (chainLens γ (upTo (t ^ b * u) (big γ b a r))) ∂PP ν := lintegral_map hg (mQ.comp (measurable_big γ b a))
    _ = _ := lintegral_congr fun r => by rw [← e2, upTo_big, chainLens_big, chainLens_allShift, e1]

theorem lawL_scale [SigmaFinite ν] (B : BD γ b ν) {t : ℝ} (ht : 0 < t) {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂lawL γ ν = ENNReal.ofReal (t ^ b) * ∫⁻ p, g (t * p.1, t * p.2) ∂lawL γ ν := by
  have h0 : 0 < t ^ b := Real.rpow_pos_of_pos ht b
  have mg : Measurable fun p : ℝ × ℝ => g (t * p.1, t * p.2) := hg.comp ((measurable_fst.const_mul t).prodMk (measurable_snd.const_mul t))
  let φ : ℝ → ℝ≥0∞ := fun u => ∫⁻ r, g (chainLens γ (upTo u r)) ∂PP ν
  have mφ : Measurable φ := (hg.comp ((measurable_chainLens γ).comp measurable_upTo)).lintegral_prod_right'
  rw [lint_lawL hg, lint_lawL mg]
  have h1 : ∫⁻ u in Ioi 0, φ u = ENNReal.ofReal (t ^ b) * ∫⁻ u in Ioi 0, φ (t ^ b * u) := by
    have h2 := congrArg (fun m : Measure ℝ => ∫⁻ u, φ u ∂m) (S04C2B.map_mul_vol h0)
    simp only [lintegral_map mφ (measurable_const_mul _), lintegral_smul_measure] at h2
    rw [h2, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]
  refine h1.trans (congrArg _ (lintegral_congr fun u => ?_))
  exact lens_scale B ht u hg

end CriticalFK.P284
