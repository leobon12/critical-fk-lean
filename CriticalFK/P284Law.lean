import CriticalFK.P284Up
import MoT.S04C2BA

/-! P284: the scaling of the Poisson list and the lengths `chainBy` (clauses 3 and 4 of `Q3_chain`, for a general bead measure `ν`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ b : ℝ} {ν : Measure HField}

/-! ## The enumeration does not matter -/

theorem std_field : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

theorem pointMeasure_same {X : Type} [MeasurableSpace X] {r r' : ℕ → Option X} (h : Sk04.SamePoints r r') : pointMeasure r = pointMeasure r' := by
  obtain ⟨e, he⟩ := h
  refine Measure.ext fun A hA => ?_
  rw [S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ hA]
  have key : ∀ r : ℕ → Option X, ∑' n, (r n).elim 0 (A.indicator (1 : X → ℝ≥0∞)) =
      ∑' n : {n // (r n).isSome}, A.indicator (1 : X → ℝ≥0∞) ((r n).get n.2) := fun r => by
    rw [← tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome})]
    · refine tsum_congr fun n => ?_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 n.2
      simp only [hx, Option.elim_some, Option.get_some]
    · intro n hn
      by_contra hn'
      have : r n = none := by simpa using hn'
      exact hn (by simp [this])
  rw [key, key, ← e.tsum_eq]
  exact tsum_congr fun n => by rw [he]

theorem pointMeasure_upTo (u : ℝ) (r : RawChain HField) : pointMeasure (upTo u r) = (pointMeasure r).restrict {q | q.1 ≤ u} := by
  have m0 : MeasurableSet {q : ℝ × HField | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ (hA.inter m0)]
  refine tsum_congr fun n => ?_
  unfold upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [show lab r n = q.1 by simp [lab, h]]
    by_cases h' : q.1 ≤ u
    · simp only [h', ite_true, Option.elim_some]
      by_cases hq : q ∈ A <;> simp [indicator, hq, h']
    · simp only [h', ite_false, Option.elim_some, Option.elim_none]
      simp [indicator, h']

theorem same_upTo (u : ℝ) {r r' : RawChain HField} (h : Sk04.SamePoints r r') : Sk04.SamePoints (upTo u r) (upTo u r') := by
  have := std_field
  exact S04J1.samePoints_of_pointMeasure (by rw [pointMeasure_upTo, pointMeasure_upTo, pointMeasure_same h])

/-! ## Scaling -/

/-- The new label and the new field. -/
def tau (γ b a : ℝ) (p : ℝ × HField) : ℝ × HField := (Real.exp (γ / 2 * b * a) * p.1, IGBlueprint.shift p.2 a)

theorem measurable_tau (γ b a : ℝ) : Measurable (tau γ b a) :=
  (measurable_fst.const_mul _).prodMk (S04C3.meas_shift measurable_snd measurable_const)

theorem map_tau (B : BD γ b ν) (a : ℝ) : (S04J0.labelled ν).map (tau γ b a) = S04J0.labelled ν := by
  have := B.sf
  have h0 := Real.exp_pos (γ / 2 * b * a)
  have e : tau γ b a = Prod.map (fun x => Real.exp (γ / 2 * b * a) * x) fun h => IGBlueprint.shift h a := rfl
  have m2 : Measurable fun h : HField => IGBlueprint.shift h a := S04C3.meas_shift measurable_id measurable_const
  rw [e, ← Measure.map_prod_map _ _ (measurable_const_mul _) m2, S04C2B.map_mul_vol h0, B.shift, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 h0).le, inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one, one_smul]

/-- The list with new labels and fields. -/
def big (γ b a : ℝ) (r : RawChain HField) : RawChain HField := fun n => (r n).map (tau γ b a)

theorem measurable_big (γ b a : ℝ) : Measurable (big γ b a) :=
  measurable_pi_iff.2 fun n => (measurable_option_map (measurable_tau γ b a)).comp (measurable_pi_apply n)

/-- **The law of the list does not change**, for functions which do not see the enumeration. -/
theorem scale_law [SigmaFinite ν] (B : BD γ b ν) (a : ℝ) {Y : Type} [MeasurableSpace Y] {Q : RawChain HField → Y} (hQ : Measurable Q)
    (hinv : ∀ r r', Sk04.SamePoints r r' → Q r = Q r') : (PP ν).map (fun r => Q (big γ b a r)) = (PP ν).map Q := by
  have := std_field
  have h1 : Lev.IsPoisson (fun r => pointMeasure (big γ b a r)) (S04J0.labelled ν) (PP ν) := by
    have h2 := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq (S04J0.labelled ν)) (measurable_tau γ b a)
    rw [map_tau B] at h2
    have e : (fun r : RawChain HField => pointMeasure (big γ b a r)) = fun r => (pointMeasure r).map (tau γ b a) :=
      funext fun r => S04C2B.pointMeasure_map r (measurable_tau γ b a)
    rw [e]; exact h2
  exact (S04J1.law_of_samePoints (measurable_big γ b a).aemeasurable h1 hQ hinv).2

theorem upTo_big (a u : ℝ) (r : RawChain HField) : upTo (Real.exp (γ / 2 * b * a) * u) (big γ b a r) = big γ b a (upTo u r) := by
  funext n
  cases h : r n with
  | none => simp [upTo, big, h]
  | some q =>
    have l1 : lab r n = q.1 := by simp [lab, h]
    have l2 : lab (big γ b a r) n = Real.exp (γ / 2 * b * a) * q.1 := by simp [lab, big, h, tau]
    have l3 : big γ b a r n = some (tau γ b a q) := by simp [big, h]
    show (if lab (big γ b a r) n ≤ _ then big γ b a r n else none) = Option.map _ (if lab r n ≤ u then r n else none)
    rw [l1, l2, l3, h]
    by_cases h' : q.1 ≤ u
    · rw [ite_eq_left h', ite_eq_left ((mul_le_mul_iff_right₀ (Real.exp_pos _)).2 h')]; rfl
    · rw [ite_eq_right h', ite_eq_right fun h2 => h' ((mul_le_mul_iff_right₀ (Real.exp_pos _)).1 h2)]; rfl

theorem plain_big (a : ℝ) (r : RawChain HField) : plainBeads γ (big γ b a r) = plainBeads γ (allShift a r) :=
  Sk04.plainBeads_relabel γ (Real.exp_pos _) a r

/-- The chain up to `u` is the chain up to 1 with a constant. -/
theorem law_upTo [SigmaFinite ν] (B : BD γ b ν) {u : ℝ} (hu : 0 < u) {Φ : Chain (Bead γ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ r, Φ (plainBeads γ (upTo u r)) ∂PP ν = ∫⁻ r, Φ (plainBeads γ (allShift (2 / (γ * b) * Real.log u) (upTo 1 r))) ∂PP ν := by
  have h0 := B.γpos
  have h1 := B.bpos
  set a := 2 / (γ * b) * Real.log u with ha
  have eu : Real.exp (γ / 2 * b * a) = u := by
    rw [ha, show γ / 2 * b * (2 / (γ * b) * Real.log u) = Real.log u by field_simp, Real.exp_log hu]
  have mQ : Measurable fun r : RawChain HField => plainBeads γ (upTo u r) := (measurable_plainBeads γ).comp (measurable_upTo' u)
  have h2 := scale_law B a mQ fun r r' h => Sk04.plainBeads_inv γ _ _ (same_upTo u h)
  have e : ∀ r : RawChain HField, plainBeads γ (upTo u (big γ b a r)) = plainBeads γ (allShift a (upTo 1 r)) := fun r => by
    have h3 := upTo_big (γ := γ) (b := b) a 1 r
    rw [eu, mul_one] at h3
    rw [h3, plain_big]
  calc ∫⁻ r, Φ (plainBeads γ (upTo u r)) ∂PP ν = ∫⁻ c, Φ c ∂(PP ν).map fun r => plainBeads γ (upTo u r) := (lintegral_map hΦ mQ).symm
    _ = ∫⁻ c, Φ c ∂(PP ν).map fun r => plainBeads γ (upTo u (big γ b a r)) := by rw [h2]
    _ = ∫⁻ r, Φ (plainBeads γ (upTo u (big γ b a r))) ∂PP ν := lintegral_map hΦ (mQ.comp (measurable_big γ b a))
    _ = _ := by simp only [e]

/-- The substitution `u = (T/τ)^b`. -/
theorem subst_len (hb : 0 < b) (hγ : 0 < γ) {τ : ℝ} (hτ : 0 < τ) (G : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi 0, G (2 / (γ * b) * Real.log u) = ∫⁻ T in Ioi 0, ENNReal.ofReal (b * T ^ (b - 1)) * ENNReal.ofReal (τ ^ (-b)) * G (2 / γ * Real.log (T / τ)) := by
  have hd : ∀ T ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun T : ℝ => (T / τ) ^ b) (b * T ^ (b - 1) * τ ^ (-b)) (Ioi 0) T := fun T hT => by
    have h1 := ((hasDerivAt_id T).div_const τ).rpow_const (p := b) (Or.inl (div_pos hT hτ).ne')
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    rw [Real.div_rpow (le_of_lt hT) hτ.le, Real.rpow_neg hτ.le, Real.rpow_sub_one hτ.ne']
    have := (Real.rpow_pos_of_pos hτ b).ne'
    field_simp
  have hi : InjOn (fun T : ℝ => (T / τ) ^ b) (Ioi 0) := fun x hx y hy h => by
    have h2 := (Real.rpow_left_inj (div_pos hx hτ).le (div_pos hy hτ).le hb.ne').1 h
    exact (div_left_inj' hτ.ne').1 h2
  have im : (fun T : ℝ => (T / τ) ^ b) '' Ioi 0 = Ioi 0 := by
    ext u
    refine ⟨fun ⟨T, hT, e⟩ => e ▸ Real.rpow_pos_of_pos (div_pos hT hτ) b, fun hu => ⟨τ * u ^ b⁻¹, mul_pos hτ (Real.rpow_pos_of_pos hu _), ?_⟩⟩
    show (τ * u ^ b⁻¹ / τ) ^ b = u
    rw [mul_div_cancel_left₀ _ hτ.ne', Real.rpow_inv_rpow (le_of_lt hu) hb.ne']
  rw [← im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hd hi, im]
  refine setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_
  have hT0 : (0 : ℝ) < T := hT
  have h3 : 0 < b * T ^ (b - 1) := mul_pos hb (Real.rpow_pos_of_pos hT0 _)
  show ENNReal.ofReal |b * T ^ (b - 1) * τ ^ (-b)| * G (2 / (γ * b) * Real.log ((T / τ) ^ b)) = _
  rw [abs_of_pos (mul_pos h3 (Real.rpow_pos_of_pos hτ _)), ENNReal.ofReal_mul h3.le, Real.log_rpow (div_pos hT0 hτ)]
  congr 2
  field_simp

/-- `chainUpTo` and `chainBy` for a general bead measure. -/
def upToν (ν : Measure HField) [SFinite ν] : Measure (RawChain HField) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (PP ν)).map fun p => upTo p.1 p.2

def byν (γ b : ℝ) (ν : Measure HField) [SFinite ν] (s : Side) (T : ℝ) : Measure (RawChain HField) :=
  ENNReal.ofReal (b * T ^ (b - 1)) • ((PP ν).withDensity fun r => chainLen γ s (upTo 1 r) ^ (-b)).map fun r => setChainLen γ s T (upTo 1 r)

theorem lint_upToν [SFinite ν] {F : RawChain HField → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F r ∂upToν ν = ∫⁻ u in Ioi 0, ∫⁻ r, F (upTo u r) ∂PP ν := by
  unfold upToν
  rw [lintegral_map hF measurable_upTo]
  exact lintegral_prod (fun p : ℝ × RawChain HField => F (upTo p.1 p.2)) (hF.comp measurable_upTo).aemeasurable

theorem measurable_w (γ b : ℝ) (s : Side) : Measurable fun r : RawChain HField => chainLen γ s (upTo 1 r) ^ (-b) :=
  ((measurable_chainLen γ s).comp (measurable_upTo' 1)).pow_const _

theorem measurable_one_len (γ : ℝ) (s : Side) : Measurable fun r : RawChain HField => (chainLen γ s (upTo 1 r)).toReal :=
  ((measurable_chainLen γ s).comp (measurable_upTo' 1)).ennreal_toReal

theorem measurable_moved {Ψ : RawChain HField → ℝ≥0∞} (hΨ : Measurable Ψ) (γ : ℝ) (s : Side) :
    Measurable fun p : RawChain HField × ℝ => Ψ (setChainLen γ s p.2 (upTo 1 p.1)) :=
  hΨ.comp (measurable_allShift.comp (((Real.measurable_log.comp (measurable_snd.div ((measurable_one_len γ s).comp measurable_fst))).const_mul (2 / γ)).prodMk
    ((measurable_upTo' 1).comp measurable_fst)))

/-- One list: all constants, by the label or by the length. -/
theorem one_list {r : RawChain HField} (hr : Full γ r) (hb : 0 < b) (hγ : 0 < γ) (s : Side) (Ψ : RawChain HField → ℝ≥0∞) :
    ∫⁻ u in Ioi 0, Ψ (allShift (2 / (γ * b) * Real.log u) (upTo 1 r)) =
      ∫⁻ T in Ioi 0, ENNReal.ofReal (b * T ^ (b - 1)) * (chainLen γ s (upTo 1 r) ^ (-b) * Ψ (setChainLen γ s T (upTo 1 r))) := by
  have h1 := hr.len_pos s one_pos
  have h2 := hr.len_lt s 1
  have h3 := ENNReal.toReal_pos h1.ne' h2.ne
  have h4 : ENNReal.ofReal ((chainLen γ s (upTo 1 r)).toReal ^ (-b)) = chainLen γ s (upTo 1 r) ^ (-b) := by
    rw [← ENNReal.ofReal_rpow_of_pos h3, ENNReal.ofReal_toReal h2.ne]
  rw [subst_len hb hγ h3 fun a => Ψ (allShift a (upTo 1 r))]
  refine lintegral_congr fun T => ?_
  rw [h4, mul_assoc, setChainLen_eq]

/-- One length. -/
theorem one_len [SFinite ν] {Ψ : RawChain HField → ℝ≥0∞} (hΨ : Measurable Ψ) (s : Side) (T : ℝ) :
    ∫⁻ r, ENNReal.ofReal (b * T ^ (b - 1)) * (chainLen γ s (upTo 1 r) ^ (-b) * Ψ (setChainLen γ s T (upTo 1 r))) ∂PP ν = ∫⁻ r, Ψ r ∂byν γ b ν s T := by
  have m1 : Measurable fun r : RawChain HField => setChainLen γ s T (upTo 1 r) := (measurable_setChainLen γ s T).comp (measurable_upTo' 1)
  refine (lintegral_const_mul _ ((measurable_w γ b s).mul (hΨ.comp m1))).trans ?_
  unfold byν
  rw [lintegral_smul_measure, lintegral_map hΨ m1]
  exact congrArg _ (lintegral_withDensity_eq_lintegral_mul (PP ν) (measurable_w γ b s) (hΨ.comp m1)).symm

/-- **Clause 4.** -/
theorem by_law [SigmaFinite ν] (B : BD γ b ν) (s : Side) {Φ : Chain (Bead γ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ r, Φ (plainBeads γ r) ∂upToν ν = ∫⁻ T in Ioi 0, ∫⁻ r, Φ (plainBeads γ r) ∂byν γ b ν s T := by
  obtain ⟨Ψ, eΨ⟩ : ∃ Ψ : RawChain HField → ℝ≥0∞, Ψ = fun r => Φ (plainBeads γ r) := ⟨_, rfl⟩
  have mΨ : Measurable Ψ := by rw [eΨ]; exact hΦ.comp (measurable_plainBeads γ)
  have h1 : ∫⁻ r, Ψ r ∂upToν ν = ∫⁻ u in Ioi 0, ∫⁻ r, Ψ (allShift (2 / (γ * b) * Real.log u) (upTo 1 r)) ∂PP ν := by
    rw [lint_upToν mΨ]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [eΨ]; exact law_upTo B hu hΦ
  have m2 : Measurable fun p : ℝ × RawChain HField => Ψ (allShift (2 / (γ * b) * Real.log p.1) (upTo 1 p.2)) :=
    mΨ.comp (measurable_allShift.comp (((Real.measurable_log.comp measurable_fst).const_mul _).prodMk ((measurable_upTo' 1).comp measurable_snd)))
  have h2 := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := PP ν) (f := fun u r => Ψ (allShift (2 / (γ * b) * Real.log u) (upTo 1 r))) m2.aemeasurable
  have h3 : ∫⁻ r, (∫⁻ u in Ioi 0, Ψ (allShift (2 / (γ * b) * Real.log u) (upTo 1 r))) ∂PP ν =
      ∫⁻ r, (∫⁻ T in Ioi 0, ENNReal.ofReal (b * T ^ (b - 1)) * (chainLen γ s (upTo 1 r) ^ (-b) * Ψ (setChainLen γ s T (upTo 1 r)))) ∂PP ν :=
    lintegral_congr_ae ((ae_full B).mono fun r hr => one_list hr B.bpos B.γpos s Ψ)
  have mT : Measurable fun T : ℝ => ENNReal.ofReal (b * T ^ (b - 1)) := ((measurable_id.pow_const _).const_mul b).ennreal_ofReal
  have m4 : Measurable fun p : RawChain HField × ℝ => ENNReal.ofReal (b * p.2 ^ (b - 1)) * (chainLen γ s (upTo 1 p.1) ^ (-b) * Ψ (setChainLen γ s p.2 (upTo 1 p.1))) :=
    (mT.comp measurable_snd).mul (((measurable_w γ b s).comp measurable_fst).mul (measurable_moved mΨ γ s))
  have h4 := lintegral_lintegral_swap (μ := PP ν) (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun r T => ENNReal.ofReal (b * T ^ (b - 1)) * (chainLen γ s (upTo 1 r) ^ (-b) * Ψ (setChainLen γ s T (upTo 1 r)))) m4.aemeasurable
  have h5 := h1.trans (h2.trans (h3.trans (h4.trans (lintegral_congr fun T => one_len mΨ s T))))
  rw [eΨ] at h5
  exact h5

end CriticalFK.P284
