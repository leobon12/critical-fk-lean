import CriticalFK.P286Wedge

/-! P286, 22: the welded pair of chains as a measure on pairs of classes. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow chainWeight chainLaw chainLen setChainLen rate chainBy weldInt Q3_chain)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

/-- Two kernels which are images of densities, as one measure. -/
theorem lint_weld {Ω E C : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace C] (P : Measure Ω) [SFinite P]
    {D₁ D₂ : ℝ × Ω → ℝ≥0∞} {R₁ R₂ : ℝ × Ω → C} (d1 : Measurable D₁) (d2 : Measurable D₂) (r1 : Measurable R₁) (r2 : Measurable R₂)
    {K₁ K₂ : ℝ → Measure E} {q : E → C}
    (h1 : ∀ T, 0 < T → ∀ g : C → ℝ≥0∞, Measurable g → ∫⁻ e, g (q e) ∂K₁ T = ∫⁻ r, D₁ (T, r) * g (R₁ (T, r)) ∂P)
    (h2 : ∀ T, 0 < T → ∀ g : C → ℝ≥0∞, Measurable g → ∫⁻ e, g (q e) ∂K₂ T = ∫⁻ r, D₂ (T, r) * g (R₂ (T, r)) ∂P)
    {F : C × C → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂((((volume.restrict (Ioi (0 : ℝ))).prod (P.prod P)).withDensity fun p => D₁ (p.1, p.2.1) * D₂ (p.1, p.2.2)).map
      fun p => (R₁ (p.1, p.2.1), R₂ (p.1, p.2.2))) = weldInt K₁ K₂ fun e e' => F (q e, q e') := by
  have a1 : Measurable fun p : ℝ × Ω × Ω => (p.1, p.2.1) := by fun_prop
  have a2 : Measurable fun p : ℝ × Ω × Ω => (p.1, p.2.2) := by fun_prop
  have mD : Measurable fun p : ℝ × Ω × Ω => D₁ (p.1, p.2.1) * D₂ (p.1, p.2.2) := (d1.comp a1).mul (d2.comp a2)
  have mR : Measurable fun p : ℝ × Ω × Ω => (R₁ (p.1, p.2.1), R₂ (p.1, p.2.2)) := (r1.comp a1).prodMk (r2.comp a2)
  have mFR : Measurable fun p : ℝ × Ω × Ω => F (R₁ (p.1, p.2.1), R₂ (p.1, p.2.2)) := hF.comp mR
  rw [lintegral_map hF mR, lintegral_withDensity_eq_lintegral_mul _ mD mFR]
  refine (lintegral_prod _ (mD.mul mFR).aemeasurable).trans (setLIntegral_congr_fun measurableSet_Ioi fun T hT => ?_)
  have mT : Measurable fun x : Ω × Ω => (T, x) := measurable_const.prodMk measurable_id
  refine (lintegral_prod _ ((mD.mul mFR).comp mT).aemeasurable).trans ?_
  have mc : Measurable fun x : C × Ω => D₂ (T, x.2) * F (x.1, R₂ (T, x.2)) := by
    have a3 : Measurable fun x : C × Ω => (T, x.2) := by fun_prop
    exact (d2.comp a3).mul (hF.comp (measurable_fst.prodMk (r2.comp a3)))
  have e2 : ∀ c, ∫⁻ e', F (c, q e') ∂K₂ T = ∫⁻ r', D₂ (T, r') * F (c, R₂ (T, r')) ∂P := fun c =>
    h2 T hT (fun c' => F (c, c')) (hF.comp (measurable_const.prodMk measurable_id))
  simp only [e2]
  rw [h1 T hT (fun c => ∫⁻ r', D₂ (T, r') * F (c, R₂ (T, r')) ∂P) mc.lintegral_prod_right']
  refine lintegral_congr fun r => ?_
  have m4 : Measurable fun r' => D₂ (T, r') * F (R₁ (T, r), R₂ (T, r')) := mc.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_const_mul _ m4]
  exact lintegral_congr fun r' => mul_assoc _ _ _

variable {γ : ℝ}

/-- The density and the chain, for one bank. -/
def wD (γ : ℝ) (s : Side) (p : ℝ × RawChain HField) : ℝ≥0∞ := ENNReal.ofReal (bb γ * p.1 ^ (bb γ - 1)) * P281.upLen γ s p.2 ^ (-bb γ)
def wR (γ : ℝ) (s : Side) (p : ℝ × RawChain HField) : Chain (Bead γ) := plainBeads γ (setChainLen γ s p.1 (S41.upTo 1 p.2))

theorem meas_wD (γ : ℝ) (s : Side) : Measurable (wD γ s) :=
  (ENNReal.measurable_ofReal.comp ((measurable_fst.pow_const _).const_mul _)).mul (((P281.measurable_upLen γ s).comp measurable_snd).pow_const _)
theorem meas_wR (γ : ℝ) (s : Side) : Measurable (wR γ s) := (measurable_plainBeads γ).comp (meas_scaled γ s)

theorem by_wD (γ : ℝ) (s : Side) (T : ℝ) (g : Chain (Bead γ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ e, g (plainBeads γ e) ∂chainBy γ (chainWeight γ) s T = ∫⁻ r, wD γ s (T, r) * g (wR γ s (T, r)) ∂chainLaw γ (chainWeight γ) := by
  rw [lint_by s T (F := fun e => g (plainBeads γ e)) (hg.comp (measurable_plainBeads γ)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun r => (mul_assoc _ _ _).symm

/-- `∫ dT D_w(·,T) ⊗ D_w(T,·)` on pairs of classes. -/
def Wd (γ : ℝ) : Measure (DD γ) :=
  ((((volume.restrict (Ioi (0 : ℝ))).prod ((chainLaw γ (chainWeight γ)).prod (chainLaw γ (chainWeight γ)))).withDensity
    fun p => wD γ .right (p.1, p.2.1) * wD γ .left (p.1, p.2.2)).map fun p => (wR γ .right (p.1, p.2.1), wR γ .left (p.1, p.2.2)))

theorem lint_Wd {F : DD γ → ℝ≥0∞} (hF : Measurable F) : ∫⁻ x, F x ∂Wd γ =
    weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left) fun r r' => F (plainBeads γ r, plainBeads γ r') :=
  lint_weld (chainLaw γ (chainWeight γ)) (meas_wD γ _) (meas_wD γ _) (meas_wR γ _) (meas_wR γ _) (fun T _ => by_wD γ .right T) (fun T _ => by_wD γ .left T) hF

/-- The welded integral only sees what holds almost everywhere. -/
theorem weld_congr {F F' : DD γ → ℝ≥0∞} {p : ℝ → DD γ → Prop}
    (hp : ∀ᵐ T ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ r ∂chainBy γ (chainWeight γ) .right T, ∀ᵐ r' ∂chainBy γ (chainWeight γ) .left T,
      p T (plainBeads γ r, plainBeads γ r')) (h : ∀ T, 0 < T → ∀ x, p T x → F x = F' x) :
    weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left) (fun r r' => F (plainBeads γ r, plainBeads γ r')) =
      weldInt (chainBy γ (chainWeight γ) .right) (chainBy γ (chainWeight γ) .left) (fun r r' => F' (plainBeads γ r, plainBeads γ r')) := by
  unfold weldInt
  refine lintegral_congr_ae ?_
  filter_upwards [hp, ae_restrict_mem measurableSet_Ioi] with T h1 hT
  exact lintegral_congr_ae (h1.mono fun r hr => lintegral_congr_ae (hr.mono fun r' hr' => h T hT _ hr'))

/-- The common length is `T` for both chains. -/
theorem weld_len (Q : Q3_chain) (h : NearBelow γ) : ∀ T, 0 < T → ∀ᵐ r ∂chainBy γ (chainWeight γ) .right T, ∀ᵐ r' ∂chainBy γ (chainWeight γ) .left T,
    ell (cu γ) γ (plainBeads γ r, plainBeads γ r') = ENNReal.ofReal T ∧
      S13V.sumOf (fl (cu γ) γ .left) (plainBeads γ r') = ENNReal.ofReal T := fun T hT => by
  have h3 := (Q γ (below' h)).2.2.1
  filter_upwards [(h3 .right T hT).2.2, ae_by h .right T] with r a b
  filter_upwards [(h3 .left T hT).2.2, ae_by h .left T] with r' a' b'
  exact ⟨((tot_plain r .right).trans (tot_len (b .right))).trans a.2, ((tot_plain r' .left).trans (tot_len (b' .left))).trans a'.2⟩

end CriticalFK.P286
