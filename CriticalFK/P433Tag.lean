import CriticalFK.P433ObsM
import CriticalFK.P433Sub
import CriticalFK.P284Scale

/-! P433, part P: the beads with a point sampled by length on the right bank, in terms of the tagged free field, with the length on the
left as the variable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.For MoT.Sk24t MoT.S24BRB
open CriticalFK.P283 (hl)
open scoped ENNReal NNReal
namespace CriticalFK.P433

variable {η a : ℝ}

/-- The test: lengths of the set `S` and of the right side of `p`, and the state seen from `p`. -/
def obs (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η p : ℝ) (S : Set ℝ) (k : HField) : ℝ≥0∞ :=
  χ ((ln η k S).toReal, (ln η k (Ioi p)).toReal) * G (Sta η p k)

/-- The test at the tag. -/
def thE (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η : ℝ) (k : HField) : ℝ≥0∞ := obs χ G η (Real.exp 1) (Ioo 0 (Real.exp 1)) k

/-- The points of the right bank, sampled by length. -/
def JJ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η : ℝ) (h : HField) : ℝ≥0∞ := ∫⁻ t in Ioi (0 : ℝ), obs χ G η t (Ioo 0 t) h ∂ln η h

/-- The length on the left. -/
def lf (η : ℝ) (h : HField) : ℝ≥0∞ := ln η h (Iio 0)

theorem measurable_lf : Measurable (lf η) := measurable_ln measurableSet_Iio

variable {χ : ℝ × ℝ → ℝ≥0∞} {G : S04.DiskState → ℝ≥0∞}

theorem measurable_obs (mχ : Measurable χ) (mG : Measurable G) (p : ℝ) {S : Set ℝ} (hS : MeasurableSet S) : Measurable (obs χ G η p S) :=
  (mχ.comp ((measurable_ln hS).ennreal_toReal.prodMk (measurable_ln measurableSet_Ioi).ennreal_toReal)).mul (mG.comp (measurable_Sta η p))

theorem measurable_thE (mχ : Measurable χ) (mG : Measurable G) : Measurable (thE χ G η) := measurable_obs mχ mG _ measurableSet_Ioo

/-- The rules under a dilation. -/
theorem at_tag (hη : η ∈ Ioo (0 : ℝ) 2) {h : HField} (H : Fi η h) {t : ℝ} (ht : 0 < t) :
    lf η (atTag η 1 (h, t)) = lf η h ∧ thE χ G η (atTag η 1 (h, t)) = obs χ G η t (Ioo 0 t) h := by
  have hs : 0 < t * Real.exp (-1) := mul_pos ht (Real.exp_pos _)
  set s := t * Real.exp (-1) with hs'
  have e0 : atTag η 1 (h, t) = chg η hWin (mulChart (s : ℂ)) h := rfl
  have es : s * Real.exp 1 = t := by rw [hs', mul_assoc, ← Real.exp_add]; simp
  have hm : Measurable fun x : ℝ => s⁻¹ * x := by fun_prop
  have hsi := inv_pos.2 hs
  have r : ∀ {B : Set ℝ}, MeasurableSet B → ln η (chg η hWin (mulChart (s : ℂ)) h) B = ln η h ((fun x => s⁻¹ * x) ⁻¹' B) := fun hB => by
    rw [ln_dil hη H.edge hs, Measure.map_apply hm hB]
  have i1 : ∀ x : ℝ, s⁻¹ * x < Real.exp 1 ↔ x < t := fun x => by rw [inv_mul_lt_iff₀ hs, es]
  have i2 : ∀ x : ℝ, Real.exp 1 < s⁻¹ * x ↔ t < x := fun x => by rw [lt_inv_mul_iff₀ hs, es]
  rw [e0]
  constructor
  · unfold lf
    rw [r measurableSet_Iio]
    congr 1; ext x
    show s⁻¹ * x < 0 ↔ x < 0
    rw [mul_neg_iff]; exact ⟨fun h => h.elim (fun h => h.2) fun h => absurd h.1 (not_lt.2 hsi.le), fun h => Or.inl ⟨hsi, h⟩⟩
  · unfold thE obs
    rw [r measurableSet_Ioo, r measurableSet_Ioi, Sta_dil hη H hs, es]
    congr 4
    · congr 1; ext x
      show 0 < s⁻¹ * x ∧ s⁻¹ * x < Real.exp 1 ↔ 0 < x ∧ x < t
      rw [i1, mul_pos_iff_of_pos_left hsi]
    · congr 1; ext x
      exact i2 x

/-- **The Palm formula** for a function of the length on the left. -/
theorem bead_form (hη : η ∈ Ioo (0 : ℝ) 2) (ha : 0 < a) : ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧ ∀ (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (ψ : ℝ≥0∞ → ℝ≥0∞),
    Measurable χ → Measurable G → Measurable ψ → (∀ y, ψ y ≠ ⊤) → ∫⁻ h, ψ (lf η h) * JJ χ G η h ∂beadMeasure η a =
      C * ∫⁻ g, (∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((η / 2 - a) * u)) * (ψ (lf η (tagFld η a 1 g u)) * thE χ G η (tagFld η a 1 g u))) ∂freeH := by
  obtain ⟨C, hC, hCt, h⟩ := (n8 hη ha).1
  set E := ENNReal.ofReal (Real.exp (η / 2 * (η / 2 - a) * |1|))
  have hE : 0 < E := ENNReal.ofReal_pos.2 (Real.exp_pos _)
  refine ⟨cL η * (C * E), ENNReal.mul_pos (cL_pos hη) (ENNReal.mul_pos hC.ne' hE.ne').ne',
    ENNReal.mul_lt_top (cL_top hη).lt_top (ENNReal.mul_lt_top hCt ENNReal.ofReal_lt_top), fun χ G ψ mχ mG mψ hψ => ?_⟩
  have mF : Measurable fun k => ψ (lf η k) * thE χ G η k := (mψ.comp measurable_lf).mul (measurable_thE mχ mG)
  have h1 := h 1 _ mF
  have mt : Measurable fun q : HField × ℝ => tagFld η a 1 q.1 q.2 := S24N12.measurable_tagFld η a 1
  have m2 : Measurable fun q : HField × ℝ => ENNReal.ofReal (Real.exp ((η / 2 - a) * q.2)) * (ψ (lf η (tagFld η a 1 q.1 q.2)) * thE χ G η (tagFld η a 1 q.1 q.2)) :=
    (by fun_prop : Measurable fun q : HField × ℝ => ENNReal.ofReal (Real.exp ((η / 2 - a) * q.2))).mul (mF.comp mt)
  have h2 : ∫⁻ h, ψ (lf η h) * JJ χ G η h ∂beadMeasure η a = cL η * ∫⁻ h, ∫⁻ t in Ioi (0 : ℝ), ψ (lf η (atTag η 1 (h, t))) * thE χ G η (atTag η 1 (h, t)) ∂qLen η h ∂beadMeasure η a := by
    rw [← lintegral_const_mul' _ _ (cL_top hη)]
    refine lintegral_congr_ae ((bead_Fi hη ha).mono fun h H => ?_)
    show ψ (lf η h) * JJ χ G η h = _
    unfold JJ
    rw [ln_lt hη h, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, mul_left_comm]
    congr 1
    rw [← lintegral_const_mul' _ _ (hψ _)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [(at_tag (χ := χ) (G := G) hη H ht).1, (at_tag (χ := χ) (G := G) hη H ht).2]
  rw [h2, h1, mul_assoc (cL η)]
  congr 2
  have mfr : SFinite freeH := by unfold freeH; infer_instance
  rw [lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun u => ?_
  exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- The Borel version of `JJ`. -/
def JB (χ : ℝ × ℝ → ℝ≥0∞) (G : S04.DiskState → ℝ≥0∞) (η : ℝ) (h : HField) : ℝ≥0∞ :=
  ∫⁻ t, (Ioi (0 : ℝ)).indicator (fun t => thE χ G η (S24N12.dilTag η 1 (h, t))) t ∂(fv (ln η h) : Measure ℝ)

theorem JJ_eq (hη : η ∈ Ioo (0 : ℝ) 2) {h : HField} (H : Fi η h) :
    JJ χ G η h = JB χ G η h := by
  rw [JB, fv_coe (H.lt hη), lintegral_indicator measurableSet_Ioi]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp only [S24N12.dilTag_eq 1 h ht]
  exact ((at_tag hη H ht).2).symm

theorem measurable_JB (mχ : Measurable χ) (mG : Measurable G) :
    Measurable (JB χ G η) := by
  have m1 : Measurable fun q : HField × ℝ => S24N12.dilTag η 1 q := S24N12.measurable_dilTag η 1
  have m2 : Measurable fun q : HField × ℝ => (Ioi (0 : ℝ)).indicator (fun t => thE χ G η (S24N12.dilTag η 1 (q.1, t))) q.2 := by
    have h1 : Measurable fun q : HField × ℝ => thE χ G η (S24N12.dilTag η 1 q) := (measurable_thE mχ mG).comp m1
    exact h1.indicator (s := {q : HField × ℝ | 0 < q.2}) (measurableSet_lt measurable_const measurable_snd)
  exact P435.measurable_lint (measurable_fvM (P285.measurable_lenM η)) (fun _ => inferInstance) m2

theorem ae_mk_shift (η a : ℝ) (hη : 0 < η) : ∀ᵐ ω ∂twoSided.prod latL, ∀ m : ℝ, beadOf η a 2 (ω, m) = shift (hl a η ω) m := by
  have e : wedgeDrift η (η * a + η ^ 2 / 2) = a := by unfold wedgeDrift; field_simp; ring
  filter_upwards [P284.ae_bead_shift η (η * a + η ^ 2 / 2)] with ω h m
  have := h m
  rwa [P283.beadShape_eq, e] at this

/-- Integrals over the bead measure on the sample space. -/
theorem bead_noise (hη : η ∈ Ioo (0 : ℝ) 2) {F F' : HField → ℝ≥0∞} (mF : Measurable F) (e : ∀ᵐ h ∂beadMeasure η a, F' h = F h) :
    ∫⁻ h, F' h ∂beadMeasure η a = ∫⁻ ω, (∫⁻ m : ℝ, ENNReal.ofReal (a * Real.exp (-(a * m))) * F (shift (hl a η ω) m)) ∂twoSided.prod latL := by
  have e1 : wedgeDrift η (η * a + η ^ 2 / 2) = a := by unfold wedgeDrift; have := hη.1; field_simp; ring
  have m0 : AEMeasurable (beadOf η a 2) ((fieldSample hWin latH).prod (maxInt 2 a)) := by
    have h1 : AEMeasurable (fun q : (TwoSided × HField) × ℝ => shift (hl a η q.1) q.2) ((fieldSample hWin latH).prod (maxInt 2 a)) :=
      (S04C3.meas_shift ((P283.measurable_hl a η).comp measurable_fst) measurable_snd).aemeasurable
    refine h1.congr ?_
    have h2 := Measure.quasiMeasurePreserving_fst (μ := fieldSample hWin latH) (ν := maxInt 2 a) |>.ae (ae_mk_shift η a hη.1)
    filter_upwards [h2] with q h using (h q.2).symm
  rw [lintegral_congr_ae e]
  unfold beadMeasure
  rw [lintegral_map' mF.aemeasurable m0, lintegral_prod (fun q => F (beadOf η a 2 q)) (mF.comp_aemeasurable m0)]
  refine lintegral_congr_ae ((ae_mk_shift η a hη.1).mono fun ω h => ?_)
  have mg : Measurable fun m : ℝ => F (shift (hl a η ω) m) := mF.comp (S04C3.meas_shift measurable_const measurable_id)
  have m1 : Measurable fun m : ℝ => ENNReal.ofReal (2 * a / 2 * Real.exp (-(2 * a / 2) * m)) := by fun_prop
  simp only [h]
  unfold maxInt
  rw [lintegral_withDensity_eq_lintegral_mul _ m1 mg]
  refine lintegral_congr fun m => ?_
  show ENNReal.ofReal _ * _ = _
  rw [show 2 * a / 2 = a by ring, neg_mul]

end CriticalFK.P433
