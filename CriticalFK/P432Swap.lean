import CriticalFK.P432Palm

/-! P432, part 14 (laws of chains): exchange of the sum over the beads with integrals. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 afterBead beforeBead)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

instance : SigmaFinite D3 := P430.sigmaFinite_D3
instance : SFinite D1 := by unfold D1 S41.chainUpTo; infer_instance

variable {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z]

theorem elim_int {X : Type} (ν : Measure Z) (o : Option X) (f : Z → X → ℝ≥0∞) : ∫⁻ z, o.elim 0 (f z) ∂ν = o.elim 0 fun p => ∫⁻ z, f z p ∂ν := by
  cases o <;> simp
theorem elim_aem {X : Type} (ν : Measure Z) (o : Option X) {f : Z → X → ℝ≥0∞} (hf : ∀ p, Measurable fun z => f z p) :
    AEMeasurable (fun z => o.elim 0 (f z)) ν := by
  cases o
  exacts [measurable_const.aemeasurable, (hf _).aemeasurable]
theorem elim_mul {X : Type} (c : ℝ≥0∞) (o : Option X) (f : X → ℝ≥0∞) : c * o.elim 0 f = o.elim 0 fun p => c * f p := by
  cases o <;> simp

/-- The sum over the beads and an integral. -/
theorem pal_int (ν : Measure Z) [SFinite ν] {E : (Y × Z) × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) (y : Y) (x : Cn) :
    ∫⁻ z, pal E ((y, z), x) ∂ν = pal (fun q : Y × Cn × HField × Cn => ∫⁻ z, E ((q.1, z), q.2) ∂ν) (y, x) := by
  unfold pal pick
  have hm : ∀ q : Cn × HField × Cn, Measurable fun z => E ((y, z), q) := fun q => hE.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  let g : ℕ → ℝ × HField → Cn × HField × Cn := fun n p => (plainBeads 2 (beforeBead (P437.code2 x) n), p.2, plainBeads 2 (afterBead (P437.code2 x) n))
  exact (lintegral_tsum (β := ℕ) (f := fun n z => (P437.code2 x n).elim 0 fun p => E ((y, z), g n p)) fun n => elim_aem ν _ fun p => hm (g n p)).trans
    (tsum_congr fun n => elim_int ν (P437.code2 x n) fun z p => E ((y, z), g n p))

theorem measurable_inner (ν : Measure Z) [SFinite ν] {E : (Y × Z) × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) :
    Measurable fun q : Y × Cn × HField × Cn => ∫⁻ z, E ((q.1, z), q.2) ∂ν :=
  Measurable.lintegral_prod_right' (f := fun p : (Y × Cn × HField × Cn) × Z => E ((p.1.1, p.2), p.1.2))
    (hE.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd))

/-- A factor which does not depend on the bead. -/
theorem pal_congr {E E' : Y × Cn × HField × Cn → ℝ≥0∞} {y : Y} (x : Cn) (h : ∀ q, E (y, q) = E' (y, q)) : pal E (y, x) = pal E' (y, x) :=
  tsum_congr fun n => by simp only [h]

theorem pal_mul (c : ℝ≥0∞) (E : Y × Cn × HField × Cn → ℝ≥0∞) (y : Y) (x : Cn) : c * pal E (y, x) = pal (fun q => c * E q) (y, x) := by
  unfold pal pick
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => elim_mul c _ _

/-- A parameter can be moved. -/
theorem pal_param {Y' : Type} [MeasurableSpace Y'] (E : Y × Cn × HField × Cn → ℝ≥0∞) (f : Y' → Y) (y : Y') (x : Cn) :
    pal E (f y, x) = pal (fun q : Y' × Cn × HField × Cn => E (f q.1, q.2)) (y, x) := rfl

/-- Three integrals: the last one first. -/
theorem swap₃ {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ]
    [SFinite ν] [SFinite ρ] {f : A × B × C → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, ∫⁻ b, ∫⁻ c, f (a, b, c) ∂ρ ∂ν ∂μ = ∫⁻ b, ∫⁻ c, ∫⁻ a, f (a, b, c) ∂μ ∂ρ ∂ν := by
  rw [lintegral_lintegral_swap (f := fun a b => ∫⁻ c, f (a, b, c) ∂ρ)]
  · refine lintegral_congr fun b => ?_
    exact lintegral_lintegral_swap (f := fun a c => f (a, b, c)) (hf.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
  · exact (Measurable.lintegral_prod_right' (f := fun p : (A × B) × C => f (p.1.1, p.1.2, p.2))
      (hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))).aemeasurable

/-- A translation of a half-line. -/
theorem move_half {c : ℝ} (hc : 0 ≤ c) (w g : ℝ → ℝ≥0∞) : ∫⁻ s in Ioi (0 : ℝ), w s * g (s + c) =
    ∫⁻ T in Ioi (0 : ℝ), (if c < T then w (T - c) else 0) * g T := by
  have e1 : ∀ f : ℝ → ℝ≥0∞, ∫⁻ T in Ioi (0 : ℝ), f T = ∫⁻ T, (Ioi (0 : ℝ)).indicator f T := fun f => (lintegral_indicator measurableSet_Ioi _).symm
  rw [e1, e1, ← lintegral_sub_right_eq_self _ c]
  refine lintegral_congr fun T => ?_
  by_cases h : c < T
  · rw [indicator_of_mem (show T - c ∈ Ioi (0 : ℝ) from sub_pos.2 h), indicator_of_mem (show T ∈ Ioi (0 : ℝ) from lt_of_le_of_lt hc h), ite_eq_left h, sub_add_cancel]
  · rw [indicator_of_notMem (show T - c ∉ Ioi (0 : ℝ) from fun h' => h (sub_pos.1 h'))]
    by_cases h' : T ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h', ite_eq_right h, zero_mul]
    · rw [indicator_of_notMem h']

/-- A reflection of an interval. -/
theorem flip_int {R c : ℝ} (hc : 0 ≤ c) (g : ℝ → ℝ≥0∞) : ∫⁻ t in Ioo 0 R, g (R - t + c) =
    ∫⁻ S in Ioi (0 : ℝ), if 0 < R + c - S ∧ R + c - S < R then g S else 0 := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_left_eq_self _ (R + c)]
  refine lintegral_congr fun S => ?_
  by_cases h : 0 < R + c - S ∧ R + c - S < R
  · rw [indicator_of_mem (show R + c - S ∈ Ioo 0 R from h), indicator_of_mem (show S ∈ Ioi (0 : ℝ) from show 0 < S by linarith [h.2]), ite_eq_left h]
    congr 1; ring
  · rw [indicator_of_notMem (show R + c - S ∉ Ioo 0 R from h)]
    by_cases h' : S ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem h', ite_eq_right h]
    · rw [indicator_of_notMem h']

end CriticalFK.P432
