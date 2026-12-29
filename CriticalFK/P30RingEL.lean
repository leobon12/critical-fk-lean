import CriticalFK.P30LogLen
import CriticalFK.P30Rect
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! P30: extremal length in the round annulus and in its conformal images. General lower and upper
bounds. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P30
open CriticalFK.S15

def ann (r : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < 1}
def cann (r : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ 1}

theorem isOpen_ann (r : ℝ) : IsOpen (ann r) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isCompact_cann (r : ℝ) : IsCompact (cann r) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
  simpa using hz.2

theorem ann_ne_zero {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ ann r) : z ≠ 0 :=
  norm_pos_iff.1 (hr.trans hz.1)

/-- The rectangle over the slit annulus. -/
def strip (L a b : ℝ) : Set ℂ := {z | (-L < z.re ∧ z.re < 0) ∧ a < z.im ∧ z.im < b}

theorem isOpen_strip (L a b : ℝ) : IsOpen (strip L a b) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)).inter
  ((isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const))

theorem exp_mem_ann {L : ℝ} {z : ℂ} (h : -L < z.re ∧ z.re < 0) :
    Complex.exp z ∈ ann (Real.exp (-L)) := by
  constructor <;> rw [Complex.norm_exp]
  · exact Real.exp_lt_exp.2 h.1
  · exact (Real.exp_lt_one_iff.2 h.2)

theorem injOn_exp_strip (L a : ℝ) : InjOn Complex.exp (strip L a (a + 2 * Real.pi)) := by
  intro z hz w hw e
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
  have h1 : z.im = w.im + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have h2 := hz.2; have h3 := hw.2
  have hpi := Real.pi_pos
  have h4 : (n : ℝ) < 1 := by
    by_contra h; push Not at h
    nlinarith [h2.2, h3.1]
  have h5 : (-1 : ℝ) < n := by
    by_contra h; push Not at h
    nlinarith [h2.1, h3.2]
  have h6 : n = 0 := by
    have a1 : n < 1 := by exact_mod_cast h4
    have a2 : -1 < n := by exact_mod_cast h5
    omega
  rw [hn, h6]; simp

theorem volume_strip_le {L a b : ℝ} (hL : 0 ≤ L) :
    volume (strip L a b) ≤ ENNReal.ofReal (L * (b - a)) := by
  have h : strip L a b ⊆ Complex.measurableEquivRealProd ⁻¹' (Icc (-L) 0 ×ˢ Icc a b) :=
    fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, hw.2.1.le, hw.2.2.le⟩
  refine (measure_mono h).trans ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem energy_rlog {L : ℝ} (hL : 0 < L) :
    energy volume ((ann (Real.exp (-L))).indicator rlog) ≤
      ENNReal.ofReal (2 * Real.pi * L) := by
  set A := ann (Real.exp (-L)) with hA
  have hpi := Real.pi_pos
  have e0 : ∀ x, (A.indicator rlog x) ^ 2 = A.indicator (fun w => rlog w ^ 2) x := fun x => by
    by_cases hx : x ∈ A <;> simp [hx]
  have h1 : A ≤ᵐ[volume] Complex.exp '' strip L (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    filter_upwards [Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae
      (eventuallyEq_set.1 polarCoord_source_ae_eq_univ)] with w hw hwA
    have hw' : w ∈ Complex.slitPlane := by
      have := hw.2 trivial
      rw [polarCoord_source] at this
      exact this
    have h0 : w ≠ 0 := Complex.slitPlane_ne_zero hw'
    have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
    refine ⟨Complex.log w, ⟨⟨?_, ?_⟩, ?_, ?_⟩, Complex.exp_log h0⟩
    · rw [Complex.log_re]; exact (Real.lt_log_iff_exp_lt hn).2 hwA.1
    · rw [Complex.log_re]; exact Real.log_neg hn hwA.2
    · rw [Complex.log_im]; exact Complex.neg_pi_lt_arg w
    · rw [Complex.log_im]
      have := (Complex.mem_slitPlane_iff_arg.1 hw').1
      have h2 := Complex.arg_le_pi w
      have := lt_of_le_of_ne h2 this
      linarith
  simp only [energy, e0]
  rw [lintegral_indicator (isOpen_ann _).measurableSet]
  calc ∫⁻ w in A, rlog w ^ 2
      ≤ ∫⁻ w in Complex.exp '' strip L (-Real.pi) (-Real.pi + 2 * Real.pi), rlog w ^ 2 :=
        lintegral_mono_set' h1
    _ = ∫⁻ z in strip L (-Real.pi) (-Real.pi + 2 * Real.pi), 1 := by
        rw [QuantumZipper.lintegral_comp_holo (isOpen_strip _ _ _)
          Complex.differentiable_exp.differentiableOn (injOn_exp_strip L _)
          (fun z _ => by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero z)
          (isOpen_strip _ _ _).measurableSet Subset.rfl]
        refine setLIntegral_congr_fun (isOpen_strip _ _ _).measurableSet fun z _ => ?_
        have hz : ‖Complex.exp z‖ₑ ≠ 0 := by simp
        simp only [rlog, Complex.deriv_exp]
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ← mul_pow,
          ENNReal.mul_inv_cancel hz enorm_ne_top, one_pow]
    _ ≤ _ := by
        rw [setLIntegral_one]
        refine (volume_strip_le hL.le).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        ring

/-- **Lower bound.** Curves in the conformal image of the annulus. -/
theorem le_EL_ring {L : ℝ} (hL : 0 < L) {h : ℂ → ℂ} {D : Set ℂ}
    (hd : DifferentiableOn ℂ h (ann (Real.exp (-L)))) (hb : BijOn h (ann (Real.exp (-L))) D)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {Δ : Set (Curve ℂ)} (hΔ : ∀ η ∈ Δ, ∀ t, η t ∈ D)
    (hlen : ∀ η ∈ Δ, ∀ γ : Curve ℂ, (∀ t, γ t ∈ ann (Real.exp (-L))) → (∀ t, η t = h (γ t)) →
      ENNReal.ofReal ℓ ≤ lineIntegral rlog γ) :
    ENNReal.ofReal (ℓ ^ 2 / (2 * Real.pi * L)) ≤ extremalLength volume Δ := by
  set A := ann (Real.exp (-L)) with hA
  have hpi := Real.pi_pos
  have hAo : IsOpen A := isOpen_ann _
  have hinv := continuousOn_inv_holo hAo hd hb.injOn
  rw [hb.image_eq] at hinv
  let Γ : Set (Curve ℂ) := {γ | (∀ t, γ t ∈ A) ∧ ∃ η ∈ Δ, ∀ t, η t = h (γ t)}
  have e : extremalLength volume Δ = extremalLength volume Γ := by
    refine conformal_open hAo hd hb Γ Δ (fun γ hγ t _ _ => hγ.1 t) (fun η hη t _ _ => hΔ η hη t)
      (fun γ hγ => ?_) fun η hη => ?_
    · obtain ⟨η, h1, h2⟩ := hγ.2; exact ⟨η, h1, fun t _ _ => h2 t⟩
    · have hm : ∀ t, Function.invFunOn h A (η t) ∈ A ∧ h (Function.invFunOn h A (η t)) = η t := by
        intro t
        obtain ⟨z, hz, e⟩ := hb.surjOn (hΔ η hη t)
        exact ⟨Function.invFunOn_mem ⟨z, hz, e⟩, Function.invFunOn_eq ⟨z, hz, e⟩⟩
      refine ⟨⟨fun t => Function.invFunOn h A (η t),
        hinv.comp_continuous η.continuous (hΔ η hη)⟩, ⟨fun t => (hm t).1, η, hη,
          fun t => (hm t).2.symm⟩, fun t _ _ => (hm t).2.symm⟩
  rw [e]
  have key := le_extremalLength (A := (volume : Measure ℂ)) exists_density_univ (Γ := Γ)
    (measurable_rlog.indicator hAo.measurableSet) (E := ENNReal.ofReal (2 * Real.pi * L))
    (ℓ := ENNReal.ofReal ℓ) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top
    (energy_rlog hL) (fun γ hγ => ?_)
  · refine (le_of_eq ?_).trans key
    rw [← ENNReal.ofReal_pow hℓ, ← ENNReal.ofReal_div_of_pos (by positivity)]
  · obtain ⟨η, h1, h2⟩ := hγ.2
    refine (hlen η h1 γ hγ.1 h2).trans (le_of_eq ?_)
    refine lineIntegral_congr_on (arcMeasure_compl_of_open_part γ (U := A) fun t _ _ => hγ.1 t)
      fun x hx => ?_
    rw [indicator_of_mem hx]

/-- **Upper bound.** A family which contains the images of parallel segments. -/
theorem EL_le_image {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hi : InjOn f U) (p u v : ℂ) (hc : crs u v ≠ 0)
    (hin : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t : Time, 0 < (t : ℝ) → (t : ℝ) < 1 → seg (p + s • u) v t ∈ U)
    {Δ : Set (Curve ℂ)} (hΔ : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ η ∈ Δ, ∀ t, η t = f (seg (p + s • u) v t)) :
    extremalLength volume Δ ≤ ENNReal.ofReal (‖v‖ ^ 2 / |crs u v|) := by
  let Γ : Set (Curve ℂ) := {γ | ∃ s ∈ Ioo (0 : ℝ) 1, γ = seg (p + s • u) v}
  let Δ' : Set (Curve ℂ) := {η | η ∈ Δ ∧ ∃ s ∈ Ioo (0 : ℝ) 1, ∀ t, η t = f (seg (p + s • u) v t)}
  refine (extremalLength_anti volume (fun η hη => hη.1 : Δ' ⊆ Δ)).trans ?_
  rw [conformal_open hU hd hi.bijOn_image Γ Δ']
  · exact extremalLength_le_parallelogram p u v hc fun s hs => ⟨s, hs, rfl⟩
  · rintro _ ⟨s, hs, rfl⟩ t h0 h1; exact hin s hs t h0 h1
  · rintro η ⟨_, s, hs, h⟩ t h0 h1; rw [h t]; exact mem_image_of_mem f (hin s hs t h0 h1)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨η, h1, h2⟩ := hΔ s hs
    exact ⟨η, ⟨h1, s, hs, h2⟩, fun t _ _ => h2 t⟩
  · rintro η ⟨_, s, hs, h⟩; exact ⟨_, ⟨s, hs, rfl⟩, fun t _ _ => h t⟩

/-- A continuous logarithm of a constant is constant. -/
theorem const_exp {φ : Curve ℂ} (h : ∀ s t, Complex.exp (φ s) = Complex.exp (φ t)) (s t : Time) :
    φ s = φ t :=
  Complex.isCoveringMap_exp.const_of_comp φ.continuous (fun a b => Subtype.ext (h a b)) s t

end CriticalFK.P30
