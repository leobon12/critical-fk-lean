import CriticalFK.P170Chain
import CriticalFK.P192JordanBase
import CriticalFK.S49Defs

/-! P618: a dilation shifts the chain of loops around 0. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Classical

namespace CriticalFK.P618
open S08
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection)

theorem exp_ne (a : ℝ) : ((Real.exp a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos a).ne'

/-- The dilation by `e^a`. -/
def dil (a : ℝ) : ST3.Sphere ≃ₜ ST3.Sphere := P65.affineMap ((Real.exp a : ℝ) : ℂ) 0 (exp_ne a)

theorem dil_pt (a : ℝ) (z : ℂ) : dil a (OnePoint.some z) = OnePoint.some (((Real.exp a : ℝ) : ℂ) * z) := by
  have := P65.affineMap_pt ((Real.exp a : ℝ) : ℂ) 0 (exp_ne a) z
  rwa [add_zero] at this

theorem dil_infty (a : ℝ) : dil a OnePoint.infty = OnePoint.infty := P65.affineMap_pole _ _ _

/-- A loop around 0 which has a Riemann map. -/
structure Nice (L : Loop) : Prop where
  simple : L.IsSimple
  pole : OnePoint.infty ∉ L.trace
  zero : surroundsZero L

theorem Nice.riem {L : Loop} (h : Nice L) : RiemannMapAtZero L (interiorMap L) := by
  rw [P39.s08_interiorMap_eq h.simple h.pole h.zero]; exact P39.s08_map_spec h.simple h.pole h.zero

theorem around_map (a : ℝ) (L : Loop) : surroundsZero (L.map (dil a)) ↔ surroundsZero L := by
  unfold surroundsZero
  rw [P170.inner_map (dil_infty a)]
  have : (OnePoint.some (0 : ℂ) : ST3.Sphere) = dil a (OnePoint.some 0) := by rw [dil_pt, mul_zero]
  conv_lhs => rw [this]
  exact (dil a).injective.mem_set_image

theorem Nice.map {L : Loop} (h : Nice L) (a : ℝ) : Nice (L.map (dil a)) where
  simple := P192.simple_map _ h.simple
  pole := by
    rw [P170.trace_map]
    rintro ⟨x, hx, hx'⟩
    rw [← dil_infty a] at hx'
    exact h.pole ((dil a).injective hx' ▸ hx)
  zero := (around_map a L).2 h.zero

theorem ext_smul (s : ℝ) (f : InteriorMap) : openExtension (s • f) = fun z => (s : ℂ) * openExtension f z := by
  funext z
  unfold openExtension
  split_ifs
  · simp [Complex.real_smul]
  · simp

theorem riem_map {L : Loop} {f : InteriorMap} (hf : RiemannMapAtZero L f) (a : ℝ) :
    RiemannMapAtZero (L.map (dil a)) (Real.exp a • f) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  have hd : deriv (openExtension (Real.exp a • f)) 0 = ((Real.exp a : ℝ) : ℂ) * deriv (openExtension f) 0 := by
    rw [ext_smul, deriv_const_mul_field]
  refine ⟨by rw [ext_smul]; exact h1.const_mul _, fun x y hxy => h2 ?_, ?_, by rw [ext_smul]; show _ * openExtension f 0 = 0; rw [h4, mul_zero], ?_, ?_⟩
  · have : Real.exp a • f x = Real.exp a • f y := hxy
    exact smul_right_injective ℂ (Real.exp_pos a).ne' this
  · rw [P170.inner_map (dil_infty a), ← h3]
    ext x
    simp only [mem_image, mem_range]
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, by rw [dil_pt]; simp [Complex.real_smul]⟩
    · rintro ⟨_, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, by rw [dil_pt]; simp [Complex.real_smul]⟩
  · rw [hd, Complex.im_ofReal_mul, h5, mul_zero]
  · rw [hd, Complex.re_ofReal_mul]; exact mul_pos (Real.exp_pos a) h6

theorem Nice.interior {L : Loop} (h : Nice L) (a : ℝ) : interiorMap (L.map (dil a)) = Real.exp a • interiorMap L := by
  have h' := h.map a
  rw [P39.s08_interiorMap_eq h'.simple h'.pole h'.zero]
  exact (P39.s08_map_unique h'.simple h'.pole h'.zero (riem_map h.riem a)).symm

theorem Nice.cr_pos {L : Loop} (h : Nice L) : 0 < conformalRadius L :=
  norm_pos_iff.2 fun h0 => by have := h.riem.2.2.2.2.2; rw [h0] at this; exact lt_irrefl _ this

theorem Nice.cr {L : Loop} (h : Nice L) (a : ℝ) : conformalRadius (L.map (dil a)) = Real.exp a * conformalRadius L := by
  unfold conformalRadius
  rw [h.interior a, ext_smul, deriv_const_mul_field, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le]

theorem Nice.logr {L : Loop} (h : Nice L) (a : ℝ) : logRadius (L.map (dil a)) = logRadius L + a := by
  unfold logRadius
  rw [h.cr a, Real.log_mul (Real.exp_pos a).ne' h.cr_pos.ne', Real.log_exp, add_comm]

theorem Nice.normal {L : Loop} (h : Nice L) (a : ℝ) : normalizedMap (L.map (dil a)) = normalizedMap L := by
  unfold normalizedMap
  rw [h.interior a, h.cr a, smul_smul]
  congr 1
  have := h.cr_pos.ne'
  have := (Real.exp_pos a).ne'
  field_simp

theorem Nice.ne_zero {L : Loop} (h : Nice L) {z : ℂ} (hz : OnePoint.some z ∈ L.trace) : z ≠ 0 := by
  rintro rfl
  have h1 : (OnePoint.some (0 : ℂ) : ST3.Sphere) ∈ (L.trace ∪ P170.outer L)ᶜ := h.zero
  exact h1 (Or.inl hz)

theorem Nice.span {L : Loop} (h : Nice L) (a : ℝ) : loopSpan (L.map (dil a)) = loopSpan L := by
  unfold loopSpan
  congr 1
  ext x
  simp only [mem_image, mem_ofPred_eq, h.logr a, P170.trace_map]
  have key : ∀ z : ℂ, z ≠ 0 → Real.log ‖((Real.exp a : ℝ) : ℂ) * z‖ - (logRadius L + a) = Real.log ‖z‖ - logRadius L := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos a).le, Real.log_mul (Real.exp_pos a).ne' (norm_ne_zero_iff.2 hz),
      Real.log_exp]; ring
  constructor
  · rintro ⟨z, ⟨y, hy, hyz⟩, rfl⟩
    induction y using OnePoint.rec with
    | infty => exact absurd hy h.pole
    | coe w =>
      have e : z = ((Real.exp a : ℝ) : ℂ) * w := (OnePoint.coe_injective ((dil_pt a w).symm.trans hyz)).symm
      exact ⟨w, hy, by rw [e, key w (h.ne_zero hy)]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨((Real.exp a : ℝ) : ℂ) * w, ⟨OnePoint.some w, hw, dil_pt a w⟩, by rw [key w (h.ne_zero hw)]⟩

/-- All loops around 0 are nice. -/
def AllNice (Γ : LoopCollection) : Prop := ∀ i : Occurrence Γ, surroundsZero (occurrenceLoop i) → Nice (occurrenceLoop i)

theorem kernel_shift {Γ : LoopCollection} (hΓ : AllNice Γ) (a : ℝ) : P170.chainKernel (mapCollection (dil a) Γ) =
    (P170.chainKernel Γ).map fun x => (x.1 + a, x.2) := by
  have hm : Measurable fun x : ℝ × ChainShape => (x.1 + a, x.2) := by fun_prop
  obtain ⟨e, he⟩ := ST3.mapCollection_spec (dil a) Γ
  have hdrop : ∀ L, Nice L → nextDrop (mapCollection (dil a) Γ) (L.map (dil a)) = nextDrop Γ L := fun L hL => by
    unfold nextDrop
    congr 1
    ext u
    simp only [mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨i, hi, hu⟩
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [he, around_map] at hi
      refine ⟨j, hi, ?_⟩
      rw [hu, he, hL.logr, (hΓ j hi).logr]; ring
    · rintro ⟨j, hj, hu⟩
      refine ⟨e j, by rw [he, around_map]; exact hj, ?_⟩
      rw [hu, he, hL.logr, (hΓ j hj).logr]; ring
  ext A hA
  rw [Measure.map_apply hm hA]
  unfold P170.chainKernel
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ (hm hA), ← e.tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [he, around_map]
  split_ifs with hi
  · have hN := hΓ i hi
    rw [Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hm hA), hN.logr, hN.normal, hN.span, hdrop _ hN]
    rfl
  · simp

theorem campbell_shift {ν : Measure LoopCollection} (hn : ∀ᵐ Γ ∂ν, AllNice Γ) {a : ℝ} (hν : ν.map (mapCollection (dil a)) = ν) :
    (chainCampbell ν).map (fun x => (x.1 + a, x.2)) = chainCampbell ν := by
  have hm : Measurable fun x : ℝ × ChainShape => (x.1 + a, x.2) := by fun_prop
  have hk := P170.measurable_chainKernel
  ext A hA
  rw [Measure.map_apply hm hA, P170.chainCampbell_eq, Measure.bind_apply (hm hA) hk.aemeasurable, Measure.bind_apply hA hk.aemeasurable]
  conv_rhs => rw [← hν]
  have hkA : Measurable fun Γ => P170.chainKernel Γ A := (Measure.measurable_coe hA).comp hk
  rw [lintegral_map hkA (ST3.mapCollection_continuous (dil a)).measurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hn] with Γ hΓ
  rw [kernel_shift hΓ, Measure.map_apply hm hA]

#print axioms campbell_shift
end CriticalFK.P618
