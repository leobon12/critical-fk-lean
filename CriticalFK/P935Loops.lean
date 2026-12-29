import CriticalFK.P723Rot
import CriticalFK.P606Within
import CriticalFK.P616Defs
import CriticalFK.P38FilteredOccurrences

/-! P935 (3): the loops of the unit disk, dilated by `e^T`, near 0; agreement of the loops in a window. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P935
open S49 P616 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection mapCollection_spec)

def expC (T : ℝ) : ℂ := (Real.exp T : ℂ)
theorem expC_ne (T : ℝ) : expC T ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
theorem norm_expC (T : ℝ) : ‖expC T‖ = Real.exp T := by
  rw [expC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- Dilation of loops by `e^T`. -/
def bigL (T : ℝ) : LoopCollection → LoopCollection := mapCollection (mulS (expC T) (expC_ne T))

def bigH (T : ℝ) : P513.HomeoMap :=
  ⟨⟨mulS (expC T) (expC_ne T), (mulS (expC T) (expC_ne T)).continuous⟩, mulS (expC T) (expC_ne T), fun _ => rfl⟩

theorem bigH_eq (T : ℝ) : P513.toHomeo (bigH T) = mulS (expC T) (expC_ne T) :=
  Homeomorph.ext fun z => P513.toHomeo_apply (bigH T) z

theorem bigH_meas : Measurable bigH := by
  refine Measurable.subtype_mk (ContinuousMap.measurable_iff_eval.2 fun z => ?_)
  change Measurable fun T : ℝ => mulS (expC T) (expC_ne T) z
  induction z using OnePoint.rec with
  | infty => exact measurable_const
  | coe w =>
    have : (fun T : ℝ => mulS (expC T) (expC_ne T) (pt w)) = fun T => pt (expC T * w) := funext fun T => mulS_pt w
    change Measurable fun T : ℝ => mulS (expC T) (expC_ne T) (pt w)
    rw [this]
    refine (OnePoint.continuous_coe.comp ?_).measurable
    unfold expC
    fun_prop

theorem bigL_meas : Measurable fun p : ℝ × LoopCollection => bigL p.1 p.2 := by
  have h := P513.measurable_action.comp ((bigH_meas.comp measurable_fst).prodMk
    (measurable_snd : Measurable (Prod.snd : ℝ × LoopCollection → _)))
  simpa only [Function.comp_def, bigH_eq, bigL] using h

/-- The dilated nested law is the nested law of the disk of radius `e^T`. -/
theorem bigL_law (hN : S43.NestedDisk) (T : ℝ) :
    S43.IsNestedCLE4In (S43.disk (Real.exp T)) (nestP.map (mapCollection (mulS (expC T) (expC_ne T)))) := by
  have h := nested_mul hN (expC_ne T) one_pos (nest_spec hN)
  rwa [norm_expC, mul_one] at h

/-- Loops in the window `|z| < e^K`. -/
def near (K : ℝ) : LoopCollection → LoopCollection := within (S43.disk (Real.exp K))
theorem near_meas (K : ℝ) : Measurable (near K) := P606.within_measurable (P606.disk_isOpen _)

theorem big_near (hN : S43.NestedDisk) {K ε R₀ : ℝ}
    (H : ∀ R ≥ R₀, ∀ ν : ProbabilityMeasure LoopCollection, S43.IsNestedCLE4In (S43.disk R) ν → ∀ F : LoopCollection → ℝ≥0∞, Measurable F →
      (∀ Γ, F Γ ≤ 1) → S41.Within (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂(ν : Measure LoopCollection))
        (∫⁻ Γ, F (within (S43.disk (Real.exp K)) Γ) ∂whole) ε) {T : ℝ} (hT : R₀ ≤ Real.exp T) {F : LoopCollection → ℝ≥0∞} (hF : Measurable F)
    (h1 : ∀ Γ, F Γ ≤ 1) : ∫⁻ Γ, F (near K Γ) ∂whole ≤ ∫⁻ Γ, F (near K (bigL T Γ)) ∂nest + ENNReal.ofReal ε := by
  have h := (H _ hT _ (bigL_law hN T) F hF h1).2
  rw [ProbabilityMeasure.toMeasure_map] at h
  have e := lintegral_map (μ := (nestP : Measure LoopCollection)) (hF.comp (near_meas K)) (ST3.mapCollection_continuous (mulS (expC T) (expC_ne T))).measurable
  exact h.trans (le_of_eq (congrArg (· + ENNReal.ofReal ε) e))

/-- Equal loops in a window give a bijection of the loops there. -/
theorem loops_match {A : Set Sph} {Γ Δ : LoopCollection} (φ : Sph ≃ₜ Sph) (h : within A Γ = within A Δ) :
    ∃ b : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ A} ≃ {i : Occurrence (mapCollection φ Δ) // (occurrenceLoop i).trace ⊆ φ '' A},
      ∀ i, (occurrenceLoop (b i).1).trace = φ '' (occurrenceLoop i.1).trace := by
  obtain ⟨e, he⟩ := mapCollection_spec φ Δ
  let S : Set Loop := {L | L.trace ⊆ A}
  have hw : P38.filterCollection S Γ = P38.filterCollection S Δ := h
  have key : ∃ b₀ : {i : Occurrence Γ // occurrenceLoop i ∈ S} ≃ {i : Occurrence Δ // occurrenceLoop i ∈ S},
      ∀ i, occurrenceLoop (b₀ i).1 = occurrenceLoop i.1 := by
    have g : ∀ Θ : LoopCollection, P38.filterCollection S Γ = Θ → ∃ b : {i : Occurrence Γ // occurrenceLoop i ∈ S} ≃ Occurrence Θ,
        ∀ i, occurrenceLoop (b i) = occurrenceLoop i.1 := by
      rintro _ rfl
      exact ⟨P38.filterOccurrenceEquiv S Γ, fun i => P38.filterOccurrenceEquiv_loop S Γ i⟩
    obtain ⟨b, hb⟩ := g _ hw
    refine ⟨b.trans (P38.filterOccurrenceEquiv S Δ).symm, fun i => ?_⟩
    rw [← hb i, ← P38.filterOccurrenceEquiv_loop S Δ]
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  obtain ⟨b₀, h₀⟩ := key
  have ht : ∀ i : Occurrence Δ, (occurrenceLoop (e i)).trace = φ '' (occurrenceLoop i).trace := fun i => by rw [he i, P170.trace_map]
  refine ⟨b₀.trans (e.subtypeEquiv fun i => ?_), fun i => ?_⟩
  · show (occurrenceLoop i).trace ⊆ A ↔ _
    rw [ht i, image_subset_image_iff φ.injective]
  · show (occurrenceLoop (e (b₀ i).1)).trace = _
    rw [ht, h₀ i]

theorem turnL_bigL (θ T : ℝ) (Γ : LoopCollection) : turnL θ Γ =
    mapCollection (mulS (turnC θ * expC (-T)) (mul_ne_zero (turnC_ne θ) (expC_ne _))) (bigL T Γ) := by
  unfold turnL bigL
  rw [← P38.mapCollection_trans]
  congr 1
  ext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe w =>
    show mulS _ _ (pt w) = mulS _ _ (mulS _ _ (pt w))
    rw [mulS_pt, mulS_pt, mulS_pt, ← mul_assoc, mul_assoc (turnC θ)]
    have : expC (-T) * expC T = 1 := by
      unfold expC; rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    rw [this, mul_one]

theorem turn_eq {c : ℂ} (hc : c ≠ 0) : turn c = mulS c hc := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact (mulS_pt (hc := hc) z).symm

theorem mul_disk {c : ℂ} (hc : c ≠ 0) (r : ℝ) : mulS c hc '' S43.disk r = S43.disk (‖c‖ * r) := by
  unfold S43.disk
  have h := (mul_bijection hc r)
  have e : (fun z : ℂ => c * z) '' Metric.ball 0 r = Metric.ball 0 (‖c‖ * r) := h.2.image_eq
  rw [← e, image_image, image_image]
  exact image_congr fun z _ => mulS_pt z

/-- **The loops of `Seen`.** -/
theorem seen_loops {K T θ : ℝ} {Γ Δ : LoopCollection} (h : near K Γ = near K (bigL T Δ)) :
    ∃ b : {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ S43.disk (Real.exp K)} ≃
      {i : Occurrence (turnL θ Δ) // (occurrenceLoop i).trace ⊆ S43.disk (‖turnC θ * expC (-T)‖ * Real.exp K)},
    ∀ i, (occurrenceLoop (b i).1).trace = turn (turnC θ * expC (-T)) '' (occurrenceLoop i.1).trace := by
  have hc : turnC θ * expC (-T) ≠ 0 := mul_ne_zero (turnC_ne θ) (expC_ne _)
  have := loops_match (mulS _ hc) h
  rw [mul_disk hc, ← turnL_bigL θ T Δ] at this
  rw [turn_eq hc]
  exact this

end CriticalFK.P935
