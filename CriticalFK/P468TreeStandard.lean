import CriticalFK.P468TreePull

/-! Identification of a standard splitting with the level line of its field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P468
open P25 P25.Tr IGBlueprint.Lib
open InteractingSLE.Restart (ratComb)
open IGBlueprint.Lib.N4_5K (gCF offTr offTr_sub)

def unstdField (s σ : ℝ) (u : HField) : HField := σ • (u - regular hWin (fun _ => s))

theorem unstdField_apply (s σ : ℝ) (u : HField) (Φ : HTest) :
    unstdField s σ u Φ = u (σ • Φ) - s * ∫ z, (σ • Φ : HTest) z := by
  have he := N25_2.regular_apply (P202.locInt_const s _) (σ • Φ)
  rw [integral_const_mul] at he
  change σ * (u Φ - regular hWin (fun _ => s) Φ) = _
  rw [← he, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

theorem measurable_unstdField (s σ : ℝ) : Measurable (unstdField s σ) := by
  refine LQGMetric.measurable_distOn_iff.2 fun Φ => ?_
  simp only [unstdField_apply]
  exact (LQGMetric.measurable_distOn_apply _).sub_const _

/-- The standard splitting's character before undoing its height and sign. -/
theorem std_gc {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) :
    ∀ᵐ c ∂(std x s σ).law, ∀ Φ : HTest,
      gc ((std x s σ).reg c) ((std x s σ).M c) Φ =
        Complex.exp (Complex.I * ((s * ∫ z, Φ z : ℝ) : ℂ)) *
          gCF (offTr c) (mn (wl x s σ) (wr x s σ) c) (σ • Φ) := by
  change ∀ᵐ c ∂ln (wl x s σ) (wr x s σ), _
  filter_upwards [kd_reg hf.wl hf.wr, (mn_spec hf.wl hf.wr).2.1,
    ln_vol hf.wl hf.wr] with c hr hv h0
  intro Φ
  have he : (std x s σ).reg c = (offTr c : Set ℂ) := hr
  rw [he]
  change gc (offTr c) (fun z => s + σ * mn (wl x s σ) (wr x s σ) c z) Φ = _
  set C := max (max |pL (wl x s σ) .left| |pL (wl x s σ) .right|)
    (max |pR (wr x s σ) .left| |pR (wr x s σ) .right|)
  have hb : ∀ t, |pL (wl x s σ) t| ≤ C ∧ |pR (wr x s σ) t| ≤ C := fun t => by
    rcases t with _ | _
    · exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _)⟩
    · exact ⟨(le_max_right _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  apply gc_affine (offTr_sub c) (C := C) _ ((mn_spec hf.wl hf.wr).1 c) _ s hf.sg Φ
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with z hz hzH
    exact ⟨hzH, fun he => hz ⟨hzH, he⟩⟩
  · intro z hz
    change z ∈ H \ c.finiteTrace at hz
    rw [← hr] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨i, hi, w, hw, rfl⟩ := hz
    rw [kd_eq hi, hv _ hi.1.1 w hw, abs_le]
    exact two_mem hw (abs_le.1 (hb _).1) (abs_le.1 (hb _).2)

theorem normalized_char {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ)
    {c : Curve} (hc : ∀ Φ : HTest,
      gc ((std x s σ).reg c) ((std x s σ).M c) Φ =
        Complex.exp (Complex.I * ((s * ∫ z, Φ z : ℝ) : ℂ)) *
          gCF (offTr c) (mn (wl x s σ) (wr x s σ) c) (σ • Φ))
    {μ : Measure HField} [IsProbabilityMeasure μ]
    (hμ : ∀ Φ : HTest, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ =
      gc ((std x s σ).reg c) ((std x s σ).M c) Φ) (Φ : HTest) :
    ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ.map (unstdField s σ) =
      gCF (offTr c) (mn (wl x s σ) (wr x s σ) c) Φ := by
  have hm : Measurable fun u : HField => Complex.exp (Complex.I * (u Φ : ℂ)) :=
    Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
      (LQGMetric.measurable_distOn_apply Φ)))
  rw [integral_map (measurable_unstdField s σ).aemeasurable hm.aestronglyMeasurable]
  have he : ∀ u : HField, Complex.exp (Complex.I * (unstdField s σ u Φ : ℂ)) =
      Complex.exp (-(Complex.I * ((s * ∫ z, (σ • Φ : HTest) z : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (u (σ • Φ) : ℂ)) := fun u => by
    rw [unstdField_apply, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_const_mul, hμ, hc, ← mul_assoc, ← Complex.exp_add]
  simp only [neg_add_cancel, Complex.exp_zero, one_mul, smul_smul, hf.sq, one_smul]

/-- A field with the standard conditional character has the prescribed
level line, for almost every line. -/
theorem std_conditional_graph {x : ℝ × ℝ} {s σ : ℝ} (hf : Fits x s σ) :
    ∀ᵐ c ∂(std x s σ).law, ∀ μ : Measure HField, IsProbabilityMeasure μ →
      (∀ Φ : HTest, ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ =
        gc ((std x s σ).reg c) ((std x s σ).M c) Φ) →
      ∀ᵐ u ∂μ, graphPath 4 (Word.adjacent (wl x s σ) (wr x s σ)) (unstdField s σ u) = c := by
  let w := Word.adjacent (wl x s σ) (wr x s σ)
  have hw := N7_1.legal_adj hf.wl hf.wr
  have hp : IsProbabilityMeasure (paired 4 w) := N4_5K.isProb_paired ord4 (N5_2.ready_of_legal hw)
  have hstd : IsProbabilityMeasure (std x s σ).law := ln_prob hf.wl hf.wr
  have hl : (paired 4 w).fst = (std x s σ).law := N4_5ZT.paired_fst ord4.1 (N5_2.ready_of_legal hw).1
  have hd := (paired 4 w).disintegrate (paired 4 w).condKernel
  rw [hl] at hd
  have hg := (N15_6.fieldGraph_graphPath ord4.1 hw.1).2
  change ∀ᵐ q ∂paired 4 w, graphPath 4 w q.2 = q.1 at hg
  rw [← hd] at hg
  have hkc : ∀ᵐ c ∂(std x s σ).law, ∀ k,
      ∫ u, Complex.exp (Complex.I * (u (ratComb hWin k) : ℂ)) ∂(paired 4 w).condKernel c =
        gCF (offTr c) (mn (wl x s σ) (wr x s σ) c) (ratComb hWin k) :=
    ae_all_iff.2 fun k => ker_char hf.wl hf.wr _
  filter_upwards [std_gc hf, hkc, Measure.ae_ae_of_ae_compProd hg] with c hc hk hg
  intro μ hμ hchar
  letI := hμ
  have he : μ.map (unstdField s σ) = (paired 4 w).condKernel c := by
    apply InteractingSLE.Restart.ext_of_integral_cexp_ratComb
    intro k
    rw [normalized_char hf hc hchar, hk]
  rw [← he] at hg
  exact ae_of_ae_map (measurable_unstdField s σ).aemeasurable hg

end CriticalFK.P468

#print axioms CriticalFK.P468.std_conditional_graph
