import CriticalFK.P56BoundaryPreparation
import CriticalFK.P56BoundaryRadius
import MoT.S03A1B
import MoT.S03A2M

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P56.Boundary
open MoT MoT.Anc MoT.S03F1 MoT.S03A1A MoT.S03A1B

theorem gamma_range {α : ℝ} (hα : α ∈ Ioo 0 S32.criticalExponent) :
    S32.criticalExponent * α ∈ Ioo (0 : ℝ) 2 := by
  have hpos : 0 < S32.criticalExponent := Real.sqrt_pos.mpr (by norm_num)
  have hs : S32.criticalExponent ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact ⟨mul_pos hpos hα.1, by nlinarith [mul_lt_mul_of_pos_left hα.2 hpos]⟩

theorem even_gauss (z r : ℝ) :
    IsGauss (ballW z r) (edgeKer (gMix z r)) (S01.diskLaw z r)
      (S03F1.evenFld (ballW z r)) := by
  have h := IsGauss.even (U := ballW z r) Sk03.star_ball le_rfl
    (split_zb z r).ker (zbK_star z r) (zb_gauss (P40.disk_zeroGFF z r))
  rwa [mix_edge] at h

theorem length_integral_line {z r t₀ : ℝ} {K : Set ℝ}
    (hA : S32.Admissible z r K t₀) (α : ℝ) {f : C(ℝ, ℝ)}
    (hf : tsupport f ⊆ K) {T : ℝ} (hT : t₀ ≤ T) :
    (fun Z => ∫ x, f x ∂localLength (S32.criticalExponent * α) (S32.edgeInterval z r)
      (S03F1.evenFld (ballW z r) Z) (Real.exp (-T))) =ᵐ[S01.diskLaw z r]
      S32.mass f (S32.exponential α T) := by
  filter_upwards [even_circle_common hA] with Z hZ
  rw [length_integral_cd (V := ballW z r) (S32.criticalExponent * α)
    (S03F1.evenFld (ballW z r) Z) (hA.2.1.of_isClosed_subset (isClosed_tsupport _) hf)
    (hf.trans hA.2.2.1) (fun x hx =>
      (P56.circle_interior (S32.admissible_real_image hA)
        (mem_image_of_mem Complex.ofReal (hf hx)) hT).2)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · have he := hZ x (hf hx) T hT
    change quantumCircle _ (x : ℂ) (Real.exp (-T)) = S32.criticalExponent * S32.circle Z x T at he
    unfold cd
    change f x * (Real.exp _ * Real.exp ((S32.criticalExponent * α / 2) *
      quantumCircle _ (x : ℂ) (Real.exp (-T)))) = _
    rw [he, ← Real.exp_add]
    change f x * Real.exp _ = f x * Real.exp _
    congr 2
    have hs : S32.criticalExponent ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [hs]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

theorem line_inProbability {z r : ℝ} (hr : 0 < r) {α : ℝ}
    (hα : α ∈ Ioo 0 S32.criticalExponent) {K : Set ℝ}
    (hK : IsCompact K) (hKI : K ⊆ S32.edgeInterval z r)
    {f : C(ℝ, ℝ)} (hf : tsupport f ⊆ K) :
    TendstoInMeasure (S01.diskLaw z r)
      (fun T => S32.mass f (S32.exponential α T)) atTop
      (fun h => ∫ x, f x ∂S32.rawChaos α z r h) := by
  haveI := (disk_gff z r).1
  have hm : Measurable (S03F1.evenFld (ballW z r) : Fld (ballW z r) → _) :=
    S03F1.measurable_evenFld Sk03.star_ball le_rfl
  obtain ⟨i1, β, C, s₀, hβ, h1⟩ := edge_circle_l1 (gamma_range hα)
    (inf_le_left : halfBallW z r ≤ ballW z r) (flat_cell z r)
    (fun w hw => mem_ball_iff_norm.mpr (near_line w hw))
    (lip_gMix (fun w hw => mem_ball_iff_norm.mp hw)) (even_gauss z r) hm
    f.continuous (hK.of_isClosed_subset (isClosed_tsupport _) hf) (hf.trans hKI)
  have er (Z : Fld (S01.diskWindow z r)) : restrictField (halfBallW z r)
      (S03F1.evenFld (ballW z r) Z) = S03F1.evenFld (halfBallW z r) Z :=
    even_restrict (U := ballW z r) (V := ballW z r) (W := halfBallW z r)
      Sk03.star_ball le_rfl inf_le_left Z
  simp only [halfBallW] at er
  simp only [er] at i1 h1
  obtain ⟨t₀,hA⟩ := exists_admissible hr hK hKI
  apply P42.inMeasure_of_l1_bound i1 (b := fun T => C * Real.exp (-(β*T)))
  · filter_upwards [eventually_ge_atTop (max s₀ t₀)] with T hT
    have he := length_integral_line hA α hf ((le_max_right _ _).trans hT)
    obtain ⟨hi,hb⟩ := h1 T ((le_max_left _ _).trans hT)
    refine ⟨hi.congr he, ?_⟩
    calc
      _ = ∫ Z, |(∫ x, f x ∂localLength (S32.criticalExponent * α) (S32.edgeInterval z r)
          (S03F1.evenFld (ballW z r) Z) (Real.exp (-T))) -
          ∫ x, f x ∂S32.rawChaos α z r Z| ∂S01.diskLaw z r :=
        integral_congr_ae (he.mono fun Z hZ =>
          congrArg (fun q : ℝ => |q - ∫ x, f x ∂S32.rawChaos α z r Z|) hZ.symm)
      _ ≤ _ := hb
  · have ht := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hβ))
    simpa using ht.const_mul C

end CriticalFK.P56.Boundary

namespace CriticalFK.P56
open MoT MoT.Anc

theorem R_Subcritical_of : CriticalFK.S32.R_Subcritical := by
  intro z r hr α hα
  refine ⟨((S03A2M.choice_borel (S32.criticalExponent * α)).2 _ _
    (S03A9A.flat_half z r)).1.comp (Sk03.even_meas z r), ?_, ?_⟩
  · filter_upwards [((S03A1B.fields_edge (Boundary.gamma_range hα)).2.1 z r _
      (Sk03.mixed_of_gff (Boundary.disk_gff z r))).1] with Z hZ
    exact ⟨hZ.lim.1, hZ.lim.2.1⟩
  · intro K hK hKI f hf
    exact Boundary.line_inProbability hr hα hK hKI hf.1

end CriticalFK.P56
