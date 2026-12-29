import CriticalFK.P56Regularity
import CriticalFK.P40DiskProcess
import CriticalFK.S32Geometry
import CriticalFK.S32StatementsTransfer
import IGBlueprint.Lib.N76_1ReflectionRead
import MoT.S03A9AE
import MoT.Sk03JoinC

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P56.Boundary
open IGBlueprint.Lib IGBlueprint.Lib.N76_1CircleRead
open IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1ReflectionRead

theorem even_circleTerm {U : Window} (hU : MapsTo star (points U) (points U)) (h : Fld U) (x r : ℝ) (n : ℕ) :
    circleTerm (MoT.S03F1.evenFld U h) (x:ℂ) r n=Real.sqrt 2*circleTerm h (x:ℂ) r n := by
  unfold circleTerm
  split_ifs with hg
  · let t : ℝ := ((n:ℝ)+1)⁻¹
    have ht : 0<t := by dsimp [t];positivity
    let φ : Test U := circleTest (U:=U) (x:ℂ) r n
    have hsup : tsupport (circleKernel t ((x:ℂ),r))⊆points U := by
      have he := circleKernel_support ht ((x:ℂ),r)
      rw [abs_of_pos hg.1] at he
      exact he.trans hg.2
    have hφ (z : ℂ) : φ z=circleKernel t ((x:ℂ),r) z := by
      change asTest U (circleKernel t ((x:ℂ),r)) z=_
      exact Classical.epsilon_spec (show ∃ ψ : Test U,∀ w,ψ w=circleKernel t ((x:ℂ),r) w from
        ⟨⟨circleKernel t ((x:ℂ),r),circleKernel_smooth ht _,circleKernel_compact ht _,hsup⟩,fun _=>rfl⟩) z
    have he : (fun z=>φ (star z))=(φ:ℂ→ℝ) := by
      funext z
      rw [hφ,hφ]
      exact real_kernel_conj t x r z
    change MoT.S03F1.evenFld U h φ=Real.sqrt 2*h φ
    rw [MoT.S03F1.evenFld_eval hU le_rfl]
    simp only [MoT.S03F1.evenTest, map_smul, map_add, he, N2_3.asTest_self]
    change (Real.sqrt 2)⁻¹ * (h φ + h φ) = Real.sqrt 2 * h φ
    have h2 := Real.sq_sqrt (by norm_num : 0≤(2:ℝ))
    field_simp
    rw [h2]
    ring
  · ring


theorem even_quantumCircle {U : Window} (hU : MapsTo star (points U) (points U))
    (h : Fld U) (x ε : ℝ) {v : ℝ}
    (hv : Tendsto (circleTerm h (x : ℂ) ε) atTop (𝓝 v)) :
    quantumCircle (S03F1.evenFld U h) (x : ℂ) ε =
      Real.sqrt 2 * quantumCircle h (x : ℂ) ε := by
  have hl := (hv.const_mul (Real.sqrt 2)).congr
    (fun n => (even_circleTerm hU h x ε n).symm)
  exact (scalarLimit_eq hl).trans (congrArg (Real.sqrt 2 * ·) (scalarLimit_eq hv).symm)

theorem exists_admissible {z r : ℝ} (hr : 0 < r) {K : Set ℝ}
    (hK : IsCompact K) (hKI : K ⊆ S32.edgeInterval z r) :
    ∃ t₀, S32.Admissible z r K t₀ := by
  have hc := hK.image Complex.continuous_ofReal
  have hi : (Complex.ofReal '' K) ⊆ ball (z : ℂ) r := by
    rintro _ ⟨x,hx,rfl⟩
    exact S03A9A.real_ball.mpr (hKI hx)
  obtain ⟨ε,hε,hεK⟩ := hc.exists_cthickening_subset_open isOpen_ball hi
  have ht : Tendsto (fun t : ℝ => 2 * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2
  obtain ⟨t,ht⟩ := (eventually_atTop.1 (ht.eventually (Iio_mem_nhds hε)))
  refine ⟨max 1 t, hr,hK,hKI,le_max_left _ _,fun x hx => ?_⟩
  exact (closedBall_subset_closedBall (ht _ (le_max_right _ _)).le).trans
    ((closedBall_subset_cthickening (mem_image_of_mem Complex.ofReal hx) ε).trans hεK)

theorem disk_gff (z r : ℝ) :
    GFF (S01.diskLaw z r) (id : Fld (ballW z r) → Fld (ballW z r)) (fun _ => 0) := by
  exact Sk03.gff_zero_iff.mpr ⟨(P40.disk_zeroGFF z r).process.gaussian.isProbabilityMeasure,
    measurable_id, P40.disk_zeroGFF z r⟩

theorem even_circle_common {z r : ℝ} {K : Set ℝ} {t₀ : ℝ}
    (hA : S32.Admissible z r K t₀) :
    ∀ᵐ Z ∂S01.diskLaw z r, ∀ x ∈ K, ∀ T ≥ t₀,
      S31.circle (S03F1.evenFld (ballW z r) Z) (x : ℂ) T =
        S32.criticalExponent * S32.circle Z x T := by
  filter_upwards [P40.disk_rawGood z r] with Z hZ
  intro x hx T hT
  have hd := P56.circle_interior (S32.admissible_real_image hA)
    (mem_image_of_mem Complex.ofReal hx) hT
  have he : circleTerm Z (x : ℂ) (Real.exp (-T)) =ᶠ[atTop]
      fun n => Z (circleTest (U := ballW z r) (x : ℂ) (Real.exp (-T)) n) := by
    filter_upwards [N76_1Fin.eventually_ball hd.1 hd.2] with n hn
    exact if_pos ⟨hd.1,hn⟩
  exact even_quantumCircle (U := ballW z r) Sk03.star_ball Z x _ ((hZ _ _ hd).congr' he.symm)

end CriticalFK.P56.Boundary

namespace CriticalFK.P56

theorem R_Preparation_of : CriticalFK.S32.R_Preparation := by
  intro z r hr
  refine ⟨MoT.S03F1.measurable_evenFld MoT.Sk03.star_ball le_rfl,
    MoT.Sk03.even_meas z r, MoT.S03A9A.loc_even (Boundary.disk_gff z r), ?_⟩
  intro K hK hKI
  obtain ⟨t₀,hA⟩ := Boundary.exists_admissible hr hK hKI
  exact ⟨t₀,hA,Boundary.even_circle_common hA⟩

end CriticalFK.P56
