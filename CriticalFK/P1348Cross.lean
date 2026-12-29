import CriticalFK.P1348Core
import CriticalFK.P1348Inner
import CriticalFK.P1205Code

/-! P1348, 6: one fibre, all plane tests: the law of the field, lowered by `4λ` in one cell, on the
piece with the high label is the law of the field on the piece with the low label. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 MoT.S05M2 P202 P1210

/-- The field minus `4λ` in the window `V`. -/
def low (k : PlaneField) (V : Window) : PlaneField :=
  k - (4 * heightGap) • regular ⊤ ((points V).indicator fun _ => (1 : ℝ))

theorem low_apply (k : PlaneField) (V : Window) (φ : PlaneTest) :
    low k V φ = k φ - 4 * heightGap * ∫ z in points V, φ z := by
  have hi : LocallyIntegrable ((points V).indicator fun _ => (1 : ℝ)) :=
    (locallyIntegrable_const (1 : ℝ)).indicator V.isOpen.measurableSet
  have h1 : regular ⊤ ((points V).indicator fun _ => (1 : ℝ)) φ =
      ∫ z, (points V).indicator (fun _ => (1 : ℝ)) z * φ z :=
    N25_2.regular_apply (hi.locallyIntegrableOn _) φ
  have h2 : ∀ z, (points V).indicator (fun _ => (1 : ℝ)) z * φ z = (points V).indicator φ z :=
    fun z => by by_cases h : z ∈ points V <;> simp [h]
  show k φ - 4 * heightGap * regular ⊤ _ φ = _
  rw [h1]
  simp only [h2]
  have h3 : MeasurableSet (points V) := V.isOpen.measurableSet
  rw [integral_indicator h3]

theorem measurable_low {X : Type} [MeasurableSpace X] {k : X → PlaneField} {V : X → Window}
    (hk : Measurable k) (hV : Measurable V) : Measurable fun x => low (k x) (V x) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : Measurable fun x => k x φ - 4 * heightGap * ∫ z in points (V x), φ z :=
    ((LQGMetric.measurable_distOn_apply φ).comp hk).sub
      (measurable_const.mul (P1205.measurable_areaInt hV φ))
  exact (funext fun x => (low_apply (k x) (V x) φ).symm) ▸ h

section
variable {Ω : Type} {𝒞 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  {Q : Measure Ω} {W : Window} {c : ℝ} {K g : Ω → PlaneField} {O : Ω → Window} {v : Ω → ℂ → ℝ}
  (F : Fib 𝒞 Q W c K g O v) (hF : S43.U6_1a) (hf : P1247.LabelFlip W c) (m : PlaneField)
  (hm : ∀ φ : PlaneTest, ∫ x, cis (K x φ) ∂Q = charGaussian (m φ) (greenCov (points W) φ φ))
  {S : Set Window} (hS : MeasurableSet S) (i : ℕ)
include F hF hf hm hS

/-- **Reversal of one label for every plane test.** -/
theorem Fib.flip (hne : (points W).Nonempty) (φ : PlaneTest) :
    (∫ x in piece g O S i (c + 2 * heightGap),
      cis (K x φ - 4 * heightGap * ∫ z in points (cel (O x) i), φ z) ∂Q) =
    ∫ x in piece g O S i (c - 2 * heightGap), cis (K x φ) ∂Q := by
  have := F.prob
  have hO : Measurable O := F.mO.mono F.le le_rfl
  have hA : Lib.N22_1Fin.Anch W := anch_of_le (admissible_of_dirichlet F.dir) le_rfl
  obtain ⟨χ, h1, h2, h3⟩ := crossing hA hne F.mK m hm φ
  let a : ℕ → ℝ := fun n => m (φ - χ n)
  have hK : ∀ ψ : PlaneTest, Measurable fun x => K x ψ := fun ψ =>
    (LQGMetric.measurable_distOn_apply ψ).comp F.mK
  have hV : ∀ ψ : PlaneTest, Measurable fun x => ∫ z in points (cel (O x) i), ψ z := fun ψ =>
    P1205.measurable_areaInt ((measurable_cel i).comp hO) ψ
  have hlim : ∀ᵐ x ∂Q, Tendsto (fun n => K x (χ n) + a n) atTop (𝓝 (K x φ)) := by
    filter_upwards [h2] with x hx
    have h4 := (tendsto_const_nhds (x := K x φ)).sub hx
    rw [sub_zero] at h4
    refine h4.congr fun n => ?_
    show K x φ - (K x (φ - χ n) - m (φ - χ n)) = K x (χ n) + m (φ - χ n)
    rw [map_sub (K x)]; ring
  have hcis := N27_1Fin.cis_cont
  have l1 := tendsto_bdd (Q := Q.restrict (piece g O S i (c + 2 * heightGap)))
    (u := fun n x => cis (K x (χ n) + a n - 4 * heightGap * ∫ z in points (cel (O x) i), χ n z))
    (v := fun x => cis (K x φ - 4 * heightGap * ∫ z in points (cel (O x) i), φ z))
    (fun n => hcis.measurable.comp (((hK _).add_const _).sub (measurable_const.mul (hV _))))
    (ae_of_all _ fun x n => (N27_1Fin.norm_cis_one _).le) (ae_restrict_of_ae (by
      filter_upwards [hlim, F.geo] with x hx hg
      exact (hcis.tendsto _).comp (hx.sub ((h3 _ ((cel_le (O x) i).trans hg.1)).const_mul _))))
  have l2 := tendsto_bdd (Q := Q.restrict (piece g O S i (c - 2 * heightGap)))
    (u := fun n x => cis (K x (χ n) + a n)) (v := fun x => cis (K x φ))
    (fun n => hcis.measurable.comp ((hK _).add_const _))
    (ae_of_all _ fun x n => (N27_1Fin.norm_cis_one _).le) (ae_restrict_of_ae (by
      filter_upwards [hlim] with x hx
      exact (hcis.tendsto _).comp hx))
  refine tendsto_nhds_unique l1 (l2.congr fun n => ?_)
  have h5 := F.flip_in hF hf hS i (χ n) (h1 n)
  have hadd : ∀ s t : ℝ, cis (s + t) = cis t * cis s := fun s t => by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e1 : ∀ x, cis (K x (χ n) + a n) = cis (a n) * cis (K x (χ n)) := fun x => hadd _ _
  have e2 : ∀ x, cis (K x (χ n) + a n - 4 * heightGap * ∫ z in points (cel (O x) i), χ n z) =
      cis (a n) * cis (K x (χ n) - 4 * heightGap * ∫ z in points (cel (O x) i), χ n z) := fun x => by
    rw [← hadd]; congr 1; ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, h5]

/-- **The reversal as an equality of laws.** -/
theorem Fib.flip_law (hne : (points W).Nonempty) {T : Set PlaneField} (hT : MeasurableSet T) :
    Q (piece g O S i (c + 2 * heightGap) ∩ {x | low (K x) (cel (O x) i) ∈ T}) =
      Q (piece g O S i (c - 2 * heightGap) ∩ {x | K x ∈ T}) := by
  have := F.prob
  have hO : Measurable O := F.mO.mono F.le le_rfl
  have hl : Measurable fun x => low (K x) (cel (O x) i) :=
    measurable_low F.mK ((measurable_cel i).comp hO)
  have key : (Q.restrict (piece g O S i (c + 2 * heightGap))).map
      (fun x => low (K x) (cel (O x) i)) =
      (Q.restrict (piece g O S i (c - 2 * heightGap))).map K := by
    refine N37_4Fin.law_ext fun φ => ?_
    rw [integral_map hl.aemeasurable (m_cis φ).aestronglyMeasurable,
      integral_map F.mK.aemeasurable (m_cis φ).aestronglyMeasurable]
    simp only [low_apply]
    exact F.flip hF hf m hm hS i hne φ
  have h1 := congrArg (fun μ : Measure PlaneField => μ T) key
  simp only [Measure.map_apply hl hT, Measure.map_apply F.mK hT] at h1
  rw [Measure.restrict_apply (hl hT), Measure.restrict_apply (F.mK hT)] at h1
  rw [inter_comm, inter_comm (piece g O S i (c - 2 * heightGap))]
  exact h1

end
end CriticalFK.P1348
