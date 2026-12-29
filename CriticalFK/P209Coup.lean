import CriticalFK.P209Mean
import CriticalFK.P223Standard

/-! P209: given a wall, the pair is the coupling of an asymmetric two-valued set, hence that set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The joint law of the restricted field and the layer. -/
def joint (V : Window) (K₁ : Measure Layer) (K₂ : Kernel Layer PlaneField) : Measure (Fld V × Layer) :=
  (K₁ ⊗ₘ K₂).map fun q => (restrictField V q.2, q.1)

section
variable {V : Window} (hV : ZBAdmissible V) {c c' : ℝ} {K₁ : Measure Layer} [IsProbabilityMeasure K₁]
  {K₂ : Kernel Layer PlaneField} [IsMarkovKernel K₂] (hC : Cpl V c c' K₁ K₂)

theorem meas_joint : Measurable fun q : Layer × PlaneField => (restrictField V q.2, q.1) :=
  ((Lib.N2_3R.measurable_restrictField (U := ⊤) (V := V) le_top).comp measurable_snd).prodMk measurable_fst

include hV hC

/-- Characters of the joint law. -/
theorem joint_char (φ : Test V) {B : Set Layer} (hB : MeasurableSet B) :
    ∫ q in Prod.fst ⁻¹' B, cis (restrictField V q.2 φ) ∂(K₁ ⊗ₘ K₂) = ∫ A in B, vl V A φ ∂K₁ := by
  have hm : Measurable fun q : Layer × PlaneField => cis (restrictField V q.2 φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp
      ((Lib.N2_3R.measurable_restrictField (U := ⊤) (V := V) le_top).comp measurable_snd))
  have hi : Integrable (fun q : Layer × PlaneField => cis (restrictField V q.2 φ)) (K₁ ⊗ₘ K₂) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun T => (Lib.N27_1Fin.norm_cis_one _).le)
  have e : (Prod.fst ⁻¹' B : Set (Layer × PlaneField)) = B ×ˢ univ := by ext x; simp
  rw [e, Measure.setIntegral_compProd hB MeasurableSet.univ hi.integrableOn]
  simp only [Measure.restrict_univ]
  exact setIntegral_congr_ae hB ((chr_all hV hC).mono fun A h _ => h φ)

theorem joint_fst : (joint V K₁ K₂).map Prod.fst = gffLaw V fun _ => c := by
  unfold joint
  rw [Measure.map_map measurable_fst meas_joint]
  refine Lib.N27_1Fin.map_eq_gff hV (locInt_const _ _) (Lib.N26_1Fin.gff_of_char hV (locInt_const _ _)
    (measurable_fst.comp meas_joint) fun φ => ?_)
  have h := joint_char hV hC φ MeasurableSet.univ
  rw [preimage_univ, setIntegral_univ, setIntegral_univ, tot_all hV hC, ← integral_const_mul] at h
  exact h

/-- **The coupling.** -/
theorem joint_coupling {σ : ℝ} (hσ : c' = c + σ * heightGap) :
    TwoValuedCoupling V c ((2 - σ) * heightGap) ((2 + σ) * heightGap) (joint V K₁ K₂) := by
  have hst := P223.layer_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : Nonempty (Layer × PlaneField) := ⟨(emptyLayer, 0)⟩
  refine ⟨(Measure.isProbabilityMeasure_map_iff meas_joint.aemeasurable).2 inferInstance, joint_fst hV hC, ?_, ?_⟩
  · have h1 : ∀ᵐ q ∂(K₁ ⊗ₘ K₂), ValidLayer V q.1 ∧ volume (q.1.trace ∩ points V) = 0 ∧
        IsConnected (q.1.trace ∪ (points V)ᶜ) ∧
        ∀ n, CellIndex V q.1 n → q.1.label n = c' - 2 * heightGap ∨ q.1.label n = c' + 2 * heightGap := by
      have h2 := hC.lay
      rw [← Measure.fst_compProd K₁ K₂] at h2
      exact ae_of_ae_map measurable_fst.aemeasurable h2
    refine ae_map_of meas_joint (h1.mono fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, fun n hn => ?_⟩)
    refine (hq.2.2.2 n hn).imp (fun h => h.trans ?_) fun h => h.trans ?_
    · rw [hσ]; ring
    · rw [hσ]; ring
  · intro B hB φ
    have hm1 : Measurable fun x : Fld V × Layer => cis (x.1 φ) :=
      Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp measurable_fst)
    have hm2 : Measurable fun x : Fld V × Layer => vl V x.2 φ := (vl_meas hV φ).comp measurable_snd
    have e1 : ∀ x : Fld V × Layer, charGaussian (∫ z, layerMean V x.2 z * φ z) (greenCov (points V \ x.2.trace) φ φ) =
        vl V x.2 φ := fun x => by unfold vl; rw [points_offL]
    simp only [e1]
    unfold joint
    rw [setIntegral_map (measurable_snd hB) hm1.aestronglyMeasurable meas_joint.aemeasurable,
      setIntegral_map (measurable_snd hB) hm2.aestronglyMeasurable meas_joint.aemeasurable]
    refine (joint_char hV hC φ hB).trans ?_
    have h3 := setIntegral_map (μ := K₁ ⊗ₘ K₂) (f := fun A => vl V A φ) hB
      (vl_meas hV φ).aestronglyMeasurable measurable_fst.aemeasurable
    rw [show (K₁ ⊗ₘ K₂).map Prod.fst = K₁ from Measure.fst_compProd K₁ K₂] at h3
    exact h3
end

/-- The asymmetric set. -/
abbrev asy (V : Window) (c σ : ℝ) : Fld V → Layer := twoValued V c ((2 - σ) * heightGap) ((2 + σ) * heightGap)

/-- **Given a wall.** The height of the parent is an odd distance away, so it is adjacent, and the cut layer
is the asymmetric set. -/
theorem cpl_unique (ha : U6_1a) {V : Window} (hD : IsDirichletDomain V) (hne : (points V).Nonempty) {c c' : ℝ}
    {K₁ : Measure Layer} [IsProbabilityMeasure K₁] {K₂ : Kernel Layer PlaneField} [IsMarkovKernel K₂]
    (hC : Cpl V c c' K₁ K₂) (hodd : ∃ j : ℤ, c' = c + (2 * j + 1) * heightGap) :
    ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧ c' = c + σ * heightGap ∧
      ∀ᵐ A ∂K₁, ∀ᵐ k ∂K₂ A, A.trace = (asy V c σ (restrictField V k)).trace := by
  have hV := admissible_of_dirichlet hD
  have hg := heightGap_pos'
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨h1, h2⟩ := height_near hV hC hne
  have h3 : ((2 * j + 1 : ℤ) : ℝ) ≤ 2 := by
    push_cast; by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hg; linarith
  have h4 : (-2 : ℝ) ≤ ((2 * j + 1 : ℤ) : ℝ) := by
    push_cast; by_contra h; push Not at h
    have := mul_lt_mul_of_pos_right h hg; linarith
  have h5 : 2 * j + 1 ≤ 2 := by exact_mod_cast h3
  have h6 : -2 ≤ 2 * j + 1 := by exact_mod_cast h4
  have hσ : ((2 * j + 1 : ℤ) : ℝ) = -1 ∨ ((2 * j + 1 : ℤ) : ℝ) = 1 := by
    have : j = -1 ∨ j = 0 := by omega
    rcases this with rfl | rfl
    · left; norm_num
    · right; norm_num
  refine ⟨((2 * j + 1 : ℤ) : ℝ), hσ, by rw [hj]; push_cast; ring, ?_⟩
  set σ : ℝ := ((2 * j + 1 : ℤ) : ℝ) with hσd
  have hcσ : c' = c + σ * heightGap := by rw [hj, hσd]; push_cast; ring
  have hP := joint_coupling hV hC hcσ
  have hab : 0 < (2 - σ) * heightGap ∧ 0 < (2 + σ) * heightGap ∧
      2 * heightGap ≤ (2 - σ) * heightGap + (2 + σ) * heightGap := by
    refine ⟨mul_pos ?_ hg, mul_pos ?_ hg, by nlinarith⟩ <;> rcases hσ with h | h <;> rw [h] <;> norm_num
  have h7 := (ha.2.1 V hD c _ _ hab.1 hab.2.1 hab.2.2).2 _ hP
  have h8 := ae_of_ae_map meas_joint.aemeasurable h7
  exact (Measure.ae_ae_of_ae_compProd h8).mono fun A h => h.mono fun k hk => hk.1

end CriticalFK.P209
