import CriticalFK.P1135Geo
import CriticalFK.P25Ker
import CriticalFK.P801Defs
import IGBlueprint.Lib.N42_1CovSplit
import IGBlueprint.Lib.N25_4FinSel
import IGBlueprint.Lib.N26_1FinField
import IGBlueprint.Lib.N27_1FinCond
import IGBlueprint.Lib.CurveBorel

/-! P1135: the ordinary level line with independent fields on its two sides; the field on the left
side is revealed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
open CriticalFK.S10 (heightGap)
open scoped Classical ENNReal
namespace CriticalFK.P1135
open P25

/-- The variance on the side `t`. -/
def va (t : Side) (Φ : HTest) (c : Curve) : ℝ := greenCov (points (dm t c)) Φ Φ

theorem measurable_va (t : Side) (Φ : HTest) : Measurable (va t Φ) :=
  (N25_4Fin.measurable_gc Φ).comp (measurable_dm t)

theorem va_nonneg (t : Side) (Φ : HTest) (c : Curve) : 0 ≤ va t Φ c :=
  InteractingSLE.LocalSets.zeroGFFTestCov_self_nonneg (dm t c).isOpen (dm_sub t c) Φ

theorem measurable_charG : Measurable fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  have : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by unfold charGaussian; fun_prop
  exact this.measurable

theorem gc_zero (t : Side) (Φ : HTest) (c : Curve) :
    gc (points (dm t c)) (fun _ => 0) Φ = charGaussian 0 (va t Φ c) := by
  unfold gc charGaussian va
  simp only [zero_mul, integral_zero]
  congr 1; push_cast; ring

theorem cis_eq (x : ℝ) : cis x = Complex.exp (Complex.I * (x : ℂ)) := by
  unfold cis; rw [mul_comm]

/-- **The centred field on one side**, as a kernel. -/
theorem exists_side_kernel (t : Side) : ∃ N : Kernel Curve HField, IsMarkovKernel N ∧
    ∀ c (Φ : HTest), ∫ u, cis (u Φ) ∂N c = charGaussian 0 (va t Φ c) := by
  obtain ⟨N, h1, h2⟩ := exists_kernel (D := fun c => points (dm t c)) (m := fun _ _ => 0) (B := 0)
    (fun c => ⟨(dm t c).isOpen, dm_sub t c⟩) (fun _ => measurable_const) (fun _ _ => by simp)
    (fun Φ => by
      simp only [gc_zero]
      exact measurable_charG.comp (measurable_const.prodMk (measurable_va t Φ)))
  refine ⟨N, h1, fun c Φ => ?_⟩
  simp only [cis_eq]
  rw [h2, gc_zero]

def ker (t : Side) : Kernel Curve HField := (exists_side_kernel t).choose

instance (t : Side) : IsMarkovKernel (ker t) := (exists_side_kernel t).choose_spec.1

theorem ker_cis (t : Side) (c : Curve) (Φ : HTest) :
    ∫ u, cis (u Φ) ∂ker t c = charGaussian 0 (va t Φ c) := (exists_side_kernel t).choose_spec.2 c Φ

/-- The constant `2λ` on the right side. -/
def ht (c : Curve) : ℂ → ℝ := (points (dm .right c)).indicator fun _ => 2 * heightGap

def mf (c : Curve) : HField := regular hWin (ht c)

theorem ht_loc (c : Curve) : LocallyIntegrableOn (ht c) (points hWin) := by
  refine LocallyIntegrable.locallyIntegrableOn ?_ _
  refine (locallyIntegrable_const (2 * heightGap)).mono
    (measurable_const.indicator (dm .right c).isOpen.measurableSet).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  exact norm_indicator_le_norm_self _ _

theorem mf_apply (c : Curve) (Φ : HTest) : mf c Φ = ∫ z, ht c z * Φ z :=
  N25_2.regular_apply (ht_loc c) Φ

theorem measurable_mf : Measurable mf := by
  refine measurable_distOn_iff.2 fun Φ => ?_
  simp only [mf_apply]
  have h1 : Measurable fun q : Curve × ℂ => ht q.1 q.2 := by
    have hs : MeasurableSet {q : Curve × ℂ | q.2 ∈ points (dm .right q.1)} :=
      (((measurable_dm .right).comp measurable_fst).prodMk measurable_snd) P201.meas_mem2
    exact (measurable_const (a := 2 * heightGap)).indicator hs
  have h2 : StronglyMeasurable fun q : Curve × ℂ => ht q.1 q.2 * Φ q.2 :=
    (h1.mul (Φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact (h2.integral_prod_right (ν := volume)).measurable

/-- The sample space: the line, the field on the left, the field on the right. -/
abbrev Om := (Curve × HField) × HField

/-- What is revealed: the line and the field on the left. -/
def g (x : Curve × HField) : HField := x.2 + mf x.1

def hh (ω : Om) : HField := ω.2 + g ω.1

theorem measurable_g : Measurable g := by
  refine measurable_distOn_iff.2 fun Φ => ?_
  exact ((measurable_distOn_apply Φ).comp measurable_snd).add
    (((measurable_distOn_apply Φ).comp measurable_mf).comp measurable_fst)

theorem measurable_hh : Measurable hh := by
  refine measurable_distOn_iff.2 fun Φ => ?_
  exact ((measurable_distOn_apply Φ).comp measurable_snd).add
    (((measurable_distOn_apply Φ).comp measurable_g).comp measurable_fst)

instance : IsProbabilityMeasure (ln 0 0) := ln_prob r0 r0

/-- The law of what is revealed. -/
def mu : Measure (Curve × HField) := ln 0 0 ⊗ₘ ker .left

instance : IsProbabilityMeasure mu := by unfold mu; infer_instance

def Pr : Measure Om := mu ⊗ₘ (ker .right).comap Prod.fst measurable_fst

instance : IsProbabilityMeasure Pr := by unfold Pr; infer_instance

theorem mc (Φ : HTest) : Measurable fun T : HField => cis (T Φ) :=
  N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply Φ)

theorem cis_add (x y : ℝ) : cis (x + y) = cis x * cis y := by
  unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cis_charG (x v : ℝ) : charGaussian 0 v * cis x = charGaussian x v := by
  unfold cis charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The conditional character given the revealed part.** -/
theorem cond_char {B : Set (Curve × HField)} (hB : MeasurableSet B) (Φ : HTest) :
    ∫ ω in Prod.fst ⁻¹' B, cis (hh ω Φ) ∂Pr =
      ∫ x in B, charGaussian (g x Φ) (va .right Φ x.1) ∂mu := by
  have e : (Prod.fst ⁻¹' B : Set Om) = B ×ˢ univ := by ext; simp
  have hi : Integrable (fun ω : Om => cis (hh ω Φ)) Pr :=
    Integrable.of_bound ((mc Φ).comp measurable_hh).aestronglyMeasurable 1
      (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
  rw [e, Pr, Measure.setIntegral_compProd hB MeasurableSet.univ hi.integrableOn]
  refine setIntegral_congr_fun hB fun x _ => ?_
  simp only [Measure.restrict_univ, Kernel.comap_apply]
  have e2 : ∀ u : HField, cis (hh (x, u) Φ) = cis (u Φ) * cis (g x Φ) := fun u => cis_add _ _
  simp only [e2]
  rw [integral_mul_const, ker_cis, cis_charG]

theorem map_fst : Pr.map Prod.fst = mu := by
  have : Pr.fst = mu := by unfold Pr; exact Measure.fst_compProd _ _
  exact this

/-- **The record** of the line and the field on the left. -/
theorem full : P801.FullRecord (MeasurableSpace.comap (Prod.fst : Om → _) inferInstance) Pr hWin hh
    (fun ω => g ω.1) fun ω => dm .right ω.1.1 where
  le := measurable_fst.comap_le
  hm := measurable_hh
  gm := measurable_g.comp (comap_measurable _)
  om := ((measurable_dm .right).comp measurable_fst).comp (comap_measurable _)
  sub := ae_of_all _ fun ω => dm_le _ _
  cond := by
    rintro E ⟨B, hB, rfl⟩ Φ
    rw [cond_char hB, ← map_fst, setIntegral_map hB ?_ measurable_fst.aemeasurable]
    · rfl
    · exact (measurable_charG.comp (((measurable_distOn_apply Φ).comp measurable_g).prodMk
        ((measurable_va .right Φ).comp measurable_fst))).aestronglyMeasurable

/-- The character of the field given the line. -/
theorem line_char : ∀ᵐ c ∂ln 0 0, ∀ Φ : HTest,
    ∫ u, charGaussian (g (c, u) Φ) (va .right Φ c) ∂ker .left c =
      gc (points (dm .right c) ∪ points (dm .left c)) (M c) Φ := by
  filter_upwards [ae_M] with c hc Φ
  have e2 : ∀ u : HField, charGaussian (g (c, u) Φ) (va .right Φ c) =
      cis (u Φ) * charGaussian (mf c Φ) (va .right Φ c) := fun u => by
    show charGaussian (u Φ + mf c Φ) _ = _
    unfold cis charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp only [e2]
  rw [integral_mul_const, ker_cis]
  have hv : greenCov (points (dm .right c) ∪ points (dm .left c)) Φ Φ =
      va .right Φ c + va .left Φ c :=
    N42_1CovSplit.greenCov_union (dm .right c).isOpen (dm .left c).isOpen (dm_sub _ c) (dm_sub _ c)
      (dm_disj c) Φ Φ
  have hm : ∫ z in points (dm .right c) ∪ points (dm .left c), M c z * Φ z = mf c Φ := by
    have hU : MeasurableSet (points (dm .right c) ∪ points (dm .left c)) :=
      ((dm .right c).isOpen.union (dm .left c).isOpen).measurableSet
    rw [mf_apply, ← integral_indicator hU]
    congr 1
    funext z
    by_cases h1 : z ∈ points (dm .right c)
    · rw [indicator_of_mem (mem_union_left _ h1), hc.1 z h1, ht, indicator_of_mem h1]
    · rw [ht, indicator_of_notMem h1, zero_mul]
      by_cases h2 : z ∈ points (dm .left c)
      · rw [indicator_of_mem (mem_union_right _ h2), hc.2 z h2, zero_mul]
      · exact indicator_of_notMem (fun h => h.elim h1 h2) _
  unfold gc
  rw [hm, show QuantumZipper.zeroGFFTestCov _ Φ Φ = _ from hv]
  unfold charGaussian; rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- **The law of the field.** -/
theorem law_hh : Pr.map hh = gffLaw hWin (two 0 (2 * heightGap)) := by
  have hl : LocallyIntegrableOn (two 0 (2 * heightGap)) (points hWin) :=
    (continuousOn_two _ _).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  have hU : LQGMetric.ZBAdmissible hWin := LQGMetric.zbAdmissible_of_subset_H subset_rfl
  refine N27_1Fin.map_eq_gff hU hl (N26_1Fin.gff_of_char hU hl measurable_hh fun Φ => ?_)
  have h1 := cond_char MeasurableSet.univ Φ
  rw [preimage_univ, Measure.restrict_univ, Measure.restrict_univ] at h1
  have hi : Integrable (fun x : Curve × HField => charGaussian (g x Φ) (va .right Φ x.1)) mu :=
    Integrable.of_bound (measurable_charG.comp (((measurable_distOn_apply Φ).comp measurable_g).prodMk
        ((measurable_va .right Φ).comp measurable_fst))).aestronglyMeasurable 1
      (ae_of_all _ fun x => P201.norm_charG (va_nonneg _ _ _))
  rw [h1, mu, Measure.integral_compProd hi, integral_congr_ae (line_char.mono fun c h => h Φ),
    line_id]
  have hf : ∫ z in H, two 0 (2 * heightGap) z * Φ z = ∫ z, two 0 (2 * heightGap) z * Φ z := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hz (Φ.tsupport_subset h), mul_zero]
  unfold gc charGaussian
  rw [hf]
  show Complex.exp (_ - ((1 / 2 * greenCov H Φ Φ : ℝ) : ℂ)) =
    Complex.exp (_ - ((greenCov H Φ Φ : ℝ) : ℂ) / 2)
  congr 1; push_cast; ring

/-- The field on the left vanishes in a fixed window on the right. -/
theorem left_zero {c : Curve} {K : Window} (hK : K ≤ dm .right c) :
    ∀ᵐ u ∂ker .left c, restrictField K u = 0 := by
  have hKH : K ≤ hWin := hK.trans (dm_le _ _)
  have hr : Measurable (restrictField K : HField → Fld K) := N2_3R.measurable_restrictField hKH
  have : IsProbabilityMeasure ((ker .left c).map (restrictField K : HField → Fld K)) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 inferInstance
  have e : (ker .left c).map (restrictField K : HField → Fld K) = Measure.dirac 0 := by
    refine InteractingSLE.Coupling.ext_of_integral_cexp fun ψ => ?_
    have hm : Measurable fun T : Fld K => Complex.exp (Complex.I * (T ψ : ℂ)) :=
      InteractingSLE.GFF.measurable_exp_I_mul (measurable_distOn_apply ψ)
    rw [integral_map hr.aemeasurable hm.aestronglyMeasurable,
      integral_dirac' _ _ hm.stronglyMeasurable]
    simp only [N2_3R.restrictField_apply hKH]
    have h1 := ker_cis .left c (asTest hWin ψ)
    simp only [cis_eq] at h1
    have h0 : va .left (asTest hWin ψ) c = 0 := by
      refine N42_1CovSplit.greenCov_off_right _ _ ?_
      rw [N2_3.coe_asTest ψ (ψ.tsupport_subset.trans hKH)]
      exact (dm_disj c).symm.mono_right (ψ.tsupport_subset.trans hK)
    rw [h1, h0]
    simp [charGaussian]
  have : StandardBorelSpace (Fld K) := LQGMetric.standardBorelSpace_distOn K
  have h2 : ∀ᵐ T ∂(ker .left c).map (restrictField K : HField → Fld K), T = 0 := by
    rw [e]
    exact (ae_dirac_iff (measurableSet_singleton _)).2 rfl
  exact ae_of_ae_map hr.aemeasurable h2

/-- **The mean on the right side is `2λ`**, for all tests at once. -/
theorem ae_mean : ∀ᵐ x ∂mu, ∀ Φ : HTest, tsupport Φ ⊆ points (dm .right x.1) →
    g x Φ = ∫ z, (2 * heightGap) * Φ z := by
  have h : ∀ᵐ x ∂mu, ∀ s : Finset ℕ, P201.fu s ≤ dm .right x.1 →
      restrictField (P201.fu s) x.2 = 0 := by
    refine ae_all_iff.2 fun s => ?_
    have : StandardBorelSpace (Fld (P201.fu s)) := LQGMetric.standardBorelSpace_distOn _
    by_cases hs : P201.fu s ≤ hWin
    · have hA : MeasurableSet {c | P201.fu s ≤ dm .right c} :=
        measurable_dm .right (P201.meas_sub (P201.fu s).isOpen)
      have hB : MeasurableSet {u : HField | restrictField (P201.fu s) u = 0} :=
        N2_3R.measurable_restrictField hs (measurableSet_singleton 0)
      have hm : MeasurableSet {x : Curve × HField | P201.fu s ≤ dm .right x.1 →
          restrictField (P201.fu s) x.2 = 0} := by
        have := (measurable_fst (β := HField) hA).compl.union (measurable_snd (α := Curve) hB)
        convert this using 1
        ext x
        simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage]
        tauto
      refine Measure.ae_compProd_of_ae_ae hm (ae_of_all _ fun c => ?_)
      by_cases hc : P201.fu s ≤ dm .right c
      · exact (left_zero hc).mono fun u hu _ => hu
      · exact ae_of_all _ fun u h => absurd h hc
    · exact ae_of_all _ fun x h => absurd (h.trans (dm_le _ _)) hs
  filter_upwards [h] with x hx Φ hΦ
  obtain ⟨s, hs1, hs2⟩ : ∃ s : Finset ℕ, tsupport Φ ⊆ points (P201.fu s) ∧
      P201.fu s ≤ dm .right x.1 := by
    obtain ⟨s, hmono, hsub, hcov⟩ := P201.exists_fu (dm .right x.1)
    obtain ⟨k, hk⟩ := Φ.hasCompactSupport.isCompact.elim_directed_cover
      (fun k => (P201.fu (s k) : Set ℂ)) (fun k => (P201.fu (s k)).isOpen) (hΦ.trans hcov.ge)
      hmono.directed_le
    exact ⟨s k, hk, hsub k⟩
  have h1 : x.2 Φ = 0 := by
    let ψ : Test (P201.fu s) := ⟨Φ, Φ.contDiff, Φ.hasCompactSupport, hs1⟩
    have h2 := congrArg (fun T : Fld (P201.fu s) => T ψ) (hx s hs2)
    simp only [N2_3R.restrictField_apply (hs2.trans (dm_le _ _))] at h2
    have h3 : asTest hWin ψ = Φ := DFunLike.coe_injective
      (N2_3.coe_asTest ψ (Φ.tsupport_subset))
    rw [h3] at h2
    exact h2
  show x.2 Φ + mf x.1 Φ = _
  rw [h1, zero_add, mf_apply]
  congr 1
  funext z
  by_cases hz : z ∈ points (dm .right x.1)
  · rw [ht, indicator_of_mem hz]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hz (hΦ h), mul_zero, mul_zero]

theorem ae_line {p : Curve → Prop} (h : ∀ᵐ c ∂ln 0 0, p c) : ∀ᵐ ω ∂Pr, p ω.1.1 := by
  have h1 : ∀ᵐ x ∂mu, p x.1 := by
    have : mu.map Prod.fst = ln 0 0 := by unfold mu; exact Measure.fst_compProd _ _
    rw [← this] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  rw [← map_fst] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

end CriticalFK.P1135
