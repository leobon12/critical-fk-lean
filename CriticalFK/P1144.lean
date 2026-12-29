import CriticalFK.P1078Plan
import CriticalFK.P201StageLim

/-! P1144: from the finite cell records to the whole record on an admissible window.
The bounded case is `P201.ident_lim`; here the Green variance is controlled by the dual
formulas of `P201.Adm`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.N27_1Fin (norm_cis_one)
open scoped Classical

namespace CriticalFK.P1144
open P201

section
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovExt
variable {U : Window} (hU : LQGMetric.ZBAdmissible U)
include hU

/-- **Disjoint pieces are independent.** -/
theorem gv_union {A B : Window} (hd : Disjoint (A : Set ℂ) (B : Set ℂ)) (hA : A ≤ U) (hB : B ≤ U)
    (φ : Test U) : gv ((A : Set ℂ) ∪ B) φ = gv (A : Set ℂ) φ + gv (B : Set ℂ) φ := by
  have hAB : A ⊔ B ≤ U := sup_le hA hB
  have hc := φ.continuous
  have e : ((A ⊔ B : Window) : Set ℂ) = (A : Set ℂ) ∪ B := rfl
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_of_forall_pos_le_add fun ε hε => ?_)
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hAB φ hε
    rw [e] at hf h
    obtain ⟨h1, h2, h3, h4⟩ := zs_split A.isOpen B.isOpen hd hf
    have i1 := Adm.dual_le hU hA φ h1
    have i2 := Adm.dual_le hU hB φ h2
    have i3 : ∫ z, f z * φ z = (∫ z, (A : Set ℂ).indicator f z * φ z) +
        ∫ z, (B : Set ℂ).indicator f z * φ z := by
      rw [← integral_add (zs_int h1 hc) (zs_int h2 hc)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show f z * φ z = _
      conv_lhs => rw [h3]
      simp [add_mul]
    linarith
  · obtain ⟨f, hf, h⟩ := Adm.dual_ge hU hA φ (half_pos hε)
    obtain ⟨g, hg, h'⟩ := Adm.dual_ge hU hB φ (half_pos hε)
    have hDN := isDNSpace_zeroSpace ((A : Set ℂ) ∪ B)
    have hf' := zs_mono (subset_union_left (t := (B : Set ℂ))) hf
    have hg' := zs_mono (subset_union_right (s := (A : Set ℂ))) hg
    have hfg : f + g ∈ zeroSpace ((A : Set ℂ) ∪ B) := hDN.add_mem _ hf' _ hg'
    have i1 := Adm.dual_le (W := A ⊔ B) hU hAB φ hfg
    obtain ⟨-, -, -, h4⟩ := zs_split A.isOpen B.isOpen hd hfg
    have zf : ∀ z ∉ (A : Set ℂ), f z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hf.2.2 h)
    have zg : ∀ z ∉ (B : Set ℂ), g z = 0 := fun z hz =>
      image_eq_zero_of_notMem_tsupport fun h => hz (hg.2.2 h)
    have hd' : ∀ z, z ∈ (A : Set ℂ) → z ∉ (B : Set ℂ) := fun z h1 h2 => hd.le_bot ⟨h1, h2⟩
    have e1 : (A : Set ℂ).indicator (f + g) = f := by
      funext z; by_cases h1 : z ∈ (A : Set ℂ)
      · simp [h1, zg z (hd' z h1)]
      · simp [h1, zf z h1]
    have e2 : (B : Set ℂ).indicator (f + g) = g := by
      funext z; by_cases h1 : z ∈ (B : Set ℂ)
      · simp [h1, zf z fun h => hd' z h h1]
      · simp [h1, zg z h1]
    rw [e1, e2] at h4
    have i3 : ∫ z, (f + g) z * φ z = (∫ z, f z * φ z) + ∫ z, g z * φ z := by
      rw [← integral_add (zs_int hf hc) (zs_int hg hc)]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp [add_mul])
    rw [e] at i1
    rw [h4, i3] at i1
    linarith

end

variable {U : Window} {Sel : Set ℝ} {B : ℝ}

theorem mean_lim (hSel : MeasurableSet Sel) (hB : 0 ≤ B)
    (x : Rec) (φ : Test U) :
    Tendsto (fun N => ∫ z, SM U Sel B (· < N) (trunc N x) z * φ z) atTop
      (𝓝 (∫ z, SM U Sel B (fun _ => True) x z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => B * |φ z|)
    (fun N => (((P1078.stage_presc hSel hB).mz _).mul φ.continuous.measurable).aestronglyMeasurable)
    ((test_int φ).abs.const_mul _) (fun N => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (SM_abs hB _ _) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (ix (off U x.1) z)] with N hN
    rw [SM_trunc hN]

theorem gv_lim (hU : LQGMetric.ZBAdmissible U) (x : Rec) (φ : Test U) :
    Tendsto (fun N => gv (SW U Sel (· < N) (trunc N x) : Set ℂ) φ) atTop
      (𝓝 (gv (SW U Sel (fun _ => True) x : Set ℂ) φ)) := by
  set W := off U x.1
  set S := SW U Sel (fun _ => True) x
  have hWU : W ≤ U := off_le _ _
  have hSU : S ≤ U := (SW_le x).trans hWU
  have hpU : ∀ I, part W I ≤ U := fun I z hz => hWU hz.1
  have hd : ∀ N : ℕ, Disjoint (part W (Iio N) : Set ℂ) (part W (Ici N)) := fun N => by
    rw [disjoint_left]; intro z h1 h2; exact absurd (show ix W z < N from h1.2) (not_lt.2 h2.2)
  have h1 := Adm.gv_iSup hU (W := fun N : ℕ => S ⊓ part W (Iio N))
    (fun i j hij z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 hij⟩) (fun N => inf_le_left.trans hSU) φ
  have e1 : ⋃ N : ℕ, ((S ⊓ part W (Iio N) : Window) : Set ℂ) = S := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨N, hN⟩ := mem_iUnion.1 h; exact hN.1
    · exact mem_iUnion.2 ⟨ix W z + 1, h, SW_le x h, Nat.lt_succ_self _⟩
  have h2 := Adm.gv_iSup hU (W := fun N : ℕ => part W (Iio N))
    (fun i j hij z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hij⟩) (fun N => hpU _) φ
  have e2 : ⋃ N : ℕ, (part W (Iio N) : Set ℂ) = W := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨N, hN⟩ := mem_iUnion.1 h; exact hN.1
    · exact mem_iUnion.2 ⟨ix W z + 1, h, Nat.lt_succ_self _⟩
  rw [e1] at h1
  rw [e2] at h2
  have e3 : ∀ N : ℕ, gv (part W (Ici N) : Set ℂ) φ = gv (W : Set ℂ) φ - gv (part W (Iio N) : Set ℂ) φ := by
    intro N
    have e : (W : Set ℂ) = (part W (Iio N) : Set ℂ) ∪ part W (Ici N) := by
      ext z
      refine ⟨fun h => ?_, fun h => h.elim (fun h => h.1) fun h => h.1⟩
      exact (lt_or_ge (ix W z) N).imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h, h'⟩
    have := gv_union hU (hd N) (hpU _) (hpU _) φ
    rw [← e] at this
    linarith
  have h3 : Tendsto (fun N : ℕ => gv (part W (Ici N) : Set ℂ) φ) atTop (𝓝 0) := by
    simp_rw [e3]
    simpa using h2.const_sub (gv (W : Set ℂ) φ)
  have h4 := h1.add h3
  rw [add_zero] at h4
  refine h4.congr fun N => ?_
  have h5 : Disjoint ((S ⊓ part W (Iio N) : Window) : Set ℂ) (part W (Ici N)) :=
    (hd N).mono_left fun z (hz : z ∈ S ⊓ part W (Iio N)) => hz.2
  rw [SW_trunc, ← gv_union hU h5 (inf_le_left.trans hSU) (hpU _)]

/-- **The identity in the limit.** -/
theorem ident_lim (hU : LQGMetric.ZBAdmissible U) (hSel : MeasurableSet Sel) (hB : 0 ≤ B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}
    (hh : Measurable h) {r : Ω → Rec} (hr : Measurable r)
    (hI : ∀ N, Ident P h (fun ω => trunc N (r ω)) (SM U Sel B (· < N)) (SW U Sel (· < N))) :
    Ident P h r (SM U Sel B fun _ => True) (SW U Sel fun _ => True) := by
  intro C hC φ
  have hP := P1078.stage_presc (U := U) (p := fun _ => True) hSel hB
  have hPN : ∀ N : ℕ, Presc U B (SM U Sel B (· < N)) (SW U Sel (· < N)) := fun N => P1078.stage_presc hSel hB
  set f : Ω → ℂ := fun ω => cis (h ω φ)
  set g : Ω → ℂ := fun ω => charGaussian (∫ z, SM U Sel B (fun _ => True) (r ω) z * φ z)
    (gv (SW U Sel (fun _ => True) (r ω) : Set ℂ) φ)
  have if' : Integrable f P := Integrable.of_bound
    (cis_cont.measurable.comp ((meas_ev φ).comp hh)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_cis_one _).le)
  have ig : Integrable g P := Integrable.of_bound ((hP.meas φ).comp hr).aestronglyMeasurable 1
    (ae_of_all _ fun _ => P1078.presc_norm hU hP φ _)
  -- events seen at a finite stage
  have h1 : ∀ (M : ℕ) (E : Set Rec), MeasurableSet E →
      ∫ ω in r ⁻¹' (trunc M ⁻¹' E), f ω ∂P = ∫ ω in r ⁻¹' (trunc M ⁻¹' E), g ω ∂P := by
    intro M E hE
    have h2 : Tendsto (fun N => ∫ ω in r ⁻¹' (trunc M ⁻¹' E),
        charGaussian (∫ z, SM U Sel B (· < N) (trunc N (r ω)) z * φ z)
          (gv (SW U Sel (· < N) (trunc N (r ω)) : Set ℂ) φ) ∂P) atTop
        (𝓝 (∫ ω in r ⁻¹' (trunc M ⁻¹' E), g ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 1)
        (fun N => (((hPN N).meas φ).comp ((meas_trunc N).comp hr)).aestronglyMeasurable)
        (integrable_const _) (fun N => ae_of_all _ fun ω => P1078.presc_norm hU (hPN N) φ _)
        (ae_of_all _ fun ω => (charG_cont.tendsto _).comp
          ((mean_lim hSel hB (r ω) φ).prodMk_nhds (gv_lim hU (r ω) φ)))
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2
    filter_upwards [eventually_ge_atTop M] with N hN
    have h3 := hI N (trunc M ⁻¹' E) ((meas_trunc M) hE) φ
    have e : (fun ω => trunc N (r ω)) ⁻¹' (trunc M ⁻¹' E) = r ⁻¹' (trunc M ⁻¹' E) := by
      ext ω
      show trunc M (trunc N (r ω)) ∈ E ↔ trunc M (r ω) ∈ E
      rw [trunc_trunc hN]
    rw [e] at h3
    exact h3
  set 𝒮 : Set (Set Rec) := {E | ∃ (M : ℕ) (E' : Set Rec), MeasurableSet E' ∧ E = trunc M ⁻¹' E'}
  have hgen : (inferInstance : MeasurableSpace Rec) = MeasurableSpace.generateFrom 𝒮 := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have ht : ∀ M, @Measurable _ _ (MeasurableSpace.generateFrom 𝒮) _ (trunc M) := fun M E hE =>
        MeasurableSpace.measurableSet_generateFrom ⟨M, E, hE, rfl⟩
      have h2 : @Measurable _ _ (MeasurableSpace.generateFrom 𝒮) _ (id : Rec → Rec) :=
        @meas_of_trunc Rec (MeasurableSpace.generateFrom 𝒮) id ht
      intro E hE; exact h2 hE
    · rintro _ ⟨M, E, hE, rfl⟩; exact (meas_trunc M) hE
  have hpi : IsPiSystem 𝒮 := by
    rintro _ ⟨M, E, hE, rfl⟩ _ ⟨N, E', hE', rfl⟩ -
    refine ⟨max M N, trunc M ⁻¹' E ∩ trunc N ⁻¹' E', ((meas_trunc M) hE).inter ((meas_trunc N) hE'), ?_⟩
    ext x
    show trunc M x ∈ E ∧ trunc N x ∈ E' ↔ trunc M (trunc _ x) ∈ E ∧ trunc N (trunc _ x) ∈ E'
    rw [trunc_trunc (le_max_left M N), trunc_trunc (le_max_right M N)]
  refine MeasurableSpace.induction_on_inter
    (C := fun C _ => ∫ ω in r ⁻¹' C, f ω ∂P = ∫ ω in r ⁻¹' C, g ω ∂P) hgen hpi ?_ ?_ ?_ ?_ C hC
  · simp
  · rintro _ ⟨M, E, hE, rfl⟩; exact h1 M E hE
  · intro E hE h2
    have h3 : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by simpa using h1 0 univ MeasurableSet.univ
    have e1 := integral_add_compl (hr hE) if'
    have e2 := integral_add_compl (hr hE) ig
    show ∫ ω in (r ⁻¹' E)ᶜ, f ω ∂P = ∫ ω in (r ⁻¹' E)ᶜ, g ω ∂P
    rw [h2] at e1
    exact add_left_cancel (e1.trans (h3.trans e2.symm))
  · intro E hd hE h2
    rw [preimage_iUnion]
    have hd' : Pairwise (Function.onFun Disjoint fun i => r ⁻¹' E i) := fun i j hij =>
      (hd hij).preimage r
    rw [integral_iUnion (fun i => hr (hE i)) hd' if'.integrableOn,
      integral_iUnion (fun i => hr (hE i)) hd' ig.integrableOn]
    exact tsum_congr h2

/-- **The piece `Gap2` of the plan P1078.** -/
theorem Gap2_of : CriticalFK.P1078.Gap2 := by
  intro U hU Sel B hSel hB Ω _ P _ h hh r hr hI
  exact ident_lim hU hSel hB hh hr hI

#print axioms Gap2_of

end CriticalFK.P1144
