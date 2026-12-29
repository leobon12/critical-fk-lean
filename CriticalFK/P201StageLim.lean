import CriticalFK.P201Stage

/-! P201: letting the number of filled cells tend to infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open IGBlueprint.Lib.N27_1Fin (cis_cont norm_cis_one)
open scoped Classical

namespace CriticalFK.P201

variable {U : Window} {Sel : Set ℝ} {B : ℝ}

/-- The points of `W` in cells with names in `I`. -/
def part (W : Window) (I : Set ℕ) : Window :=
  ⟨{z | z ∈ W ∧ ix W z ∈ I}, by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    filter_upwards [(cel W (ix W z)).isOpen.mem_nhds (mem_cel_ix hz.1)] with w hw
    obtain ⟨h4, h5, -⟩ := mem_cel.1 hw
    exact ⟨h4, by rw [h5]; exact hz.2⟩⟩

theorem mem_part {W : Window} {I : Set ℕ} {z : ℂ} : z ∈ part W I ↔ z ∈ W ∧ ix W z ∈ I := Iff.rfl

/-- Forget the layers with names from `N` on. -/
def trunc (N : ℕ) (x : Rec) : Rec := (x.1, fun n => if n < N then x.2 n else emptyLayer)

theorem meas_trunc (N : ℕ) : Measurable (trunc N) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun n => ?_)
  by_cases h : n < N
  · simp only [h, ite_true]; exact (measurable_pi_apply n).comp measurable_snd
  · simp only [h, ite_false]; exact measurable_const

theorem trunc_trunc {M N : ℕ} (h : M ≤ N) (x : Rec) : trunc M (trunc N x) = trunc M x := by
  refine Prod.ext rfl (funext fun n => ?_)
  show (if n < M then (if n < N then x.2 n else emptyLayer) else emptyLayer) = _
  by_cases h1 : n < M
  · simp [trunc, h1, h1.trans_le h]
  · simp [trunc, h1]

theorem SM_trunc {x : Rec} {N : ℕ} {z : ℂ} (h : ix (off U x.1) z < N) :
    SM U Sel B (· < N) (trunc N x) z = SM U Sel B (fun _ => True) x z := by
  unfold SM trunc Act
  simp only [h, ite_true, true_and]

theorem SW_trunc (x : Rec) (N : ℕ) : (SW U Sel (· < N) (trunc N x) : Set ℂ) =
    ((SW U Sel (fun _ => True) x ⊓ part (off U x.1) (Iio N) : Window) : Set ℂ) ∪
      part (off U x.1) (Ici N) := by
  ext z
  show z ∈ SW U Sel (· < N) (trunc N x) ↔ (z ∈ SW U Sel (fun _ => True) x ∧
    z ∈ part (off U x.1) (Iio N)) ∨ z ∈ part (off U x.1) (Ici N)
  rw [mem_SW, mem_SW, mem_part, mem_part]
  unfold trunc Act
  by_cases h : ix (off U x.1) z < N
  · have h' : ¬ N ≤ ix (off U x.1) z := not_le.2 h
    simp only [h, ite_true, true_and, mem_Iio, mem_Ici, h', and_false, or_false, and_true]
    tauto
  · have h' : N ≤ ix (off U x.1) z := not_lt.1 h
    simp only [h, false_and, false_imp_iff, and_true, mem_Iio, and_false, false_or, mem_Ici, h']

theorem mean_lim (hSel : MeasurableSet Sel) (hB : 0 ≤ B) (hU : Bornology.IsBounded (points U))
    (x : Rec) (φ : Test U) :
    Tendsto (fun N => ∫ z, SM U Sel B (· < N) (trunc N x) z * φ z) atTop
      (𝓝 (∫ z, SM U Sel B (fun _ => True) x z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => B * |φ z|)
    (fun N => (((presc_stage hU hSel hB).mz _).mul φ.continuous.measurable).aestronglyMeasurable)
    ((test_int φ).abs.const_mul _) (fun N => ae_of_all _ fun z => ?_) (ae_of_all _ fun z => ?_)
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (SM_abs hB _ _) (abs_nonneg _)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (ix (off U x.1) z)] with N hN
    rw [SM_trunc hN]

theorem gv_lim (hU : Bornology.IsBounded (points U)) (x : Rec) (φ : Test U) :
    Tendsto (fun N => gv (SW U Sel (· < N) (trunc N x) : Set ℂ) φ) atTop
      (𝓝 (gv (SW U Sel (fun _ => True) x : Set ℂ) φ)) := by
  set W := off U x.1
  set S := SW U Sel (fun _ => True) x
  have hWU : W ≤ U := off_le _ _
  have hSU : S ≤ U := (SW_le x).trans hWU
  have hpU : ∀ I, part W I ≤ U := fun I z hz => hWU hz.1
  have hd : ∀ N : ℕ, Disjoint (part W (Iio N) : Set ℂ) (part W (Ici N)) := fun N => by
    rw [disjoint_left]; intro z h1 h2; exact absurd (show ix W z < N from h1.2) (not_lt.2 h2.2)
  have h1 := gv_iSup hU (W := fun N : ℕ => S ⊓ part W (Iio N))
    (fun i j hij z hz => ⟨hz.1, hz.2.1, lt_of_lt_of_le hz.2.2 hij⟩) (fun N => inf_le_left.trans hSU) φ
  have e1 : ⋃ N : ℕ, ((S ⊓ part W (Iio N) : Window) : Set ℂ) = S := by
    ext z
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨N, hN⟩ := mem_iUnion.1 h; exact hN.1
    · exact mem_iUnion.2 ⟨ix W z + 1, h, SW_le x h, Nat.lt_succ_self _⟩
  have h2 := gv_iSup hU (W := fun N : ℕ => part W (Iio N))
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

theorem meas_of_trunc {X : Type} [MeasurableSpace X] {f : X → Rec}
    (h : ∀ M, Measurable fun x => trunc M (f x)) : Measurable f := by
  have h0 := measurable_fst.comp (h 0)
  have h1 : Measurable fun x => (f x).1 := h0
  have h2 : Measurable fun x => (f x).2 := by
    refine measurable_pi_iff.2 fun n => ?_
    have h4 := (measurable_pi_apply n).comp (measurable_snd.comp (h (n + 1)))
    have h3 : Measurable fun x => (trunc (n + 1) (f x)).2 n := h4
    refine meas_eq h3 fun x => ?_
    simp [trunc]
  exact h1.prodMk h2

/-- **The identity in the limit.** -/
theorem ident_lim (hU : Bornology.IsBounded (points U)) (hSel : MeasurableSet Sel) (hB : 0 ≤ B)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → Fld U}
    (hh : Measurable h) {r : Ω → Rec} (hr : Measurable r)
    (hI : ∀ N, Ident P h (fun ω => trunc N (r ω)) (SM U Sel B (· < N)) (SW U Sel (· < N))) :
    Ident P h r (SM U Sel B fun _ => True) (SW U Sel fun _ => True) := by
  intro C hC φ
  have hP := presc_stage (p := fun _ => True) hU hSel hB
  have hPN : ∀ N : ℕ, Presc U B (SM U Sel B (· < N)) (SW U Sel (· < N)) := fun N => presc_stage hU hSel hB
  set f : Ω → ℂ := fun ω => cis (h ω φ)
  set g : Ω → ℂ := fun ω => charGaussian (∫ z, SM U Sel B (fun _ => True) (r ω) z * φ z)
    (gv (SW U Sel (fun _ => True) (r ω) : Set ℂ) φ)
  have if' : Integrable f P := Integrable.of_bound
    (cis_cont.measurable.comp ((meas_ev φ).comp hh)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (norm_cis_one _).le)
  have ig : Integrable g P := Integrable.of_bound ((hP.meas φ).comp hr).aestronglyMeasurable 1
    (ae_of_all _ fun _ => hP.nrm hU φ _)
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
        (integrable_const _) (fun N => ae_of_all _ fun ω => (hPN N).nrm hU φ _)
        (ae_of_all _ fun ω => (charG_cont.tendsto _).comp
          ((mean_lim hSel hB hU (r ω) φ).prodMk_nhds (gv_lim hU (r ω) φ)))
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

end CriticalFK.P201
