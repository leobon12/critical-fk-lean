import CriticalFK.P211Step

/-! P211: the free-field identity passes from the past to the next past. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- Two integrands which agree on a generating family of events agree on all events. -/
theorem pi_int {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (hm : m ≤ mΩ) {P : Measure Ω}
    {F G : Ω → ℂ} (hF : Integrable F P) (hG : Integrable G P) {C : Set (Set Ω)}
    (hC : m = MeasurableSpace.generateFrom C) (hp : IsPiSystem C) (hu : univ ∈ C)
    (h : ∀ s ∈ C, ∫ ω in s, F ω ∂P = ∫ ω in s, G ω ∂P) :
    ∀ s, MeasurableSet[m] s → ∫ ω in s, F ω ∂P = ∫ ω in s, G ω ∂P := by
  have h1 : ∫ ω, F ω ∂P = ∫ ω, G ω ∂P := by simpa using h univ hu
  refine MeasurableSpace.induction_on_inter hC hp (by simp) h ?_ ?_
  · intro s hs e
    have a := integral_add_compl (hm _ hs) hF
    have b := integral_add_compl (hm _ hs) hG
    rw [← a, ← b, e] at h1
    exact add_left_cancel h1
  · intro f hd hf e
    rw [integral_iUnion (fun i => hm _ (hf i)) hd hF.integrableOn, integral_iUnion (fun i => hm _ (hf i)) hd hG.integrableOn]
    exact tsum_congr e

/-- Integrals over a past event, through the conditional kernel. -/
theorem tower {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (h𝒢 : 𝒢 ≤ mΩ) {E T Z : Set Ω} (hE : MeasurableSet[𝒢] E) (hT : MeasurableSet T)
    (hZ : MeasurableSet Z) {u : Ω → ℂ} (hu : Integrable u P) :
    ∫ ω in E ∩ T, Z.indicator u ω ∂P = ∫ ω₀ in E, ∫ ω in T ∩ Z, u ω ∂condExpKernel P 𝒢 ω₀ ∂P := by
  have hi : Integrable (T.indicator (Z.indicator u)) P := (hu.indicator hZ).indicator hT
  rw [← setIntegral_indicator hT, ← setIntegral_condExp h𝒢 hi hE]
  refine setIntegral_congr_ae (h𝒢 _ hE) ?_
  filter_upwards [condExp_ae_eq_integral_condExpKernel (μ := P) h𝒢 hi] with ω₀ h _
  rw [h, indicator_indicator, integral_indicator (hT.inter hZ)]

variable {U : Window} {ι ι' Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} {alive : ι → Set Ω} {D : ι → Ω → Window} {μ : ι → Ω → ℝ} {X : Ω → Fld U}
  {A : ι → Ω → Layer} {α β : ℝ}

omit mΩ in
theorem inter_enlarge (A : ι → Ω → Layer) (S S₁ : Finset ι) (B : ι → Set Layer) :
    (⋂ i ∈ S, A i ⁻¹' B i) = ⋂ i ∈ S ∪ S₁, A i ⁻¹' (if i ∈ S then B i else univ) := by
  ext ω
  simp only [mem_iInter, mem_preimage]
  constructor
  · intro h i _
    split_ifs with hi; exacts [h i hi, mem_univ _]
  · intro h i hi
    have := h i (Finset.mem_union_left _ hi)
    rwa [ite_eq_left hi] at this

theorem meas_cell {Ω : Type} [MeasurableSpace Ω] {D : Ω → Window} {A : Ω → Layer} (h1 : Measurable D)
    (h2 : Measurable A) (n : ℕ) : Measurable fun ω => cell (D ω) (A ω) n := by
  have h := h1.prodMk h2
  have h3 := P202.measurable_cell n
  generalize hg : (fun p : Window × Layer => cell p.1 p.2 n) = g at h3
  have e : (fun ω => cell (D ω) (A ω) n) = g ∘ fun ω => (D ω, A ω) := by rw [← hg]; rfl
  rw [e]
  exact h3.comp h

/-- The two sides of the identity on the cells. -/
def lhsF (X : Ω → Fld U) {m : ℕ} (φ : Fin m → Test U) (ω : Ω) : ℂ := cis (∑ k, X ω (φ k))

def rhsF (D : ι → Ω → Window) (A : ι → Ω → Layer) {m : ℕ} (p : Fin m → ι) (n : Fin m → ℕ) (φ : Fin m → Test U)
    (ω : Ω) : ℂ := charGaussian (∑ k, (A (p k) ω).label (n k) * mass (φ k))
  (∑ k, greenCov (points (cell (D (p k) ω) (A (p k) ω) (n k))) (φ k) (φ k))

def cellEv (alive : ι → Set Ω) (D : ι → Ω → Window) (A : ι → Ω → Layer) {m : ℕ} (p : Fin m → ι) (n : Fin m → ℕ)
    (φ : Fin m → Test U) : Set Ω :=
  {ω | ∀ k, ω ∈ alive (p k) ∧ tsupport (φ k) ⊆ points (cell (D (p k) ω) (A (p k) ω) (n k))}

theorem meas_cell_of (H : Past U 𝒢 alive D μ) (hA : Rec X alive D μ α β A) (i : ι) (n : ℕ) :
    Measurable fun ω => cell (D i ω) (A i ω) n := by
  exact meas_cell (fun B hB => H.le _ (H.mD i hB)) (hA.meas i) n

theorem meas_cellEv (H : Past U 𝒢 alive D μ) (hA : Rec X alive D μ α β A) {m : ℕ} (p : Fin m → ι)
    (n : Fin m → ℕ) (φ : Fin m → Test U) : MeasurableSet (cellEv alive D A p n φ) := by
  have e : cellEv alive D A p n φ = ⋂ k, alive (p k) ∩ (fun ω => cell (D (p k) ω) (A (p k) ω) (n k)) ⁻¹'
      {V : Window | tsupport (φ k) ⊆ points V} := by
    ext ω; simp only [cellEv, mem_iInter]; rfl
  rw [e]
  exact MeasurableSet.iInter fun k => (H.le _ (H.malive _)).inter
    (meas_cell_of H hA _ _ (meas_sub_window (φ k).hasCompactSupport.isCompact))

theorem int_lhs [IsProbabilityMeasure P] (hX : Measurable X) {m : ℕ} (φ : Fin m → Test U) :
    Integrable (lhsF X φ) P :=
  Integrable.of_bound (meas_cis.comp
    (Finset.measurable_sum _ fun k _ => (measurable_distOn_apply (φ k)).comp hX)).aestronglyMeasurable 1
    (ae_of_all _ fun _ => (Lib.N22_1Fin.norm_cis _).le)

theorem int_charG [IsProbabilityMeasure P] (hU : ZBAdmissible U) {m : ℕ} {C : Fin m → Ω → Window}
    (hC : ∀ k, Measurable (C k)) (hCU : ∀ k ω, C k ω ≤ U) {l : Fin m → Ω → ℝ} (hl : ∀ k, Measurable (l k))
    (φ : Fin m → Test U) : Integrable (fun ω => charGaussian (∑ k, l k ω * mass (φ k))
      (∑ k, greenCov (points (C k ω)) (φ k) (φ k))) P := by
  have hc : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
    exact this.measurable
  have ha : Measurable fun ω => ∑ k, l k ω * mass (φ k) := Finset.measurable_sum _ fun k _ => (hl k).mul_const _
  have hb : AEMeasurable (fun ω => ∑ k, greenCov (points (C k ω)) (φ k) (φ k)) P :=
    Finset.aemeasurable_fun_sum _ fun k _ => (Lib.N25_1.aemeasurable_greenCov_window
      ((ae_map_iff (hC k).aemeasurable (Lib.N25_1.measurableSet_le_window U)).2 (ae_of_all _ (hCU k)))
      (φ k)).comp_measurable (hC k)
  exact Integrable.of_bound (hc.comp_aemeasurable (ha.aemeasurable.prodMk hb)).aestronglyMeasurable 1
    (ae_of_all _ fun ω => norm_charG_le _
      (Finset.sum_nonneg fun k _ => Lib.N26_1Fin.greenCov_nonneg hU (hCU _ _) _))

theorem int_rhs [IsProbabilityMeasure P] (hU : ZBAdmissible U) (H : Past U 𝒢 alive D μ)
    (hA : Rec X alive D μ α β A) {m : ℕ} (p : Fin m → ι) (n : Fin m → ℕ) (φ : Fin m → Test U) :
    Integrable (rhsF D A p n φ) P := by
  obtain ⟨C, hC⟩ : ∃ C : Fin m → Ω → Window, ∀ k, (fun ω => cell (D (p k) ω) (A (p k) ω) (n k)) = C k :=
    ⟨_, fun _ => rfl⟩
  have h1 : ∀ k, Measurable (C k) := fun k => hC k ▸ meas_cell_of H hA (p k) (n k)
  have h2 : ∀ k ω, C k ω ≤ U := fun k ω => by
    rw [← hC k]; exact (P202.cell_le' _ _ _).trans (H.sub _ _)
  have h3 : ∀ k, Measurable fun ω => (A (p k) ω).label (n k) := fun k =>
    (P202.measurable_label_apply (n k)).comp (hA.meas (p k))
  have h4 := int_charG (P := P) hU h1 h2 h3 φ
  have e : rhsF D A p n φ = fun ω => charGaussian (∑ k, (A (p k) ω).label (n k) * mass (φ k))
      (∑ k, greenCov (points (C k ω)) (φ k) (φ k)) := by
    funext ω
    simp only [rhsF, ← hC]
  rw [e]; exact h4

theorem next_key [Countable ι] [StandardBorelSpace Ω] [IsProbabilityMeasure P] (hX : Measurable X)
    (hU : ZBAdmissible U) (H : Past U 𝒢 alive D μ) (hF : FreshId P 𝒢 X alive D μ) (hA : Rec X alive D μ α β A)
    (ht : ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i → TwoValuedMap (D i ω) (μ i ω) α β (twoValued (D i ω) (μ i ω) α β))
    {m : ℕ} (p : Fin m → ι) (n : Fin m → ℕ) (hpn : Function.Injective fun k => (p k, n k)) (φ : Fin m → Test U) :
    ∀ s, MeasurableSet[nextPast 𝒢 A] s →
      ∫ ω in s, (cellEv alive D A p n φ).indicator (lhsF X φ) ω ∂P =
        ∫ ω in s, (cellEv alive D A p n φ).indicator (rhsF D A p n φ) ω ∂P := by
  have hZ := meas_cellEv H hA p n φ
  have hfi : Integrable (lhsF X φ) P := int_lhs hX φ
  have hgi : Integrable (rhsF D A p n φ) P := int_rhs hU H hA p n φ
  refine pi_int (nextPast_le H.le hA.meas) (hfi.indicator hZ) (hgi.indicator hZ) (cyl_gen A) (cyl_pi A)
    ⟨univ, MeasurableSet.univ, ∅, fun _ => univ, fun _ => MeasurableSet.univ, by simp⟩ ?_
  rintro _ ⟨E, hE, S, B, hB, rfl⟩
  rw [inter_enlarge A S (Finset.univ.image p) B]
  have hB' : ∀ i, MeasurableSet (if i ∈ S then B i else univ) := fun i => by
    split_ifs; exacts [hB i, MeasurableSet.univ]
  have hT : MeasurableSet (⋂ i ∈ S ∪ Finset.univ.image p, A i ⁻¹' (if i ∈ S then B i else univ)) :=
    Finset.measurableSet_biInter _ fun i _ => hA.meas i (hB' i)
  rw [tower H.le hE hT hZ hfi, tower H.le hE hT hZ hgi]
  refine setIntegral_congr_ae (H.le _ hE) ?_
  filter_upwards [frozen (P := P) H, fresh_kernel hU hX H hF, ht] with ω₀ h1 h2 h3 _
  exact kernel_id hX hU H hA h1 h2 h3 p n hpn φ (S ∪ Finset.univ.image p)
    (fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) hB'

/-- **One step of the revealing.** -/
theorem fresh_next [Countable ι] [StandardBorelSpace Ω] [IsProbabilityMeasure P] (hX : Measurable X)
    (hU : ZBAdmissible U) (H : Past U 𝒢 alive D μ) (hF : FreshId P 𝒢 X alive D μ) (hA : Rec X alive D μ α β A)
    (ht : ∀ᵐ ω ∂P, ∀ i, ω ∈ alive i → TwoValuedMap (D i ω) (μ i ω) α β (twoValued (D i ω) (μ i ω) α β))
    {alive' : ι' → Set Ω} {D' : ι' → Ω → Window} {μ' : ι' → Ω → ℝ} (par : ι' → ι) (num : ι' → ℕ)
    (hinj : Function.Injective fun a => (par a, num a))
    (h' : ∀ a, ∀ ω ∈ alive' a, ω ∈ alive (par a) ∧ D' a ω = cell (D (par a) ω) (A (par a) ω) (num a) ∧
      μ' a ω = (A (par a) ω).label (num a)) :
    FreshId P (nextPast 𝒢 A) X alive' D' μ' := by
  intro m a ha E hE φ hφ
  have h := next_key hX hU H hF hA ht (fun k => par (a k)) (fun k => num (a k)) (hinj.comp ha) φ E hE
  have hZ := meas_cellEv H hA (fun k => par (a k)) (fun k => num (a k)) φ
  have hEZ : E ⊆ cellEv alive D A (fun k => par (a k)) (fun k => num (a k)) φ := fun ω hω k => by
    obtain ⟨h1, h2, -⟩ := h' (a k) ω (hφ ω hω k).1
    exact ⟨h1, h2 ▸ (hφ ω hω k).2⟩
  rw [setIntegral_indicator hZ, setIntegral_indicator hZ, inter_eq_self_of_subset_left hEZ] at h
  refine h.trans (setIntegral_congr_fun (nextPast_le H.le hA.meas _ hE) fun ω hω => ?_)
  show charGaussian _ _ = charGaussian _ _
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [(h' (a k) ω (hφ ω hω k).1).2.2]
  · exact Finset.sum_congr rfl fun k _ => by rw [(h' (a k) ω (hφ ω hω k).1).2.1]

end CriticalFK.P211
