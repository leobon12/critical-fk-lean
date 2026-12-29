import CriticalFK.P557Small
import CriticalFK.I01StatementsActualFamilies

/-! P1747: general measure theory. A finite list with weights, read through a private pool which is independent of the
fields, gives ONE function of the local fields which bounds a conditional probability, with a small mean. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1747

section List
variable {L Y : Type} [MeasurableSpace L] [MeasurableSpace Y]

/-- The sum of G over the list at l, cut at one. -/
def listSum (C : S14.AtomCatalogue L Y) (G : L → Y → ℝ≥0∞) (l : L) : ℝ≥0∞ :=
  min 1 (∑ k ∈ Finset.range (C.count l), G l (C.value l k))

variable {C : S14.AtomCatalogue L Y} {G : L → Y → ℝ≥0∞}

theorem listSum_measurable (hC : C.IsMeasurable) (hG : Measurable (Function.uncurry G)) : Measurable (listSum C G) :=
  measurable_const.min (P557.measurable_range_sum hC.1 fun k => hG.comp (measurable_id.prodMk (hC.2.1 k)))

variable {V : Type} [MeasurableSpace V] {μ : Measure V} {l : V → L} {y : V → Y}

/-- An integral of the pair is the mean of the weighted sums. -/
theorem list_integral (h : I01.IsAtomLaw μ l y C) (hl : AEMeasurable l μ) (hy : AEMeasurable y μ)
    {G : L × Y → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v, G (l v,y v) ∂μ = ∫⁻ v, ∑ k ∈ Finset.range (C.count (l v)), C.weight (l v) k * G (l v,C.value (l v) k) ∂μ := by
  obtain ⟨hC, -, hA⟩ := h
  let w : ℕ → L → ℝ≥0∞ := fun k l => if k < C.count l then C.weight l k else 0
  have hw : ∀ k, Measurable (w k) := fun k =>
    Measurable.ite (measurableSet_lt measurable_const hC.1) (hC.2.2 k) measurable_const
  have hg : ∀ k, Measurable fun l => (l, C.value l k) := fun k => measurable_id.prodMk (hC.2.1 k)
  have hsum : ∀ (l : L) (f : ℕ → ℝ≥0∞), ∑' k, w k l * f k = ∑ k ∈ Finset.range (C.count l), C.weight l k * f k := by
    intro l f
    rw [tsum_eq_sum (s := Finset.range (C.count l)) fun k hk => by
      simp [w, show ¬ k < C.count l from fun h => hk (Finset.mem_range.2 h)]]
    exact Finset.sum_congr rfl fun k hk => by simp [w, Finset.mem_range.1 hk]
  let m : Measure (L × Y) := Measure.sum fun k => (((μ.map l).withDensity (w k)).map fun l => (l, C.value l k))
  have key : ∀ G : L × Y → ℝ≥0∞, Measurable G → ∫⁻ p, G p ∂m =
      ∫⁻ v, ∑ k ∈ Finset.range (C.count (l v)), C.weight (l v) k * G (l v,C.value (l v) k) ∂μ := by
    intro G hG
    rw [lintegral_sum_measure]
    have h6 : ∀ k, ∫⁻ p, G p ∂(((μ.map l).withDensity (w k)).map fun l => (l, C.value l k)) =
        ∫⁻ v, w k (l v) * G (l v,C.value (l v) k) ∂μ := by
      intro k
      rw [lintegral_map hG (hg k)]
      refine (lintegral_withDensity_eq_lintegral_mul (μ.map l) (hw k) (hG.comp (hg k))).trans ?_
      rw [lintegral_map' ((hw k).mul (hG.comp (hg k))).aemeasurable hl]
      rfl
    simp_rw [h6]
    have h10 : ∀ k, AEMeasurable (fun v => w k (l v) * G (l v,C.value (l v) k)) μ :=
      fun k => ((hw k).mul (hG.comp (hg k))).comp_aemeasurable hl
    rw [← lintegral_tsum h10]
    exact lintegral_congr fun v => hsum (l v) _
  have hm : μ.map (fun v => (l v, y v)) = m := by
    ext A hAm
    rw [Measure.map_apply_of_aemeasurable (hl.prodMk hy) hAm, ← lintegral_indicator_one hAm,
      key _ (measurable_one.indicator hAm)]
    refine (hA A hAm).trans (lintegral_congr fun v => ?_)
    rw [S14.AtomCatalogue.law, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h3 : MeasurableSet {z | (l v, z) ∈ A} := measurable_prodMk_left hAm
    rw [Measure.smul_apply, Measure.dirac_apply' _ h3, smul_eq_mul]
    rfl
  rw [← key G hG, ← hm, lintegral_map' hG.aemeasurable (hl.prodMk hy)]

/-- The value at the actual entry is at most the sum over the list. -/
theorem le_listSum (h : I01.IsAtomLaw μ l y C) (hl : AEMeasurable l μ) (hy : AEMeasurable y μ)
    (hG : Measurable (Function.uncurry G)) (h1 : ∀ l y, G l y ≤ 1) : ∀ᵐ v ∂μ, G (l v) (y v) ≤ listSum C G (l v) := by
  let A : Set (L × Y) := {p | listSum C G p.1 < G p.1 p.2}
  have hA : MeasurableSet A := measurableSet_lt ((listSum_measurable h.1 hG).comp measurable_fst) hG
  have h2 := list_integral h hl hy (measurable_one.indicator hA : Measurable (A.indicator (1 : L × Y → ℝ≥0∞)))
  have h3 : ∀ v, ∑ k ∈ Finset.range (C.count (l v)), C.weight (l v) k * A.indicator (1 : L × Y → ℝ≥0∞) (l v,C.value (l v) k) = 0 :=
    fun v => Finset.sum_eq_zero fun k hk => by
      have : (l v,C.value (l v) k) ∉ A := not_lt.2 (le_min (h1 _ _)
        (Finset.single_le_sum (f := fun k => G (l v) (C.value (l v) k)) (fun _ _ => zero_le) hk))
      rw [indicator_of_notMem this, mul_zero]
  simp only [h3, lintegral_zero] at h2
  have hm : AEMeasurable (fun v => A.indicator (1 : L × Y → ℝ≥0∞) (l v,y v)) μ :=
    (measurable_one.indicator hA).comp_aemeasurable (hl.prodMk hy)
  filter_upwards [(lintegral_eq_zero_iff' hm).1 h2] with v hv
  by_contra hc
  have : (l v,y v) ∈ A := not_le.1 hc
  simp [indicator_of_mem this] at hv

theorem mean_listSum (h : I01.IsAtomLaw μ l y C) (hl : AEMeasurable l μ) (hy : AEMeasurable y μ)
    (hG : Measurable (Function.uncurry G)) (N : ℕ) {δ : ℝ≥0∞} (h0 : 0 < δ) (ht : δ < ∞) :
    ∫⁻ v, listSum C G (l v) ∂μ ≤ μ.map l (C.truncationBad N δ) + δ⁻¹ * ∫⁻ v, G (l v) (y v) ∂μ := by
  have hb := P316.measurableSet_bad C h.1.1 h.1.2.2 N δ
  have e := list_integral h hl hy hG
  simp only [Function.uncurry_apply_pair] at e
  rw [e, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0.ne'),
    ← lintegral_indicator_one hb, lintegral_map' (measurable_one.indicator hb).aemeasurable hl]
  have h9 : AEMeasurable (fun v => ((C.truncationBad N δ).indicator 1 (l v) : ℝ≥0∞)) μ :=
    (measurable_one.indicator hb).comp_aemeasurable hl
  rw [← lintegral_add_left' h9]
  refine lintegral_mono fun v => ?_
  by_cases hv : l v ∈ C.truncationBad N δ
  · rw [indicator_of_mem hv]; exact (min_le_left _ _).trans le_self_add
  · rw [indicator_of_notMem hv, zero_add]
    exact (min_le_right _ _).trans (P316.sum_le C (l v) h0 ht (not_lt.1 fun h => hv (Or.inr h)) _)

end List

section Pool
variable {V F L S Y : Type} [MeasurableSpace V] [MeasurableSpace F] [MeasurableSpace L] [MeasurableSpace S]
  [MeasurableSpace Y]

/-- The mean over the pool of the sum over the list. -/
def poolMean (π : Measure S) (C : S14.AtomCatalogue (L × S) Y) (G : L → Y → ℝ≥0∞) (l : L) : ℝ≥0∞ :=
  ∫⁻ s, listSum C (fun p => G p.1) (l,s) ∂π

variable {π : Measure S} [IsProbabilityMeasure π] {C : S14.AtomCatalogue (L × S) Y} {G : L → Y → ℝ≥0∞}

theorem lift_measurable (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry fun p : L × S => G p.1) :=
  hG.comp (measurable_fst.fst.prodMk measurable_snd)

theorem poolMean_measurable (hC : C.IsMeasurable) (hG : Measurable (Function.uncurry G)) :
    Measurable (poolMean π C G) := (listSum_measurable hC (lift_measurable hG)).lintegral_prod_right'

omit [MeasurableSpace L] [MeasurableSpace Y] in
theorem poolMean_le_one (l : L) : poolMean π C G l ≤ 1 :=
  (lintegral_mono fun _ => min_le_left _ _).trans (by simp)

/-- The kernel value h, a function of the fields which is read from the entry y, is bounded by the function
`poolMean` of the local fields; the mean of this function is small when the mean of h is. -/
theorem pool_bound {μ : Measure V} [IsProbabilityMeasure μ] {f : V → F} (hf : Measurable f) {loc : F → L}
    (hloc : Measurable loc) {κ : Kernel V S} [IsMarkovKernel κ]
    (hind : (μ ⊗ₘ κ).map (fun v => (f v.1,v.2)) = (μ.map f).prod π) {y : V → Y} (hy : Measurable y)
    (hC : I01.IsAtomLaw (μ ⊗ₘ κ) (fun v => (loc (f v.1),v.2)) (fun v => y v.1) C)
    (hG : Measurable (Function.uncurry G)) (h1 : ∀ l y, G l y ≤ 1) {h : F → ℝ≥0∞} (hh : Measurable h)
    (he : ∀ᵐ v ∂μ, h (f v) = G (loc (f v)) (y v)) :
    (∀ᵐ e ∂μ.map f, h e ≤ poolMean π C G (loc e)) ∧
    ∀ (N : ℕ) (δ : ℝ≥0∞), 0 < δ → δ < ∞ → ∫⁻ e, poolMean π C G (loc e) ∂μ.map f ≤
      (μ ⊗ₘ κ).map (fun v => (loc (f v.1),v.2)) (C.truncationBad N δ) + δ⁻¹ * ∫⁻ e, h e ∂μ.map f := by
  have hmf : Measurable fun v : V × S => (f v.1,v.2) := (hf.comp measurable_fst).prodMk measurable_snd
  have hl : Measurable fun v : V × S => (loc (f v.1),v.2) :=
    ((hloc.comp hf).comp measurable_fst).prodMk measurable_snd
  have hy' : Measurable fun v : V × S => y v.1 := hy.comp measurable_fst
  have hS := listSum_measurable hC.1 (lift_measurable (S := S) hG)
  have hq : Measurable fun p : F × S => (loc p.1,p.2) := (hloc.comp measurable_fst).prodMk measurable_snd
  have e1 : ∀ᵐ v ∂μ ⊗ₘ κ, h (f v.1) = G (loc (f v.1)) (y v.1) := by
    have h2 : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
    exact ae_of_ae_map measurable_fst.aemeasurable (by rw [h2]; exact he)
  constructor
  · have h3 : ∀ᵐ p ∂(μ.map f).prod π, h p.1 ≤ listSum C (fun p => G p.1) (loc p.1,p.2) := by
      rw [← hind]
      refine (ae_map_iff hmf.aemeasurable (measurableSet_le (hh.comp measurable_fst) (hS.comp hq))).2 ?_
      filter_upwards [e1, le_listSum hC hl.aemeasurable hy'.aemeasurable (lift_measurable hG) fun l y => h1 _ _]
        with v a b
      exact a.trans_le b
    filter_upwards [Measure.ae_ae_of_ae_prod h3] with e h4
    calc h e = ∫⁻ _, h e ∂π := by simp
      _ ≤ _ := lintegral_mono_ae h4
  · intro N δ h0 ht
    have h5 := mean_listSum hC hl.aemeasurable hy'.aemeasurable (lift_measurable hG) N h0 ht
    have h6 : ∫⁻ e, poolMean π C G (loc e) ∂μ.map f =
        ∫⁻ v, listSum C (fun p => G p.1) (loc (f v.1),v.2) ∂μ ⊗ₘ κ := by
      have a1 := lintegral_map (μ := μ ⊗ₘ κ) (hS.comp hq) hmf
      rw [hind, lintegral_prod _ (hS.comp hq).aemeasurable] at a1
      exact a1
    have h7 : ∫⁻ e, h e ∂μ.map f = ∫⁻ v, G (loc (f v.1)) (y v.1) ∂μ ⊗ₘ κ := by
      rw [← lintegral_congr_ae e1, lintegral_map hh hf]
      have h2 : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
      have a1 := lintegral_map (μ := μ ⊗ₘ κ) (hh.comp hf) measurable_fst
      rw [h2] at a1
      exact a1
    rw [h6, h7]
    exact h5

end Pool

section Section
variable {A E L Y : Type} [MeasurableSpace A] [MeasurableSpace E] [MeasurableSpace L] [MeasurableSpace Y]

theorem section_measurable (k : Kernel E Y) [IsSFiniteKernel k] {g : E → L} (hg : Measurable g) {D : Set (L × Y)}
    (hD : MeasurableSet D) : Measurable fun e => k e {p | (g e,p) ∈ D} :=
  Kernel.measurable_kernel_prodMk_left (κ := k) (((hg.comp measurable_fst).prodMk measurable_snd) hD)

/-- A probability of fields and output is an integral of the conditional law. -/
theorem prob_section [StandardBorelSpace Y] [Nonempty Y] {P : Measure A} [IsFiniteMeasure P] {f : A → E} (hf : Measurable f)
    {X : A → Y} (hX : Measurable X) {g : E → L} (hg : Measurable g) {D : Set (L × Y)} (hD : MeasurableSet D) {B : Set E}
    (hB : MeasurableSet B) :
    P (f ⁻¹' B ∩ {a | (g (f a),X a) ∈ D}) = ∫⁻ e in B, condDistrib X f P e {p | (g e,p) ∈ D} ∂P.map f := by
  have hs : MeasurableSet {q : E × Y | (g q.1,q.2) ∈ D} := ((hg.comp measurable_fst).prodMk measurable_snd) hD
  have hs' : MeasurableSet {q : E × Y | q.1 ∈ B ∧ (g q.1,q.2) ∈ D} := (measurable_fst hB).inter hs
  have h1 := congrArg (fun m => m {q : E × Y | q.1 ∈ B ∧ (g q.1,q.2) ∈ D})
    (compProd_map_condDistrib hf.aemeasurable hX.aemeasurable (μ := P))
  rw [Measure.map_apply (hf.prodMk hX) hs', Measure.compProd_apply hs'] at h1
  refine Eq.trans h1.symm ?_
  rw [← lintegral_indicator hB]
  refine lintegral_congr fun e => ?_
  by_cases he : e ∈ B <;> simp [he, preimage]

end Section
end CriticalFK.P1747
