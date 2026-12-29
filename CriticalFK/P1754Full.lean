import CriticalFK.P1754Null

/-! P1754: the set of scales off finitely many hyperplanes is full. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

variable (c : FiniteChartCode)

/-- A functional as one linear map on the rows. -/
def reading (A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)) (w : Fin c.firsts → ℝ) :
    (Fin (rowCount c) → ℝ) →ₗ[ℝ] ℝ := ∑ k, w k • (LinearMap.proj k).comp A

theorem reading_apply (A) (w) (v) : reading c A w v = ∑ k, w k * A v k := by
  simp [reading, LinearMap.sum_apply]

theorem form_key (A) (w) (P : ℝ) (k : RawChartKey c) :
    form c A w (keyScales c P k) = P⁻¹ * reading c A w (ic (rowMap c k.2.2.1)) := by
  rw [form, head_key, rows_exact, ← reading_apply, map_smul, smul_eq_mul]

theorem reading_ne {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)} {A} (hF : IsFibre c L A)
    {w : Fin c.firsts → ℝ} (hw : w ≠ 0) (hL : ∀ t, ∑ k, w k * L t k = 0) :
    ∃ z ∈ LinearMap.range (rowMap c), reading c A w (ic z) ≠ 0 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw
  let Y : Fin c.firsts → ℤ := fun i => if i = k then 1 else 0
  refine ⟨rowMap c Y, ⟨Y, rfl⟩, ?_⟩
  obtain ⟨t, ht⟩ := hF.rel Y
  have h1 : ∑ i, w i * ic Y i = w k := by simp [ic, Y]
  rw [ht] at h1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hL t, add_zero] at h1
  rw [reading_apply, h1]
  exact hk

/-- The reference gives small mass to a thin slab about the hyperplane. -/
theorem form_small (hc : c.Separable) {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)} {A}
    (hF : IsFibre c L A) {w : Fin c.firsts → ℝ} (hw : w ≠ 0) (hL : ∀ t, ∑ k, w k * L t k = 0)
    (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ᶠ j in atTop, completedReferenceLaw c (P j)
      {k | |form c A w (keyScales c (P j) k)| < η} ≤ ENNReal.ofReal ε := by
  set ε' := ε / 5 with hε'
  have h5 : 0 < ε' := by positivity
  obtain ⟨B, P₁, hrows⟩ := P1406.rows_tight c hc ε' h5
  have hN : 0 ≤ P1431.sweepTotal c := Finset.sum_nonneg fun _ _ => by positivity
  let δ := ε' / (P1431.sweepTotal c * (2 * Real.exp 1) + 1)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK, hgap⟩ := P1406.Gap5_of c hc P (fun j => by linarith [hP1 j]) hP ε' h5
  let l := reading c A w
  let D := |B| + baseConst c
  have hD : 0 ≤ D := add_nonneg (abs_nonneg _) (baseConst_nonneg c)
  obtain ⟨M, P₂, hM, hslab⟩ := slab_mass c hc l (reading_ne c hF hw hL) δ D hδ hD
  let f : (Free c → ℤ) →+ ℝ :=
    l.toAddMonoidHom.comp ((icL _).toAddMonoidHom.comp (freeMap c).toAddMonoidHom)
  let F := ∑ j, |f (Pi.single j 1)|
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η := ε' / (4 * (M + 1))
  have hη : 0 < η := by positivity
  refine ⟨η, hη, ?_⟩
  have hdisc := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c 1 one_pos).comp hP))
    (ENNReal.ofReal ε') (ENNReal.ofReal_pos.2 h5)
  have hsq : ∀ᶠ j in atTop, F * K / η ≤ Real.sqrt (P j) :=
    (Real.tendsto_sqrt_atTop.comp hP).eventually_ge_atTop _
  filter_upwards [hgap, hdisc, hsq, hP.eventually_ge_atTop P₁, hP.eventually_ge_atTop P₂,
    hP.eventually_ge_atTop (2 * (M + 1) / ε')] with j g1 g2 g3 g4 g5 g6
  have hp1 := hP1 j
  set p := P j
  have hp0 : 0 < p := by linarith
  set μ := completedReferenceLaw c p
  let E₁ : Set (RawChartKey c) := {k | ∃ i, K < |(P1299.keyPair c p k).2 i| ∨
    |P1299.chunkScale c (P1299.keyPair c p k).1 i| < K⁻¹ ∨
      K < |P1299.chunkScale c (P1299.keyPair c p k).1 i|}
  let S₂ : Set (BlockAtoms c) := {a | 1 ≤ discrepancySize c p a}
  let S₃ : Set (BlockAtoms c) := {a | ∃ b i, B < |rowsOf c p a b i|}
  let S₄ : Set (BlockAtoms c) := (P1431.longBlocks c δ p)ᶜ
  let S₅ : Set (BlockAtoms c) := {a | a ∈ P1431.longBlocks c δ p ∧ a ∈ supported c ∧
    (∀ i, |(base c a i : ℝ)| ≤ D * p) ∧ |l (ic (base c a))| ≤ (2 * η) * p}
  have m₂ : μ {k | k.1 ∈ S₂} ≤ ENNReal.ofReal ε' := by rw [reference_fst c hc hp1]; exact g2
  have m₃ : μ {k | k.1 ∈ S₃} ≤ ENNReal.ofReal ε' := by
    rw [reference_fst c hc hp1]; exact hrows p g4 hp1
  have m₄ : μ {k | k.1 ∈ S₄} ≤ ENNReal.ofReal ε' := by
    rw [reference_fst c hc hp1]
    refine (P1431.short_blocks c p hp1 δ hδ).trans (ENNReal.ofReal_le_ofReal ?_)
    have : δ * (P1431.sweepTotal c * (2 * Real.exp 1) + 1) = ε' :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  have m₅ : μ {k | k.1 ∈ S₅} ≤ ENNReal.ofReal ε' := by
    rw [reference_fst c hc hp1]
    refine (hslab p g5 hp1 (2 * η) (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e1 : (M + 1) * (2 * η) = ε' / 2 := by simp only [η]; field_simp; ring
    have e2 : (M + 1) * (1 / p) ≤ ε' / 2 := by
      rw [div_le_iff₀ h5] at g6
      rw [mul_one_div, div_le_iff₀ hp0]; linarith
    calc _ ≤ (M + 1) * (2 * η + 1 / p) := by gcongr; linarith
      _ ≤ ε' := by rw [mul_add, e1]; linarith
  have hae : ∀ᵐ k ∂μ, k.1 ∈ supported c ∧ nuisanceMass c p k.1 k.2 ≠ 0 := by
    rw [ae_iff]
    refine (measure_null_iff_singleton (Set.to_countable _)).2 fun k hk => ?_
    by_contra h
    exact hk (key_facts c hc p hp1 k h)
  have hsub : ∀ᵐ k ∂μ, k ∈ {k | |form c A w (keyScales c p k)| < η} →
      k ∈ E₁ ∪ ({k | k.1 ∈ S₂} ∪ ({k | k.1 ∈ S₃} ∪ ({k | k.1 ∈ S₄} ∪ {k | k.1 ∈ S₅}))) := by
    filter_upwards [hae] with k hk hform
    by_contra hn
    simp only [mem_union, not_or, mem_ofPred_eq, E₁, S₂, S₃, S₄, mem_compl_iff, not_not, not_exists,
      not_lt, not_le] at hn hform
    obtain ⟨n1, n2, n3, n4, n5⟩ := hn
    refine n5 ⟨n4, hk.1, fun i => ?_, ?_⟩
    · exact base_bound c hp1 k.1 (fun b i => (n3 b i).trans (le_abs_self B)) n2.le i
    · let e : Free c → ℤ := fun j => k.2.1 j.1
      have hb : rowMap c k.2.2.1 + freeMap c e = base c k.1 :=
        (fibre_iff c k.1 e _).1 (by rw [← mass_extend hk.2]; exact mass_fibre hk.2)
      have hS := Real.sqrt_pos.2 hp0
      have h1 : |f e| ≤ F * (K * Real.sqrt p) := reading_bound f e _ fun j => by
        have h2 := (n1 j).1
        rwa [pair_second, abs_div, abs_of_pos hS, div_le_iff₀ hS] at h2
      have h3 : F * (K * Real.sqrt p) ≤ η * p := by
        rw [div_le_iff₀ hη] at g3
        calc _ = F * K * Real.sqrt p := by ring
          _ ≤ Real.sqrt p * η * Real.sqrt p := by gcongr
          _ = η * (Real.sqrt p * Real.sqrt p) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hp0.le]
      have h4 : |l (ic (rowMap c k.2.2.1))| ≤ η * p := by
        rw [form_key, abs_mul, abs_of_pos (inv_pos.2 hp0), inv_mul_lt_iff₀ hp0] at hform
        rw [mul_comm]; exact hform.le
      rw [← hb, ic_add, map_add]
      calc _ ≤ |l (ic (rowMap c k.2.2.1))| + |f e| := abs_add_le _ _
        _ ≤ η * p + η * p := add_le_add h4 (h1.trans h3)
        _ = _ := by ring
  calc _ ≤ _ := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal ε' + (ENNReal.ofReal ε' + (ENNReal.ofReal ε' +
        (ENNReal.ofReal ε' + ENNReal.ofReal ε'))) :=
      (measure_union_le _ _).trans (add_le_add g1 ((measure_union_le _ _).trans (add_le_add m₂
        ((measure_union_le _ _).trans (add_le_add m₃ ((measure_union_le _ _).trans
          (add_le_add m₄ m₅)))))))
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add h5.le h5.le, ← ENNReal.ofReal_add h5.le (by positivity),
        ← ENNReal.ofReal_add h5.le (by positivity), ← ENNReal.ofReal_add h5.le (by positivity)]
      congr 1; simp only [hε']; ring

/-- Scales off the hyperplanes. -/
def off (A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)) (W : Finset (Fin c.firsts → ℝ)) :
    Set ChartScales := {s | ∀ w ∈ W, form c A w s ≠ 0}

theorem off_open (A) (W) : IsOpen (off c A W) := by
  have : off c A W = ⋂ w ∈ W, {s | form c A w s ≠ 0} := by ext s; simp [off]
  rw [this]
  exact W.finite_toSet.isOpen_biInter fun w _ => isOpen_ne_fun (form_continuous c A w) continuous_const

theorem off_full (hc : c.Separable) {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)} {A}
    (hF : IsFibre c L A) (W : Finset (Fin c.firsts → ℝ))
    (hW : ∀ w ∈ W, w ≠ 0 ∧ ∀ t, ∑ k, w k * L t k = 0)
    (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) :
    P1402.Full c P (off c A W) := by
  refine ⟨off_open c A W, fun R₀ hR => ?_⟩
  have hp := fun j => P1402.reference_probability c (P j)
  have hm : ∀ j, Measurable (keyScales c (P j)) := fun j => measurable_of_countable _
  have hprob : ∀ j, IsProbabilityMeasure ((completedReferenceLaw c (P j)).map (keyScales c (P j))) :=
    fun j => (Measure.isProbabilityMeasure_map_iff (hm j).aemeasurable).2 (hp j)
  have hR0 : IsProbabilityMeasure R₀ := by
    have := hR.2.1
    have h1 := hR.2.2 (BoundedContinuousFunction.const _ 1)
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
      probReal_univ] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    exact ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top R₀ univ)]; change ENNReal.ofReal (R₀.real univ) = 1; rw [h2, ENNReal.ofReal_one]⟩
  have hsub : (off c A W)ᶜ ⊆ ⋃ w ∈ W, {s | form c A w s = 0} := by
    intro s hs
    simp only [off, mem_compl_iff, mem_ofPred_eq, not_forall, not_not] at hs
    obtain ⟨w, h1, h2⟩ := hs
    exact mem_iUnion₂.2 ⟨w, h1, h2⟩
  refine measure_mono_null hsub ((measure_biUnion_null_iff W.countable_toSet).2 fun w hw => ?_)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨η, hη, h1⟩ := form_small c hc hF (hW w hw).1 (hW w hw).2 P hP1 hP ε hε
  have hop : IsOpen {s | |form c A w s| < η} :=
    isOpen_lt (form_continuous c A w).abs continuous_const
  refine (measure_mono fun s hs => ?_).trans (open_le _ R₀ hprob hR0 hR _ hop ε ?_)
  · change |form c A w s| < η
    rw [show form c A w s = 0 from hs, abs_zero]; exact hη
  · filter_upwards [h1] with j hj
    rw [Measure.map_apply (hm j) hop.measurableSet]
    rwa [ENNReal.ofReal_coe_nnreal] at hj

end CriticalFK.P1754
