import CriticalFK.P1156Limit

/-! P1761, measure theory only. Local readings `l n` with a trivial germ; contents `c n` which are drawn, on H n, by a kernel that
reads `l n` only, whatever the outer readings `r n` show; the outer readings show everything in the limit. Then any two events
of positive mass contain points with the same local reading and the same content. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P1761

variable {X : Type} [mX : MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]

/-- A trivial germ is asymptotically independent of every event. -/
theorem asymptotic {m : ℕ → MeasurableSpace X} (hm : ∀ n, m n ≤ mX) (ha : Antitone m)
    (h0 : ∀ A, MeasurableSet[⨅ n, m n] A → P A = 0 ∨ P A = 1) {B : Set X} (hB : MeasurableSet B) {g : ℕ → X → ℝ}
    (hg : ∀ n, Measurable[m n] (g n)) (h1 : ∀ n x, 0 ≤ g n x ∧ g n x ≤ 1) :
    Tendsto (fun n => ∫ x in B, g n x ∂P - P.real B * ∫ x, g n x ∂P) atTop (𝓝 0) := by
  let I : X → ℝ := B.indicator fun _ => 1
  have hI : Integrable I P := (integrable_const 1).indicator hB
  have hI2 : MemLp I 2 P := (memLp_const 1).indicator hB
  have hle : ⨅ n, m n ≤ mX := (iInf_le _ 0).trans (hm 0)
  have hconst : P[I | ⨅ n, m n] =ᵐ[P] fun _ => P.real B := by
    have hs : Measurable[⨅ n, m n] (P[I | ⨅ n, m n]) := stronglyMeasurable_condExp.measurable
    have key : ∃ a : ℝ, P[I | ⨅ n, m n] =ᵐ[P] fun _ => a := by
      have hz : IsZeroOneMeasure (P.map (P[I | ⨅ n, m n])) := ⟨fun A hA => by
        rw [Measure.map_apply (hs.mono hle le_rfl) hA]
        exact h0 _ (hs hA)⟩
      have : IsProbabilityMeasure (P.map (P[I | ⨅ n, m n])) :=
        (Measure.isProbabilityMeasure_map_iff (hs.mono hle le_rfl).aemeasurable).2 inferInstance
      obtain ⟨a, ha⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := P.map (P[I | ⨅ n, m n]))
      refine ⟨a, ae_of_ae_map (p := fun y => y = a) (hs.mono hle le_rfl).aemeasurable ?_⟩
      rw [ha, ae_dirac_eq]
      rfl
    obtain ⟨a, ha⟩ := key
    have h2 : ∫ x, (P[I | ⨅ n, m n]) x ∂P = P.real B := by
      rw [integral_condExp hle, integral_indicator hB]; simp
    rw [integral_congr_ae ha] at h2
    simp only [integral_const, probReal_univ, one_smul] at h2
    rw [← h2]; exact ha
  have hlim := P1156.tendsto_one_iInf hm ha hI2
  have hlim' : Tendsto (fun n => (eLpNorm (P[I | m n] - P[I | ⨅ n, m n]) 1 P).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
    rwa [ENNReal.toReal_zero] at this
  refine squeeze_zero_norm (fun n => ?_) hlim'
  have hgm : Measurable (g n) := (hg n).mono (hm n) le_rfl
  have hgi : Integrable (g n) P := Integrable.of_bound hgm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h1 n x).1]; exact (h1 n x).2)
  have hbd : ∀ᵐ x ∂P, ‖g n x‖ ≤ 1 :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (h1 n x).1]; exact (h1 n x).2
  have hIg : Integrable (fun x => g n x * I x) P := hI.bdd_mul hgm.aestronglyMeasurable hbd
  have hcg : Integrable (fun x => g n x * (P[I | m n]) x) P := integrable_condExp.bdd_mul hgm.aestronglyMeasurable hbd
  have e1 : ∫ x in B, g n x ∂P = ∫ x, g n x * (P[I | m n]) x ∂P := by
    have h3 : P[g n * I | m n] =ᵐ[P] g n * P[I | m n] :=
      condExp_mul_of_stronglyMeasurable_left (hg n).stronglyMeasurable hIg hI
    calc ∫ x in B, g n x ∂P = ∫ x, g n x * I x ∂P := by
          rw [← integral_indicator hB]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ B <;> simp [I, hx]
      _ = ∫ x, (P[g n * I | m n]) x ∂P := (integral_condExp (hm n)).symm
      _ = _ := integral_congr_ae h3
  have e2 : P.real B * ∫ x, g n x ∂P = ∫ x, g n x * (P[I | ⨅ n, m n]) x ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hconst.mono fun x hx => ?_)
    simp only [hx]; ring
  have hci : Integrable (fun x => g n x * (P[I | ⨅ n, m n]) x) P := integrable_condExp.bdd_mul hgm.aestronglyMeasurable hbd
  rw [e1, e2, ← integral_sub hcg hci]
  have hd : Integrable (P[I | m n] - P[I | ⨅ n, m n]) P := integrable_condExp.sub integrable_condExp
  calc ‖∫ x, g n x * (P[I | m n]) x - g n x * (P[I | ⨅ n, m n]) x ∂P‖
      ≤ ∫ x, ‖(P[I | m n] - P[I | ⨅ n, m n]) x‖ ∂P := by
        refine norm_integral_le_of_norm_le hd.norm (ae_of_all _ fun x => ?_)
        rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (h1 n x).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (h1 n x).2
    _ = _ := by
        rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hd.aestronglyMeasurable]

/-- Two disjoint analytic images are separated by a Borel set. -/
theorem separated [StandardBorelSpace X] {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y] {f : X → Y} (hf : Measurable f)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C) (h : ∀ x ∈ B, ∀ y ∈ C, f x ≠ f y) :
    ∃ D, MeasurableSet D ∧ (∀ x ∈ B, f x ∈ D) ∧ ∀ y ∈ C, f y ∉ D := by
  let := upgradeStandardBorel Y
  have hd : Disjoint (f '' B) (f '' C) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact h x hx y hy e.symm
  obtain ⟨D, h1, h2, h3⟩ := (hB.analyticSet_image hf).measurablySeparable (hC.analyticSet_image hf) hd
  exact ⟨D, h3, fun x hx => h1 ⟨x, hx, rfl⟩, fun y hy hyD => Set.disjoint_left.1 h2 ⟨y, hy, rfl⟩ hyD⟩

/-! ### Events which the outer readings show in the limit -/

/-- B is shown by the readings `r n` up to small errors, from some n on. -/
def Shown {R : ℕ → Type} [∀ n, MeasurableSpace (R n)] (P : Measure X) (r : ∀ n, X → R n) (B : Set X) : Prop :=
  MeasurableSet B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ B', MeasurableSet B' ∧ P.real (symmDiff B (r n ⁻¹' B')) ≤ ε

/-- These events form a σ-algebra. -/
@[instance_reducible] def shownSpace {R : ℕ → Type} [∀ n, MeasurableSpace (R n)] (P : Measure X) [IsProbabilityMeasure P] (r : ∀ n, X → R n) :
    MeasurableSpace X where
  MeasurableSet' := Shown P r
  measurableSet_empty := ⟨.empty, fun ε hε => .of_forall fun n => ⟨∅, .empty, by simpa using hε.le⟩⟩
  measurableSet_compl := fun B hB => ⟨hB.1.compl, fun ε hε => (hB.2 ε hε).mono fun n ⟨B', h1, h2⟩ =>
    ⟨B'ᶜ, h1.compl, by rwa [preimage_compl, compl_symmDiff_compl]⟩⟩
  measurableSet_iUnion := fun B hB => by
    have hm : MeasurableSet (⋃ i, B i) := .iUnion fun i => (hB i).1
    refine ⟨hm, fun ε hε => ?_⟩
    have ht : Tendsto (fun K : ℕ => P.real ((⋃ i, B i) \ ⋃ i ∈ Finset.range K, B i)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => P ((⋃ i, B i) \ ⋃ i ∈ Finset.range K, B i)) atTop
          (𝓝 (P (⋂ K : ℕ, (⋃ i, B i) \ ⋃ i ∈ Finset.range K, B i))) := by
        refine tendsto_measure_iInter_atTop (fun K => (hm.diff (Finset.measurableSet_biUnion _ fun i _ => (hB i).1)).nullMeasurableSet)
          (fun K K' h => sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun i hi => ?_)) ⟨0, measure_ne_top _ _⟩
        exact Finset.mem_coe.2 (Finset.range_mono h (Finset.mem_coe.1 hi))
      have h2 : ⋂ K : ℕ, (⋃ i, B i) \ ⋃ i ∈ Finset.range K, B i = ∅ := by
        refine eq_empty_of_forall_notMem fun x hx => ?_
        rw [mem_iInter] at hx
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hx 0).1
        exact (hx (i + 1)).2 (mem_iUnion₂.2 ⟨i, by simp, hi⟩)
      rw [h2, measure_empty] at h1
      have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
      rwa [ENNReal.toReal_zero] at h3
    obtain ⟨K, hK⟩ := (ht.eventually (ge_mem_nhds (half_pos hε))).exists
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have hall : ∀ᶠ n in atTop, ∀ i ∈ Finset.range K, ∃ B', MeasurableSet B' ∧
        P.real (symmDiff (B i) (r n ⁻¹' B')) ≤ ε / 2 / (K + 1) :=
      (Filter.eventually_all_finset _).2 fun i _ => (hB i).2 _ (by positivity)
    refine hall.mono fun n hn => ?_
    choose! B' h1 h2 using hn
    refine ⟨⋃ i ∈ Finset.range K, B' i, Finset.measurableSet_biUnion _ h1, ?_⟩
    have hsub : symmDiff (⋃ i, B i) (r n ⁻¹' ⋃ i ∈ Finset.range K, B' i) ⊆
        ((⋃ i, B i) \ ⋃ i ∈ Finset.range K, B i) ∪ ⋃ i ∈ Finset.range K, symmDiff (B i) (r n ⁻¹' B' i) := by
      rintro x (⟨hx, hx'⟩ | ⟨hx, hx'⟩)
      · by_cases h : x ∈ ⋃ i ∈ Finset.range K, B i
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
          exact Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inl ⟨hxi, fun h' => hx' (mem_iUnion₂.2 ⟨i, hi, h'⟩)⟩⟩)
        · exact Or.inl ⟨hx, h⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (mem_preimage.1 hx)
        exact Or.inr (mem_iUnion₂.2 ⟨i, hi, Or.inr ⟨hxi, fun h' => hx' (mem_iUnion.2 ⟨i, h'⟩)⟩⟩)
    calc _ ≤ _ := measureReal_mono hsub
      _ ≤ ε / 2 + ∑ i ∈ Finset.range K, ε / 2 / (K + 1) :=
          (measureReal_union_le _ _).trans (add_le_add hK
            ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum h2)))
      _ = ε / 2 + ε / 2 * (K / (K + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ε / 2 + ε / 2 * 1 := by
          gcongr
          rw [div_le_one hK1]; linarith
      _ = ε := by ring

/-- A reading which agrees more and more with a function of the outer readings. -/
theorem shown_of_reading {R : ℕ → Type} [∀ n, MeasurableSpace (R n)] {r : ∀ n, X → R n} {Y : Type} [MeasurableSpace Y]
    {q : X → Y} (hq : Measurable q) {q' : ∀ n, R n → Y} (hq' : ∀ n, Measurable (q' n))
    (h : Tendsto (fun n => P.real {x | q' n (r n x) ≠ q x}) atTop (𝓝 0)) : Measurable[shownSpace P r] q := by
  intro S hS
  refine ⟨hq hS, fun ε hε => (h.eventually (ge_mem_nhds hε)).mono fun n hn => ⟨q' n ⁻¹' S, hq' n hS, ?_⟩⟩
  refine (measureReal_mono ?_).trans hn
  rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩) h3
  · exact h2 (by simpa only [mem_preimage, h3] using h1)
  · exact h2 (by simpa only [mem_preimage, h3] using h1)

theorem shown_seq {R : ℕ → Type} [∀ n, MeasurableSpace (R n)] {r : ∀ n, X → R n} {B : Set X}
    (hB : MeasurableSet[shownSpace P r] B) : ∃ B' : ∀ n, Set (R n), (∀ n, MeasurableSet (B' n)) ∧
      Tendsto (fun n => P.real (symmDiff B (r n ⁻¹' B' n))) atTop (𝓝 0) := by
  let d : ℕ → ℝ := fun n => sInf ((fun B' => P.real (symmDiff B (r n ⁻¹' B'))) '' {B' | MeasurableSet B'})
  have hbd (n : ℕ) : BddBelow ((fun B' => P.real (symmDiff B (r n ⁻¹' B'))) '' {B' | MeasurableSet B'}) :=
    ⟨0, by rintro _ ⟨B', -, rfl⟩; exact measureReal_nonneg⟩
  have hex (n : ℕ) : ∃ B', MeasurableSet B' ∧ P.real (symmDiff B (r n ⁻¹' B')) < d n + 1 / ((n : ℝ) + 1) := by
    obtain ⟨_, ⟨B', h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt (s := (fun B' => P.real (symmDiff B (r n ⁻¹' B'))) '' {B' | MeasurableSet B'})
      ⟨_, ∅, .empty, rfl⟩ (lt_add_of_pos_right (d n) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    exact ⟨B', h1, h2⟩
  choose B' h1 h2 using hex
  refine ⟨B', h1, squeeze_zero (fun _ => measureReal_nonneg) (fun n => (h2 n).le) ?_⟩
  have hd : Tendsto d atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le ?_, fun a ha => ?_⟩
    · exact le_csInf ⟨_, ∅, .empty, rfl⟩ (by rintro _ ⟨B', -, rfl⟩; exact measureReal_nonneg)
    · refine (hB.2 (a / 2) (half_pos ha)).mono fun n ⟨S, h3, h4⟩ => ?_
      exact (csInf_le (hbd n) ⟨S, h3, rfl⟩).trans_lt (h4.trans_lt (half_lt_self ha))
  simpa using hd.add tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The pair.** -/
theorem exists_pair [StandardBorelSpace X] {L R : ℕ → Type} [∀ n, MeasurableSpace (L n)] [∀ n, StandardBorelSpace (L n)]
    [∀ n, MeasurableSpace (R n)] {C : Type} [MeasurableSpace C] [StandardBorelSpace C]
    (l : ∀ n, X → L n) (hl : ∀ n, Measurable (l n)) (r : ∀ n, X → R n) (hr : ∀ n, Measurable (r n)) (c : ℕ → X → C)
    (hc : ∀ n, Measurable (c n)) (H : ℕ → Set X) (hH : ∀ n, MeasurableSet (H n)) (κ : ∀ n, Kernel (L n) C)
    [∀ n, IsMarkovKernel (κ n)] (ha : Antitone fun n => MeasurableSpace.comap (l n) inferInstance)
    (h0 : ∀ A, MeasurableSet[⨅ n, MeasurableSpace.comap (l n) inferInstance] A → P A = 0 ∨ P A = 1)
    (law : ∀ n (D : Set (L n × C)) (B : Set (R n)), MeasurableSet D → MeasurableSet B →
      P (H n ∩ r n ⁻¹' B ∩ {x | (l n x, c n x) ∈ D}) = ∫⁻ x in H n ∩ r n ⁻¹' B, κ n (l n x) (Prod.mk (l n x) ⁻¹' D) ∂P)
    (hH0 : Tendsto (fun n => P.real (H n)ᶜ) atTop (𝓝 0))
    (G : ℕ → Set X) (hG : ∀ n, MeasurableSet (G n)) (hG0 : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0))
    {B B₁ : Set X} (hB : MeasurableSet[shownSpace P r] B) (hB₁ : MeasurableSet[shownSpace P r] B₁) (h1 : P B ≠ 0) (h2 : P B₁ ≠ 0) :
    ∃ n, ∃ x ∈ B ∩ (H n ∩ G n), ∃ y ∈ B₁ ∩ (H n ∩ G n), l n x = l n y ∧ c n x = c n y := by
  by_contra hno
  push Not at hno
  have hsep (n : ℕ) := separated ((hl n).prodMk (hc n))
    (hB.1.inter ((hH n).inter (hG n))) (hB₁.1.inter ((hH n).inter (hG n))) fun x hx y hy e =>
    hno n x hx y hy (congrArg Prod.fst e) (congrArg Prod.snd e)
  choose D hD hD1 hD2 using hsep
  -- one side: an event whose points on H n have their readings in E n gives little mass to the complement
  have side (B : Set X) (hBs : MeasurableSet[shownSpace P r] B) (E : ∀ n, Set (L n × C)) (hE : ∀ n, MeasurableSet (E n))
      (hBE : ∀ n, ∀ x ∈ B ∩ (H n ∩ G n), (l n x, c n x) ∈ E n) (hP : P B ≠ 0) :
      Tendsto (fun n => ∫ x, (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' (E n)ᶜ) ∂P) atTop (𝓝 0) := by
    let g : ℕ → X → ℝ := fun n x => (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' (E n)ᶜ)
    have hgL (n : ℕ) : Measurable fun u : L n => (κ n u).real (Prod.mk u ⁻¹' (E n)ᶜ) :=
      (Kernel.measurable_kernel_prodMk_left (hE n).compl).ennreal_toReal
    have hgm (n : ℕ) : Measurable[MeasurableSpace.comap (l n) inferInstance] (g n) :=
      (hgL n).comp (comap_measurable (l n))
    have hg1 (n : ℕ) (x : X) : 0 ≤ g n x ∧ g n x ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    have hgi (n : ℕ) : Integrable (g n) P := Integrable.of_bound ((hgL n).comp (hl n)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg1 n x).1]; exact (hg1 n x).2)
    have hB : MeasurableSet B := hBs.1
    obtain ⟨B', hB', hap⟩ := shown_seq hBs
    have hbound (n : ℕ) : ∫ x in B, g n x ∂P ≤
        2 * P.real (symmDiff B (r n ⁻¹' B' n)) + P.real (H n)ᶜ + P.real (G n)ᶜ := by
      let S := H n ∩ r n ⁻¹' B' n
      have hS : MeasurableSet S := (hH n).inter (hr n (hB' n))
      have e1 : ∫ x in S, g n x ∂P = P.real (S ∩ {x | (l n x, c n x) ∈ (E n)ᶜ}) := by
        rw [Measure.real, law n _ _ (hE n).compl (hB' n), ← integral_toReal]
        · rfl
        · exact ((Kernel.measurable_kernel_prodMk_left (hE n).compl).comp (hl n)).aemeasurable
        · exact ae_of_all _ fun x => measure_lt_top _ _
      have e2 : S ∩ {x | (l n x, c n x) ∈ (E n)ᶜ} ⊆ symmDiff B (r n ⁻¹' B' n) ∪ (G n)ᶜ := by
        rintro x ⟨⟨hx1, hx2⟩, hx3⟩
        by_cases h3 : x ∈ G n
        · exact Or.inl (Or.inr ⟨hx2, fun hxB => hx3 (hBE n x ⟨hxB, hx1, h3⟩)⟩)
        · exact Or.inr h3
      have e3 : B ⊆ S ∪ (symmDiff B (r n ⁻¹' B' n) ∪ (H n)ᶜ) := by
        intro x hx
        by_cases h3 : x ∈ H n
        · by_cases h4 : x ∈ r n ⁻¹' B' n
          · exact Or.inl ⟨h3, h4⟩
          · exact Or.inr (Or.inl (Or.inl ⟨hx, h4⟩))
        · exact Or.inr (Or.inr h3)
      have hsd : MeasurableSet (symmDiff B (r n ⁻¹' B' n)) := hB.symmDiff (hr n (hB' n))
      have small (T : Set X) : ∫ x in T, g n x ∂P ≤ P.real T := by
        calc ∫ x in T, g n x ∂P ≤ ∫ _ in T, (1 : ℝ) ∂P :=
              integral_mono (hgi n).integrableOn (integrable_const 1) fun x => (hg1 n x).2
          _ = P.real T := by simp
      calc ∫ x in B, g n x ∂P ≤ ∫ x in S ∪ (symmDiff B (r n ⁻¹' B' n) ∪ (H n)ᶜ), g n x ∂P :=
            setIntegral_mono_set (hgi n).integrableOn (ae_of_all _ fun x => (hg1 n x).1) e3.eventuallyLE
        _ ≤ ∫ x in S, g n x ∂P + ∫ x in symmDiff B (r n ⁻¹' B' n) ∪ (H n)ᶜ, g n x ∂P :=
            by
              rw [← integral_add_measure (hgi n).integrableOn (hgi n).integrableOn]
              exact integral_mono_measure (Measure.restrict_union_le _ _) (ae_of_all _ fun x => (hg1 n x).1)
                (Integrable.add_measure (hgi n).integrableOn (hgi n).integrableOn)
        _ ≤ (P.real (symmDiff B (r n ⁻¹' B' n)) + P.real (G n)ᶜ) + (P.real (symmDiff B (r n ⁻¹' B' n)) + P.real (H n)ᶜ) :=
            add_le_add ((e1.le.trans (measureReal_mono e2)).trans (measureReal_union_le _ _)) ((small _).trans (measureReal_union_le _ _))
        _ = _ := by ring
    have hB0 : Tendsto (fun n => ∫ x in B, g n x ∂P) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => integral_nonneg fun x => (hg1 n x).1) hbound ?_
      simpa using ((hap.const_mul 2).add hH0).add hG0
    have h3 := hB0.sub (asymptotic (fun n => (hl n).comap_le) ha h0 hB hgm hg1)
    simp only [sub_sub_cancel, sub_zero] at h3
    have hp : P.real B ≠ 0 := by rwa [Ne, measureReal_eq_zero_iff]
    have h4 := h3.const_mul (P.real B)⁻¹
    simp only [mul_zero, inv_mul_cancel_left₀ hp] at h4
    exact h4
  have t1 := side B hB D hD hD1 h1
  have t2 := side B₁ hB₁ (fun n => (D n)ᶜ) (fun n => (hD n).compl) hD2 h2
  have t3 := t1.add t2
  have e : ∀ n, ∫ x, (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' (D n)ᶜ) ∂P +
      ∫ x, (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' ((D n)ᶜ)ᶜ) ∂P = 1 := by
    intro n
    have hi (E : Set (L n × C)) (hE : MeasurableSet E) : Integrable (fun x => (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' E)) P :=
      Integrable.of_bound (((Kernel.measurable_kernel_prodMk_left hE).ennreal_toReal.comp (hl n))).aestronglyMeasurable 1
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    rw [← integral_add (hi _ (hD n).compl) (hi _ (hD n).compl.compl)]
    have : ∀ x, (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' (D n)ᶜ) + (κ n (l n x)).real (Prod.mk (l n x) ⁻¹' ((D n)ᶜ)ᶜ) = 1 := by
      intro x
      have := probReal_add_probReal_compl (μ := κ n (l n x)) ((hD n).compl.preimage (measurable_prodMk_left (x := l n x)))
      simpa only [preimage_compl] using this
    simp only [this, integral_const, probReal_univ, smul_eq_mul, mul_one]
  simp only [e, add_zero] at t3
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t3)

end CriticalFK.P1761
#print axioms CriticalFK.P1761.exists_pair
