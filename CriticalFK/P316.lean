import CriticalFK.S14StatementsCandidates

/-! P316: C7.25a (truncation), C7.25b (weighted union bound) and C7.25c
(candidate arrays containing the selected observations), all without hypotheses. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P316
open CriticalFK.S14

/-! ### The minimum weight -/

theorem lt_minWeight_iff {L Y : Type*} (c : AtomCatalogue L Y) (l : L) {t : ℝ≥0∞} (ht : t < 1) :
    t < c.minWeight l ↔ ∀ j < c.count l, t < c.weight l j := by
  unfold AtomCatalogue.minWeight
  split_ifs with h
  · simp [h, ht]
  · rw [Finset.lt_inf_iff (lt_of_lt_of_le ht le_top)]; simp

theorem measurable_minWeight {L Y : Type*} [MeasurableSpace L] (c : AtomCatalogue L Y)
    (hc : Measurable c.count) (hw : ∀ j, Measurable (fun l => c.weight l j)) :
    Measurable c.minWeight := by
  have h : ∀ n : ℕ, Measurable
      (fun l => if n = 0 then (1 : ℝ≥0∞) else (Finset.range n).inf (c.weight l)) := by
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false, Finset.inf_eq_iInf]
      exact Measurable.biInf _ (Finset.countable_toSet _) fun j _ => hw j
  exact (measurable_from_prod_countable_right (f := fun p : ℕ × L =>
    if p.1 = 0 then (1 : ℝ≥0∞) else (Finset.range p.1).inf (c.weight p.2)) h).comp
    (hc.prodMk measurable_id)

theorem minWeight_le {L Y : Type*} (c : AtomCatalogue L Y) (l : L) {j : ℕ}
    (hj : j < c.count l) : c.minWeight l ≤ c.weight l j := by
  unfold AtomCatalogue.minWeight
  rw [ite_eq_right (by omega)]
  exact Finset.inf_le (Finset.mem_range.2 hj)

theorem minWeight_bounds {L Y : Type*} (c : AtomCatalogue L Y) (l : L) (h : c.ValidAt l) :
    0 < c.minWeight l ∧ c.minWeight l ≤ 1 := by
  obtain ⟨h0, hp, -, hs, -⟩ := h
  refine ⟨(lt_minWeight_iff c l zero_lt_one).2 hp, (minWeight_le c l h0).trans ?_⟩
  rw [← hs]
  exact Finset.single_le_sum (f := fun j => c.weight l j) (fun _ _ => zero_le)
    (Finset.mem_range.2 h0)

theorem measurableSet_bad {L Y : Type*} [MeasurableSpace L] (c : AtomCatalogue L Y)
    (hc : Measurable c.count) (hw : ∀ j, Measurable (fun l => c.weight l j))
    (n : ℕ) (δ : ℝ≥0∞) : MeasurableSet (c.truncationBad n δ) :=
  (measurableSet_lt measurable_const hc).union
    (measurableSet_lt (measurable_minWeight c hc hw) measurable_const)

theorem C7_25a_of : C7_25a := by
  intro L Y _ _ μ _ c hc hv
  have hm := measurable_minWeight c hc.1 hc.2.2
  refine ⟨hm, hv.mono fun l h => minWeight_bounds c l h, fun η hη => ?_⟩
  let S : ℕ → Set L := fun n => c.truncationBad n ((n : ℝ≥0∞) + 1)⁻¹
  have hS : Antitone S := by
    intro m n hmn l hl
    rcases hl with hl | hl
    · exact Or.inl (lt_of_le_of_lt hmn hl)
    · refine Or.inr (lt_of_lt_of_le hl (ENNReal.inv_le_inv.2 ?_))
      gcongr
  have h0 : μ (⋂ n, S n) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hv)
    intro l hl hval
    have hpos := (minWeight_bounds c l hval).1
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
    have hl' := mem_iInter.1 hl (max k (c.count l))
    rcases hl' with h | h
    · exact absurd h (not_lt.2 (le_max_right _ _))
    · refine absurd (h.trans_le ((ENNReal.inv_le_inv.2 ?_).trans hk.le)) (lt_irrefl _)
      exact (Nat.cast_le.2 (le_max_left k (c.count l))).trans le_self_add
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := S)
    (fun n => (measurableSet_bad c hc.1 hc.2.2 _ _).nullMeasurableSet) hS
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hη)).exists
  exact ⟨n, ((n : ℝ≥0∞) + 1)⁻¹, ENNReal.inv_pos.2 (by finiteness),
    ENNReal.inv_le_one.2 le_add_self, hn⟩

/-! ### The union bound -/

theorem sum_le {L Y : Type*} (c : AtomCatalogue L Y) (l : L) {δ : ℝ≥0∞} (h0 : 0 < δ)
    (ht : δ < ⊤) (h : δ ≤ c.minWeight l) (q : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.range (c.count l), q j) ≤
      δ⁻¹ * ∑ j ∈ Finset.range (c.count l), c.weight l j * q j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  calc q j = δ⁻¹ * (δ * q j) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h0.ne' ht.ne, one_mul]
    _ ≤ _ := by
        gcongr
        exact h.trans (minWeight_le c l (Finset.mem_range.1 hj))

theorem C7_25b_of : C7_25b := by
  intro L Y A V _ _ μ _ c Q _ bad hc hw _ hbad N₀ δ h0 ht a
  refine ⟨fun l h => sum_le c l h0 ht h _, ?_⟩
  have hE : MeasurableSet {p : L × (ℕ → V) | ∃ j < c.count p.1, p.2 j ∈ bad a p.1 j} := by
    have : {p : L × (ℕ → V) | ∃ j < c.count p.1, p.2 j ∈ bad a p.1 j} =
        ⋃ j : ℕ, {p | j < c.count p.1} ∩
          (fun p : L × (ℕ → V) => (p.1, p.2 j)) ⁻¹' {p : L × V | p.2 ∈ bad a p.1 j} := by
      ext p; simp
    rw [this]
    refine MeasurableSet.iUnion fun j => MeasurableSet.inter ?_ ?_
    · exact measurableSet_lt measurable_const (hc.comp measurable_fst)
    · exact (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) (hbad a j)
  have hB := measurableSet_bad c hc hw N₀ δ
  rw [Measure.compProd_apply hE, ← lintegral_indicator_one hB,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0.ne'),
    ← lintegral_add_left (measurable_one.indicator hB)]
  refine lintegral_mono fun l => ?_
  by_cases hl : l ∈ c.truncationBad N₀ δ
  · simp only [indicator_of_mem hl, Pi.one_apply]
    exact prob_le_one.trans le_self_add
  · have hδ : δ ≤ c.minWeight l := not_lt.1 fun h => hl (Or.inr h)
    simp only [indicator_of_notMem hl, zero_add]
    refine le_trans ?_ (sum_le c l h0 ht hδ _)
    refine (measure_mono ?_).trans
      (measure_biUnion_finset_le (Finset.range (c.count l)) fun j => {v : ℕ → V | v j ∈ bad a l j})
    rintro v ⟨j, hj, hv⟩
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, hv⟩

/-! ### Candidate arrays -/

/-- Products of probability laws depend measurably on a parameter. -/
theorem measurable_infinitePi {X ι : Type*} [MeasurableSpace X] {V : ι → Type*}
    [∀ i, MeasurableSpace (V i)] (μ : X → (i : ι) → Measure (V i))
    [∀ x i, IsProbabilityMeasure (μ x i)] (h : ∀ i, Measurable (fun x => μ x i)) :
    Measurable (fun x => Measure.infinitePi (μ x)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := squareCylinders fun i => {s : Set (V i) | MeasurableSet s})
    generateFrom_squareCylinders.symm
    (isPiSystem_squareCylinders (fun i => MeasurableSpace.isPiSystem_measurableSet)
      (fun i => MeasurableSet.univ)) ?_
  rintro _ ⟨s, t, ht, rfl⟩
  have ht' : ∀ i, MeasurableSet (t i) := fun i => ht i (mem_univ i)
  simp only [Measure.infinitePi_pi _ (fun i _ => ht' i)]
  exact Finset.measurable_prod _ fun i _ => (Measure.measurable_coe (ht' i)).comp (h i)

theorem measurable_pi_law {X ι : Type*} [MeasurableSpace X] [Fintype ι] {V : ι → Type*}
    [∀ i, MeasurableSpace (V i)] (μ : X → (i : ι) → Measure (V i))
    [∀ x i, IsProbabilityMeasure (μ x i)] (h : ∀ i, Measurable (fun x => μ x i)) :
    Measurable (fun x => Measure.pi (μ x)) := by
  simpa only [Measure.infinitePi_eq_pi] using measurable_infinitePi μ h

theorem C7_25c_of : C7_25c := by
  intro X _ B Local V _ _ _ _ P _ k _ localData T hl hT
  let Qlocal : Kernel ((b : Fin B) → Local b) ((b : Fin B) → ℕ → V b) :=
    ⟨fun l => Measure.pi (fun b => Measure.infinitePi (fun j => k b j (l b))),
      measurable_pi_law _ fun b => measurable_infinitePi _ fun j =>
        (k b j).measurable.comp (measurable_pi_apply b)⟩
  have hloc : ∀ l, Qlocal l = Measure.pi
      (fun b => Measure.infinitePi (fun j => k b j (l b))) := fun _ => rfl
  have hld : Measurable (fun x b => localData b x) := Measurable.of_eval hl
  let Q : Kernel X ((b : Fin B) → ℕ → V b) := Qlocal.comap _ hld
  have hQ : ∀ x, Q x = Qlocal (fun b => localData b x) := fun _ => rfl
  have : IsMarkovKernel Qlocal := ⟨fun l => by rw [hloc]; infer_instance⟩
  have : IsMarkovKernel Q := inferInstanceAs (IsMarkovKernel (Qlocal.comap _ hld))
  have hsel : ∀ x, (Q x).map (fun v b => v b (T b x)) =
      Measure.pi (fun b => k b (T b x) (localData b x)) := by
    intro x
    rw [hQ, hloc, Measure.pi_map_pi (f := fun b (v : ℕ → V b) => v (T b x))
      (fun b => (measurable_pi_apply _).aemeasurable)]
    congr 1
    ext1 b
    exact Measure.infinitePi_map_eval (fun j => k b j (localData b x)) (T b x)
  refine ⟨Qlocal, Q, inferInstance, inferInstance, hloc, hQ, hsel, ?_⟩
  rintro actual rfl
  -- the selected entries, read from (input, array)
  have hread : Measurable
      (fun p : X × ((b : Fin B) → ℕ → V b) => fun b => p.2 b (T b p.1)) := by
    refine Measurable.of_eval fun b => ?_
    have h1 : Measurable (fun q : ℕ × (ℕ → V b) => q.2 q.1) :=
      measurable_from_prod_countable_right fun n => measurable_pi_apply n
    exact h1.comp (((hT b).comp measurable_fst).prodMk
      ((measurable_pi_apply b).comp measurable_snd))
  let F : X × ((b : Fin B) → ℕ → V b) →
      (X × ((b : Fin B) → V b)) × ((b : Fin B) → ℕ → V b) :=
    fun p => ((p.1, fun b => p.2 b (T b p.1)), p.2)
  have hF : Measurable F := (measurable_fst.prodMk hread).prodMk measurable_snd
  refine ⟨(P ⊗ₘ Q).map F, (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · have hin : ∀ x, (Measure.pi (fun b => k b (T b x) (localData b x))).map
        (fun v => (x, v)) = (Q x).map (fun v => (x, fun b => v b (T b x))) := by
      intro x
      have h1 : Measurable (fun v : (b : Fin B) → ℕ → V b => fun b => v b (T b x)) :=
        hread.comp measurable_prodMk_left
      rw [← hsel, Measure.map_map measurable_prodMk_left h1]
      rfl
    have hG : Measurable (fun p : X × ((b : Fin B) → ℕ → V b) =>
        (p.1, fun b => p.2 b (T b p.1))) := measurable_fst.prodMk hread
    have hap : ∀ {s : Set (X × ((b : Fin B) → V b))}, MeasurableSet s → ∀ x,
        (Q x).map (fun v => (x, fun b => v b (T b x))) s =
          Q x (Prod.mk x ⁻¹' ((fun p : X × ((b : Fin B) → ℕ → V b) =>
            (p.1, fun b => p.2 b (T b p.1))) ⁻¹' s)) := by
      intro s hs x
      have h1 : Measurable (fun v : (b : Fin B) → ℕ → V b => (x, fun b => v b (T b x))) :=
        hG.comp measurable_prodMk_left
      rw [Measure.map_apply h1 hs]
      rfl
    simp only [hin]
    have hm : Measurable (fun x => (Q x).map (fun v => (x, fun b => v b (T b x)))) := by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      simp only [hap hs]
      exact Kernel.measurable_kernel_prodMk_left (hG hs)
    ext s hs
    rw [Measure.map_map measurable_fst hF, Measure.map_apply (measurable_fst.comp hF) hs,
      Measure.compProd_apply ((measurable_fst.comp hF) hs),
      Measure.bind_apply hs hm.aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [hap hs]
    rfl
  · rw [Measure.map_map (by fun_prop) hF]
    exact Measure.map_id
  · refine (ae_map_iff hF.aemeasurable ?_).2 (ae_of_all _ fun p b => rfl)
    simp only [← funext_iff]
    exact measurableSet_eq_fun ((hread.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      (measurable_snd.comp measurable_fst)

end CriticalFK.P316
