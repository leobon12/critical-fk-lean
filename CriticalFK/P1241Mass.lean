import CriticalFK.P1241Geom

/-! P1241: the pairing of a finite generation with a test, written with the loops, and the
finite identity between the phase of the field and the phases of the loops. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1241
open S10 P38 P201 P203 P1084 P1165 P1166

/-- Mass of a test in the cell of a node. -/
def cellMass (U : Window) (c : ℝ) (h : Fld U) (χ : PlaneTest) (s : List ℕ) : ℝ :=
  ∫ z in points (nodeState U c h s).1, χ z

variable {U : Window} {c : ℝ} {h : Fld U}

theorem measurableSet_cell (s : List ℕ) : MeasurableSet (points (nodeState U c h s).1) :=
  (nodeState U c h s).1.isOpen.measurableSet

theorem test_integrable (χ : PlaneTest) : Integrable (χ : ℂ → ℝ) :=
  χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport

theorem test_off {χ : PlaneTest} {S : Set ℂ} (hχ : tsupport χ ⊆ S) {z : ℂ} (hz : z ∉ S) : χ z = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hz (hχ h)

theorem loops_ne (hf : Fine U c h) {s u : List ℕ} (hn : s ≠ []) (hs : ActiveNode U c h s)
    (hm : u ≠ []) (hu : ActiveNode U c h u) (hne : u ≠ s) :
    (nodeWall U c h u).loop ≠ (nodeWall U c h s).loop := fun he => by
  have hd := disjoint_traces hf hm hu hn hs hne
  obtain ⟨y, hy⟩ := P170.trace_nonempty (nodeWall U c h s).loop
  exact hd.le_bot ⟨he ▸ hy, hy⟩

/-- The loops have no area inside the disk. -/
theorem trace_null (hf : Fine U c h) {u : List ℕ} (hm : u ≠ []) (hu : ActiveNode U c h u) :
    volume (pt ⁻¹' (nodeWall U c h u).loop.trace ∩ points U) = 0 := by
  obtain ⟨i, t, rfl⟩ := List.exists_cons_of_ne_nil hm
  refine measure_mono_null ?_ (hf.null t.length)
  rintro z ⟨hz, hzU⟩
  refine ⟨?_, hzU⟩
  by_contra hA
  have hV : (nodeState U c h (i :: t)).1 = cel (off U (generationLayer U c t.length h)) i :=
    congrArg Prod.fst (node_index (hf.good.cells t.length) rfl hu).2
  rw [node_trace hf.good hm hu] at hz
  have hz' : z ∈ frontier (points (nodeState U c h (i :: t)).1) := by
    have h1 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isOpenMap.preimage_frontier_eq_frontier_preimage
      OnePoint.continuous_coe (onSphere (nodeState U c h (i :: t)).1)
    have h2 := preimage_onSphere (nodeState U c h (i :: t)).1
    rw [← h2]
    exact h1.subset hz
  have hzO : z ∈ off U (generationLayer U c t.length h) := ⟨hzU, hA⟩
  have h1 := mem_cel_ix hzO
  obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz'.1 _
    (cel (off U (generationLayer U c t.length h)) (ix _ z)).isOpen h1
  rw [hV] at hw2
  have h2 : ix (off U (generationLayer U c t.length h)) z = i :=
    (mem_cel.1 hw1).2.1.symm.trans (mem_cel.1 hw2).2.1
  rw [h2, ← hV] at h1
  have h3 := hz'.2
  rw [show interior (points (nodeState U c h (i :: t)).1) = points (nodeState U c h (i :: t)).1 from
    (nodeState U c h (i :: t)).1.isOpen.interior_eq] at h3
  exact h3 h1

theorem awayMass_off (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) (χ : PlaneTest)
    {s u : List ℕ} (hn : s ≠ []) (hs : ActiveNode U c h s) (hm : u ≠ []) (hu : ActiveNode U c h u)
    (hsu : ¬ u <:+ s) :
    awayMass χ (nodeWall U c h u).loop (nodeWall U c h s).loop = cellMass U c h χ u := by
  rw [awayMass, ite_eq_right (loops_ne hf hn hs hm hu fun e => hsu (e ▸ List.suffix_refl _)),
    away_off hU hf hn hs hm hu hsu, preimage_onSphere]
  rfl

theorem awayMass_above (hU : Bornology.IsBounded (points U)) (hf : Fine U c h) {χ : PlaneTest}
    (hχ : tsupport χ ⊆ points U)
    {s u : List ℕ} (hn : s ≠ []) (hs : ActiveNode U c h s) (hm : u ≠ []) (hu : ActiveNode U c h u)
    (hsu : u <:+ s) (hne : u ≠ s) :
    awayMass χ (nodeWall U c h u).loop (nodeWall U c h s).loop = mass χ - cellMass U c h χ u := by
  have hV := measurableSet_cell (U := U) (c := c) (h := h) u
  have hO : MeasurableSet (pt ⁻¹' (nodeWall U c h u).loop.trace : Set ℂ) :=
    ((P170.trace_isClosed _).preimage OnePoint.continuous_coe).measurableSet
  rw [awayMass, ite_eq_right (loops_ne hf hn hs hm hu hne), away_above hU hf hn hs hm hu hsu hne,
    preimage_compl, preimage_union, preimage_onSphere]
  have h1 : ∫ z in (points (nodeState U c h u).1)ᶜ, χ z = mass χ - cellMass U c h χ u := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact integral_add_compl hV (test_integrable χ)
  rw [← h1, ← integral_indicator (hV.union hO).compl, ← integral_indicator hV.compl]
  refine integral_congr_ae ?_
  have h2 : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ pt ⁻¹' (nodeWall U c h u).loop.trace ∩ points U :=
    measure_eq_zero_iff_ae_notMem.1 (trace_null hf hm hu)
  filter_upwards [h2] with z hz
  by_cases h3 : z ∈ points (nodeState U c h u).1
  · simp only [indicator_apply, mem_compl_iff, mem_union, h3, true_or, not_true_eq_false, ite_false]
  · by_cases h4 : z ∈ pt ⁻¹' (nodeWall U c h u).loop.trace
    · have h5 : χ z = 0 := test_off hχ fun h5 => hz ⟨h4, h5⟩
      simp only [indicator_apply, h5, ite_self]
    · simp only [indicator_apply, mem_compl_iff, mem_union, h3, h4, or_self]

theorem integrable_mean' (hf : Fine U c h) (n : ℕ) (χ : PlaneTest) :
    Integrable fun z => layerMean U (generationLayer U c n h) z * χ z :=
  (test_integrable χ).bdd_mul (c := generationBound c n)
    (P202.measurable_layerMean_z U _).aestronglyMeasurable
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]; exact mean_abs (generationBound_nonneg c n) (hf.good.bound n) z)

/-- The contribution of a node to the pairing with a generation. -/
def nodeTerm (U : Window) (c : ℝ) (h : Fld U) (χ : PlaneTest) (s : List ℕ) : ℝ :=
  if s ≠ [] ∧ ActiveNode U c h s then
    2 * heightGap * sg (pos U c h s) * cellMass U c h χ s else 0

/-- **The pairing with a generation is the sum over the loops up to its depth.** -/
theorem sum_tendsto (hf : Fine U c h) {χ : PlaneTest} (hχ : tsupport χ ⊆ points U)
    (n : ℕ) {F : ℕ → Finset (List ℕ)} (hl : ∀ N, ∀ s ∈ F N, s.length ≤ n + 1)
    (hF : ∀ s : List ℕ, s ≠ [] → s.length ≤ n + 1 → ∀ᶠ N in atTop, s ∈ F N) :
    Tendsto (fun N => ∑ s ∈ F N, nodeTerm U c h χ s) atTop
      (𝓝 ((∫ z, layerMean U (generationLayer U c n h) z * χ z) - c * mass χ)) := by
  have hgap := heightGap_pos
  let A := generationLayer U c n h
  let q : List ℕ → ℂ → ℝ := fun s z =>
    if s ≠ [] ∧ ActiveNode U c h s ∧ z ∈ points (nodeState U c h s).1 then
      2 * heightGap * sg (pos U c h s) else 0
  let S : ℕ → ℂ → ℝ := fun N z => ∑ s ∈ F N, q s z
  have hq (s : List ℕ) : Measurable (q s) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (measurableSet_cell s))
  -- on a cell only the ancestors of its node contribute
  have hpt {z : ℂ} (hz : z ∈ off U A) : ∃ u : List ℕ, u.length = n + 1 ∧ ActiveNode U c h u ∧
      layerMean U A z = (nodeState U c h u).2 ∧
      ∀ N, S N z = ∑ s ∈ F N ∩ anc u, 2 * heightGap * sg (pos U c h s) := by
    obtain ⟨u, hu, ha, he⟩ := (hf.good.cells n).2 (ix (off U A) z) (ix_spec hz).1
    have hzu : z ∈ points (nodeState U c h u).1 := by rw [he]; exact mem_cel_ix hz
    refine ⟨u, hu, ha, ?_, fun N => ?_⟩
    · rw [layerMean_eq, ite_eq_left hz, he]
    · rw [← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hiff : (s ≠ [] ∧ ActiveNode U c h s ∧ z ∈ points (nodeState U c h s).1) ↔ s ∈ anc u := by
        rw [mem_anc]
        exact ⟨fun h1 => ⟨h1.1, suffix_of_mem_le hf h1.2.1 ha (by rw [hu]; exact hl N s hs) h1.2.2 hzu⟩,
          fun h1 => ⟨h1.1, active_suffix h1.2 ha, domain_suffix h1.2 hzu⟩⟩
      exact if_congr hiff rfl rfl
  have hae : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ off U A ∨ χ z = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hf.null n)] with z hz
    by_cases h1 : z ∈ points U
    · exact Or.inl ⟨h1, fun h2 => hz ⟨h2, h1⟩⟩
    · exact Or.inr (test_off hχ h1)
  have hlim : Tendsto (fun N => ∫ z, S N z * χ z) atTop
      (𝓝 (∫ z, (layerMean U A z - c) * χ z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => ((n + 1 : ℕ) : ℝ) * (2 * heightGap) * ‖χ z‖) (fun N => ?_)
      ((test_integrable χ).norm.const_mul _) (fun N => ?_) ?_
    · exact ((Finset.measurable_fun_sum _ fun s _ => hq s).mul χ.continuous.measurable).aestronglyMeasurable
    · filter_upwards [hae] with z hz
      rcases hz with hz | hz
      · obtain ⟨u, hu, -, -, hS⟩ := hpt hz
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hS N]
        refine (norm_sum_le _ _).trans ?_
        have h1 (s : List ℕ) : ‖2 * heightGap * sg (pos U c h s)‖ = 2 * heightGap := by
          rw [Real.norm_eq_abs, abs_mul, abs_sg, mul_one, abs_of_pos (by positivity)]
        simp_rw [h1]
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 : (F N ∩ anc u).card ≤ n + 1 :=
          (Finset.card_le_card Finset.inter_subset_right).trans ((card_anc u).trans hu.le)
        exact_mod_cast h2
      · simp [hz]
    · filter_upwards [hae] with z hz
      rcases hz with hz | hz
      · obtain ⟨u, hu, ha, hm, hS⟩ := hpt hz
        refine Tendsto.mul_const _ (tendsto_const_nhds.congr' ?_)
        have h1 : ∀ᶠ N in atTop, ∀ s ∈ anc u, s ∈ F N :=
          (Finset.eventually_all _).2 fun s hs => hF s (mem_anc.1 hs).1
            ((mem_anc.1 hs).2.length_le.trans hu.le)
        filter_upwards [h1] with N hN
        rw [hS N, Finset.inter_eq_right.2 hN, height_sum hf.good ha, hm]
      · simp [hz]
  have e1 (N : ℕ) : ∫ z, S N z * χ z = ∑ s ∈ F N, nodeTerm U c h χ s := by
    have hi (s : List ℕ) : Integrable fun z => q s z * χ z := by
      refine (test_integrable χ).bdd_mul (c := 2 * heightGap) (hq s).aestronglyMeasurable
        (ae_of_all _ fun z => ?_)
      dsimp only [q]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_sg, mul_one, abs_of_pos (by positivity)]
      · simp; positivity
    simp_rw [S, Finset.sum_mul]
    rw [integral_finsetSum _ fun s _ => hi s]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold nodeTerm cellMass
    by_cases hs : s ≠ [] ∧ ActiveNode U c h s
    · rw [ite_eq_left hs, ← integral_const_mul, ← integral_indicator (measurableSet_cell s)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only [q]
      by_cases hz : z ∈ points (nodeState U c h s).1
      · rw [ite_eq_left ⟨hs.1, hs.2, hz⟩, indicator_of_mem hz]
      · rw [ite_eq_right fun h' => hz h'.2.2, indicator_of_notMem hz, zero_mul]
    · rw [ite_eq_right hs]
      have : ∀ z, q s z * χ z = 0 := fun z => by
        dsimp only [q]
        rw [ite_eq_right fun h' => hs ⟨h'.1, h'.2.1⟩, zero_mul]
      simp_rw [this, integral_zero]
  have e2 : ∫ z, (layerMean U A z - c) * χ z = (∫ z, layerMean U A z * χ z) - c * mass χ := by
    simp_rw [sub_mul]
    rw [integral_sub (integrable_mean' hf n χ) ((test_integrable χ).const_mul c), integral_const_mul]
    rfl
  rw [← e2]
  exact hlim.congr e1

end CriticalFK.P1241
