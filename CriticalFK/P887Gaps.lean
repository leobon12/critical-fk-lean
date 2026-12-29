import CriticalFK.P887Moves

/-! P887: the pieces with their real names, and `Rescaled` from them. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P887
open I01

/-- Free surfaces with the same reference laws, for a pair of which one has exact size. -/
def Companions : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω) (N : BlockLimits Ω') (r : ℝ), LocalFamily F →
    IsSurfaceBlocks κ x T F L → IsSurfaceBlocks κ' y T' F N → 0 < r →
    Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
    (κ ≠ .free ∨ κ' ≠ .free) →
    ∃ (Ω₁ Ω₂ : Type) (_ : MeasurableSpace Ω₁) (_ : MeasurableSpace Ω₂) (x₁ : RawSurfaceData Ω₁)
      (y₁ : RawSurfaceData Ω₂) (F₁ : LocalReaders) (L₁ : BlockLimits Ω₁) (N₁ : BlockLimits Ω₂),
      FreePair x₁ y₁ F₁ L₁ N₁ r ∧ L₁.reference = L.reference ∧ N₁.reference = N.reference ∧
      ∀ c : FiniteChartCode, c.Separable → (∀ n, κ' = .unit n → c.HasReservoir) →
        ∀ (b : Fin c.blocks) (bound : ℕ),
          (limitChartMeasure y.primary c bound).map (fun z => entryData c b (N.cut c z)) ≪
            (limitChartMeasure y₁.primary c bound).map (fun z => entryData c b (N₁.cut c z))

/-- For every pair of free surfaces, every separable chart of y and all good bands. -/
def OnMoves (S : ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'], RawSurfaceData Ω →
    RawSurfaceData Ω' → LocalReaders → (c : FiniteChartCode) → Fin c.blocks → ℕ →
    (ℚ × ℚ → ℚ × ℚ) → Prop) : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (F : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω') (r : ℝ),
    FreePair x y F L N r → ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (bound : ℕ)
      (v : ℚ × ℚ → ℚ × ℚ), GoodBands v r → S x y F c b bound v

/-- A moved code which is used with positive mass is separable and has the same local type. -/
def MovedCodes : Prop := OnMoves fun x y _ c b bound v => ∀ e : (ℚ → ℚ) × ℕ,
  ¬ Tendsto (fun j => markedLaw (y.primary.scale j)
      (shared c v bound (y.primary.scale j) (x.primary.scale j) e)) atTop (𝓝 0) →
    (moveCode e.1 v c).Separable ∧ SameLocal ⟨moveCode e.1 v c,b⟩ ⟨c,b⟩

/-- The change of the law for one move: a bounded density with a limit. -/
def MoveDensity : Prop := OnMoves fun x y F c b bound v => ∀ (U : ℕ → (ℚ → ℚ) × ℕ) (k : ℕ),
  (moveCode (U k).1 v c).Separable → SameLocal ⟨moveCode (U k).1 v c,b⟩ ⟨c,b⟩ →
  ∃ (w : ℕ → Marked → ℝ≥0∞) (h : SurfaceInput × MosaicMarks → ℝ≥0∞), Measurable h ∧
    (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j z, w j z ≤ C) ∧ (∀ j, Measurable (w j)) ∧
    (∀ᵐ z ∂limitChartMeasure x.primary (moveCode (U k).1 v c) bound,
      Tendsto (fun j => w j (x.primary.finite j z.1,z.2)) atTop (𝓝 (h (markedInput x z)))) ∧
    ∀ᶠ j in atTop,
      ((markedLaw (y.primary.scale j)).restrict
          (newShared c v bound (y.primary.scale j) (x.primary.scale j) U k)).map
        (readAt ⟨c,b⟩ (y.primary.scale j) (y.primary.scale j) (F j c b)) =
      (((markedLaw (x.primary.scale j)).restrict
          (chartSet (moveCode (U k).1 v c) bound (x.primary.scale j))).withDensity (w j)).map
        (readAt ⟨moveCode (U k).1 v c,b⟩ (x.primary.scale j) (y.primary.scale j)
          (F j (moveCode (U k).1 v c) b))

/-- All sets and readings are Borel on the space of marked maps. -/
def MoveBorel : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ), 1 < P → MeasurableSet (chartSet c bound P) ∧
    (∀ (b : Fin c.blocks) (g : LocalReading c b), Measurable g → Measurable (readAt ⟨c,b⟩ P P g)) ∧
    ∀ (v : ℚ × ℚ → ℚ × ℚ) (S : ℝ) (e : (ℚ → ℚ) × ℕ), 1 < S → MeasurableSet (shared c v bound P S e)

/-- Countably many moves of the cutoffs exhaust a chart of y, uniformly in the size. -/
def MovesExhaust : Prop := OnMoves fun x y _ c _ bound v => ∃ U : ℕ → (ℚ → ℚ) × ℕ,
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ᶠ j in atTop, markedLaw (y.primary.scale j)
    (chartSet c bound (y.primary.scale j) \ ⋃ i ∈ Finset.range K,
      shared c v bound (y.primary.scale j) (x.primary.scale j) (U i)) ≤ ε

/-- Passage to the limit, and the change of units. -/
def MoveLimit : Prop :=
  ∀ (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (F : LocalReaders) (L : BlockLimits Ω) (N : BlockLimits Ω') (r : ℝ),
    FreePair x y F L N r →
    (∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (bound : ℕ),
      Approximated x y F c b bound) → Rescaled x y L N r

theorem approximated_of (h2 : MovedCodes) (h3 : MoveDensity) (h4 : MoveBorel)
    (h5 : MovesExhaust) {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {F : LocalReaders} {L : BlockLimits Ω}
    {N : BlockLimits Ω'} {r : ℝ} (hp : FreePair x y F L N r) {c : FiniteChartCode}
    (hc : c.Separable) (b : Fin c.blocks) (bound : ℕ) : Approximated x y F c b bound := by
  obtain ⟨v, hv⟩ := goodBands_exist r hp.1
  obtain ⟨U, hU⟩ := h5 Ω Ω' x y F L N r hp c hc b bound v hv
  obtain ⟨Tx, hx⟩ := hp.2.2.2.1
  obtain ⟨Ty, hy⟩ := hp.2.2.2.2
  let μ : ℕ → Measure Marked := fun j => markedLaw (y.primary.scale j)
  let S : ℕ → ℕ → Set Marked := fun j k => shared c v bound (y.primary.scale j) (x.primary.scale j) (U k)
  let A : ℕ → ℕ → Set Marked := fun j k =>
    newShared c v bound (y.primary.scale j) (x.primary.scale j) U k
  let ry : ℕ → Marked → LocalRead := fun j =>
    readAt ⟨c,b⟩ (y.primary.scale j) (y.primary.scale j) (F j c b)
  let good : ℕ → Prop := fun k => ¬ Tendsto (fun j => μ j (S j k)) atTop (𝓝 0)
  -- the data of each move; a move without mass gets the density zero
  have hdata : ∀ k, ∃ (q : LocalChartType) (w : ℕ → Marked → ℝ≥0∞)
      (h : SurfaceInput × MosaicMarks → ℝ≥0∞),
      (q.1.Separable ∧ SameLocal q ⟨c,b⟩ ∧ Measurable h ∧
        (∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j z, w j z ≤ C) ∧ (∀ j, Measurable (w j)) ∧
        ∀ᵐ z ∂limitChartMeasure x.primary q.1 bound,
          Tendsto (fun j => w j (x.primary.finite j z.1,z.2)) atTop (𝓝 (h (markedInput x z)))) ∧
      ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ j in atTop, ∃ η : Measure LocalRead, η univ ≤ δ ∧
        ((μ j).restrict (A j k)).map (ry j) = (((markedLaw (x.primary.scale j)).restrict
          (chartSet q.1 bound (x.primary.scale j))).withDensity (w j)).map
            (readAt q (x.primary.scale j) (y.primary.scale j) (F j q.1 q.2)) + η := by
    intro k
    by_cases hk : good k
    · obtain ⟨hs, hl⟩ := h2 Ω Ω' x y F L N r hp c hc b bound v hv (U k) hk
      obtain ⟨w, h, a1, a2, a3, a4, a5⟩ := h3 Ω Ω' x y F L N r hp c hc b bound v hv U k hs hl
      refine ⟨⟨moveCode (U k).1 v c,b⟩, w, h, ⟨hs, hl, a1, a2, a3, a4⟩, fun δ _ => ?_⟩
      filter_upwards [a5] with j hj
      exact ⟨0, by simp, by rw [add_zero]; exact hj⟩
    · refine ⟨⟨c,b⟩, fun _ _ => 0, fun _ => 0, ⟨hc, P596.sameLocal_refl _, measurable_const,
        ⟨0, by simp, fun _ _ => le_rfl⟩, fun _ => measurable_const,
        ae_of_all _ fun _ => tendsto_const_nhds⟩, fun δ hδ => ?_⟩
      have ht : Tendsto (fun j => μ j (S j k)) atTop (𝓝 0) := not_not.1 hk
      filter_upwards [ht.eventually (gt_mem_nhds hδ),
        (P597.surface_scale_tendsto .free y hy.1).eventually_gt_atTop 1] with j hj py
      refine ⟨((μ j).restrict (A j k)).map (ry j), ?_, by simp⟩
      have mry : Measurable (ry j) := (h4 c bound _ py).2.1 b _ (hy.2.2.2.1 j c b)
      rw [Measure.map_apply mry .univ, preimage_univ, Measure.restrict_apply_univ]
      exact (measure_mono sdiff_subset).trans hj.le
  choose q w h hd hθ using hdata
  refine ⟨q, w, h, hd, fun ε hε => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hU (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨K₀, fun K hK => ?_⟩
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ K * δ ≤ ε / 2 := by
    refine ⟨ε / 2 / (K + 1), ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by finiteness), ?_⟩
    calc (K : ℝ≥0∞) * (ε / 2 / (K + 1)) ≤ (K + 1) * (ε / 2 / (K + 1)) := by gcongr; exact le_self_add
      _ ≤ ε / 2 := ENNReal.mul_div_le
  have hall : ∀ᶠ j in atTop, ∀ k ∈ Finset.range K, ∃ η : Measure LocalRead, η univ ≤ δ ∧
        ((μ j).restrict (A j k)).map (ry j) = (((markedLaw (x.primary.scale j)).restrict
          (chartSet (q k).1 bound (x.primary.scale j))).withDensity (w k j)).map
            (readAt (q k) (x.primary.scale j) (y.primary.scale j) (F j (q k).1 (q k).2)) + η :=
    (Finset.eventually_all _).2 fun k _ => hθ k δ hδ
  have sx := P597.surface_scale_tendsto .free x hx.1
  have sy := P597.surface_scale_tendsto .free y hy.1
  filter_upwards [hall, hK₀, sx.eventually_gt_atTop 1, sy.eventually_gt_atTop 1] with j hj h0 px py
  choose! η hη hηe using hj
  obtain ⟨mc, mr, ms⟩ := h4 c bound _ py
  have mS : ∀ k, MeasurableSet (S j k) := fun k => ms v _ (U k) px
  have mA : ∀ k, MeasurableSet (A j k) := fun k =>
    (mS k).diff (Finset.measurableSet_biUnion _ fun i _ => mS i)
  have mry : Measurable (ry j) := mr b _ (hy.2.2.2.1 j c b)
  let R : Set Marked := chartSet c bound (y.primary.scale j) \ ⋃ i ∈ Finset.range K, S j i
  have mR : MeasurableSet R := mc.diff (Finset.measurableSet_biUnion _ fun i _ => mS i)
  have hSc : ∀ k, S j k ⊆ chartSet c bound (y.primary.scale j) := fun k z hz => hz.1
  have hAS : ∀ k, A j k ⊆ S j k := fun k => sdiff_subset
  have hUA : ∀ n : ℕ, (⋃ i ∈ Finset.range n, A j i) = ⋃ i ∈ Finset.range n, S j i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.set_biUnion_insert, ih]
      exact sdiff_union_self
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K)) (A j) := by
    have hlt : ∀ i k, i < k → Disjoint (A j i) (A j k) := fun i k hik =>
      disjoint_left.2 fun z hz hz' => hz'.2 (mem_biUnion (by simpa using hik) (hAS i hz))
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with h' | h'
    · exact hlt i k h'
    · exact (hlt k i h').symm
  have hsplit : (μ j).restrict (chartSet c bound (y.primary.scale j)) =
      (∑ k ∈ Finset.range K, (μ j).restrict (A j k)) + (μ j).restrict R := by
    have e1 : chartSet c bound (y.primary.scale j) = (⋃ i ∈ Finset.range K, A j i) ∪ R := by
      rw [hUA, union_sdiff_cancel]
      exact iUnion₂_subset fun i _ => hSc i
    have e2 : Disjoint (⋃ i ∈ Finset.range K, A j i) R := by
      rw [hUA]; exact disjoint_sdiff_right
    conv_lhs => rw [e1]
    rw [Measure.restrict_union e2 mR, Measure.restrict_biUnion_finset hdisj mA,
      Measure.sum_fintype, Finset.sum_coe_sort (Finset.range K) fun k => (μ j).restrict (A j k)]
  refine ⟨(∑ k ∈ Finset.range K, η k) + ((μ j).restrict R).map (ry j), ?_, ?_⟩
  · have e1 : (((μ j).restrict R).map (ry j)) univ ≤ ε / 2 := by
      rw [Measure.map_apply mry .univ, preimage_univ, Measure.restrict_apply_univ]
      refine (measure_mono ?_).trans h0
      refine sdiff_subset_sdiff_right ?_
      exact biUnion_subset_biUnion_left fun i hi => by
        simp only [Finset.coe_range, mem_Iio] at hi ⊢
        exact lt_of_lt_of_le hi hK
    have e2 : (∑ k ∈ Finset.range K, η k) univ ≤ ε / 2 := by
      rw [Measure.finsetSum_apply]
      refine (Finset.sum_le_sum fun k hk => hη k hk).trans ?_
      simpa using hδK
    rw [Measure.add_apply]
    exact (add_le_add e2 e1).trans (ENNReal.add_halves ε).le
  · change ((μ j).restrict (chartSet c bound (y.primary.scale j))).map (ry j) = _
    rw [hsplit, Measure.map_add _ _ mry, ← Measure.mapₗ_apply_of_measurable mry, map_sum]
    simp only [Measure.mapₗ_apply_of_measurable mry]
    rw [Finset.sum_congr rfl fun k hk => hηe k hk, Finset.sum_add_distrib, add_assoc]

end CriticalFK.P887
