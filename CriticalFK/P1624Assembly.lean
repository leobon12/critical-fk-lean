import CriticalFK.P1624Route

/-! P1624: the entries of a block from the pieces: areas, perimeters, routes, orders, rows. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1624
open I01 P701

theorem positive_of_names {n m : Unit ⊕ S12.PrimaryNode} (h : n.map id nodeNames = m.map id nodeNames) :
    nodePositive n ↔ nodePositive m := by
  rcases n with u | v <;> rcases m with w | w <;> simp only [Sum.map_inl, Sum.map_inr, reduceCtorEq] at h
  · rfl
  · have h' := congrArg (fun k : S12.PrimaryNode => k.2.1) (Sum.inr.inj h)
    exact iff_of_eq (congrArg (· = true) h')

theorem node_ext {v w : S12.PrimaryNode} {t : ℝ} (hn : nodeNames w = nodeNames v)
    (hl : w.2.2.2.2.1 = v.2.2.2.2.1 / ENNReal.ofReal t)
    (ha : w.2.2.2.2.2.1 = v.2.2.2.2.2.1 / ENNReal.ofReal (t ^ 2))
    (hp : w.2.2.2.2.2.2.1 = convertPath t v.2.2.2.2.2.2.1) : w = convertNode t v := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := w
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩ := v
  simp only [nodeNames, Prod.mk.injEq, true_and] at hn
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hn
  simp only at hl ha hp
  rw [hl, ha, hp]
  rfl

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {c : FiniteChartCode} {b : Fin c.blocks}
  {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

theorem trees_of (ht : 0 < t) {C : ℝ} {G : S12.PrimaryNode → EuclideanSpace ℝ (Fin 2)} (hn : SameNames L N c b q)
    (hA : SameAreas x y L N t c b q) (hP : SamePerimeters x y L N t c b q) (hx : NodesAreRoutes C G x L c b q.1)
    (hy : NodesAreRoutes C G y N c b q.2) (ho : SameNodeOrder x y L N t c b q) : SameTrees x y L N t c b q := by
  intro i
  funext a
  have hna : ∀ a, (trees N c b q.2 i a).map id nodeNames = (trees L c b q.1 i a).map id nodeNames := hn.2 i
  have h := hna a
  change _ = (trees L c b q.1 i a).map id (convertNode t)
  rcases hv : trees L c b q.1 i a with u | v
  · rw [hv] at h
    rcases hw : trees N c b q.2 i a with u' | w
    · rfl
    · rw [hw] at h; exact absurd h (by simp)
  rcases hw : trees N c b q.2 i a with u' | w
  · rw [hw, hv] at h; exact absurd h (by simp)
  rw [hw, hv] at h
  have hnm : nodeNames w = nodeNames v := Sum.inr.inj h
  obtain ⟨ζ, τ, σ, hl, hr, h0⟩ := hx i a v hv
  obtain ⟨ζ', τ', σ', hl', hr', h0'⟩ := hy i a w hw
  have hpa := hP i a
  rw [hv, hw] at hpa
  have hstart : nodePath (.inr w) 0 = t⁻¹ • nodePath (.inr v) 0 := by
    rw [h0', h0, hnm, hpa, smul_smul]; congr 1; ring
  have hor := ho i a C C ζ ζ' τ τ' σ σ' (by rw [hv]; exact hr) (by rw [hw]; exact hr')
  obtain ⟨h1, h2⟩ := route_convert ht hr hr' (fun k _ => positive_of_names (hna (a ++ [k])))
    (fun k _ => hP i (a ++ [k])) hor hstart
  change Sum.inr w = Sum.inr (convertNode t v)
  congr 1
  refine node_ext hnm ?_ ?_ h2
  · have h3 : ζ = t.toNNReal * ζ' := NNReal.coe_injective (by rw [NNReal.coe_mul, Real.coe_toNNReal _ ht.le, h1])
    have hT : (t.toNNReal : ℝ≥0∞) ≠ 0 := by simpa using ht
    rw [hl, hl', h3, ENNReal.ofReal, ENNReal.coe_mul, mul_comm, ENNReal.mul_div_cancel_right hT ENNReal.coe_ne_top]
  · have := hA i a
    rw [hv, hw] at this
    exact this

theorem sweeps_of (ht : 0 < t) {C : ℝ} (hn : SameNames L N c b q) (hP : SamePerimeters x y L N t c b q)
    (hx : SweepsAreRoutes C x L c b q.1) (hy : SweepsAreRoutes C y N c b q.2)
    (ho : SameSweepOrder x y L N t c b q) : SameSweeps x y L N t c b q := by
  intro i hi
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hi
  obtain ⟨ζ, τ, σ, hl, hr, h0⟩ := hx k i hk
  obtain ⟨ζ', τ', σ', hl', hr', h0'⟩ := hy k i hk
  obtain ⟨he, hor⟩ := ho k i hk
  have hor := hor C C ζ ζ' τ τ' σ σ' hr hr'
  rw [he] at hr'
  obtain ⟨h1, h2⟩ := route_convert ht hr hr' (fun j _ => positive_of_names (hn.2 j []))
    (fun j _ => hP j []) hor (by rw [h0, h0', smul_zero])
  refine ⟨?_, h2⟩
  rw [hl, hl', h1]; field_simp

theorem emptyPath_convert (ht : 0 < t) : convertPath t (stepWordPath 0 []) = stepWordPath 0 [] := by
  apply GMCTilings.CadlagPath.ext
  funext s
  rw [P597.convertPath_apply t ht]
  ext i; fin_cases i <;> simp [stepWordPath, GMCTilings.stepPath, F05.peelingTime]

/-- The list of numbers in `scaleParameter`. -/
def blockValues (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartScales) : List ℝ :=
  (List.ofFn fun i : Fin (c.dim b) => rowValue c s c.rows[b][i]) ++ (compiledLayout c b).sweeps.map s.2.1 ++
    (compiledLayout c b).chunks.map fun j => rowValue c s (.outer j)

theorem parameter_of (ht : 0 < t) (hS : SameSweeps x y L N t c b q) (hC : SameChunks x y L N t c b q)
    (hR : ∀ i : Fin (c.dim b), (∀ j, c.rows[b][i] ≠ .outer j) →
      rowValue c (N.cut c q.2).1 c.rows[b][i] = rowValue c (L.cut c q.1).1 c.rows[b][i] / t) :
    scaleParameter c b (N.cut c q.2).1 = convertParameter t (scaleParameter c b (L.cut c q.1).1) := by
  have hrow : ∀ i : Fin (c.dim b), rowValue c (N.cut c q.2).1 c.rows[b][i] =
      rowValue c (L.cut c q.1).1 c.rows[b][i] / t := fun i => by
    by_cases h : ∃ j, c.rows[b][i] = .outer j
    · obtain ⟨j, hj⟩ := h
      rw [hj]
      exact hC j (hj ▸ List.getElem_mem i.isLt)
    · exact hR i (not_exists.1 h)
  refine Prod.ext ?_ ?_
  · funext i
    change (blockValues c b (N.cut c q.2).1)[i]?.getD 0 = (blockValues c b (L.cut c q.1).1)[i]?.getD 0 / t
    have hv : blockValues c b (N.cut c q.2).1 = (blockValues c b (L.cut c q.1).1).map (· / t) := by
      unfold blockValues
      rw [List.map_append, List.map_append, List.map_ofFn, List.map_map, List.map_map]
      congr 1
      · congr 1
        · exact congrArg List.ofFn (funext hrow)
        · exact List.map_congr_left fun i hi => (hS i hi).1
      · refine List.map_congr_left fun j hj => hC _ ?_
        obtain ⟨j', hj', hm⟩ := List.mem_flatMap.1 hj
        rw [List.mem_singleton.1 hm]
        have h := of_decide_eq_true (List.mem_filter.1 hj').2
        exact (Finset.mem_filter.1 h).2
    rw [hv, List.getElem?_map]
    cases (blockValues c b (L.cut c q.1).1)[i]? <;> simp
  · funext k
    change (match (compiledLayout c b).sweeps[k]? with
      | some i => (N.cut c q.2).1.2.2 i | none => stepWordPath 0 []) =
      convertPath t (match (compiledLayout c b).sweeps[k]? with
      | some i => (L.cut c q.1).1.2.2 i | none => stepWordPath 0 [])
    rcases h : (compiledLayout c b).sweeps[k]? with _ | i
    · exact (emptyPath_convert ht).symm
    · exact (hS i (List.mem_of_getElem? h)).2

theorem entries_of (ht : 0 < t) {C C' : ℝ} {G : S12.PrimaryNode → EuclideanSpace ℝ (Fin 2)}
    (hn : SameNames L N c b q) (hA : SameAreas x y L N t c b q) (hP : SamePerimeters x y L N t c b q)
    (hx : NodesAreRoutes C G x L c b q.1) (hy : NodesAreRoutes C G y N c b q.2)
    (ho : SameNodeOrder x y L N t c b q) (hsx : SweepsAreRoutes C' x L c b q.1)
    (hsy : SweepsAreRoutes C' y N c b q.2) (hso : SameSweepOrder x y L N t c b q)
    (hC : SameChunks x y L N t c b q) (hR : SameRows x y L N t c b q) : SameEntries t L N c b q := by
  have hT := trees_of ht hn hA hP hx hy ho
  have hS := sweeps_of ht hn hP hsx hsy hso
  exact Prod.ext (parameter_of (x := x) (y := y) ht hS hC (hR hT hS hC)) (Prod.ext hn.1 (funext hT))

end

/-- What holds on almost every stable chart holds along a map q whose law is absolutely continuous. -/
theorem along {S : SurfaceStatement} (hS : OnSurfaces S) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T F L)
    {A : Type} [MeasurableSpace A] {μ : Measure A} {q : A → Ω × MosaicMarks} (hq : Measurable q)
    (h : μ.map q ≪ x.primary.law.prod mosaicMarkLaw) :
    ∀ᵐ i ∂μ, ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
      q i ∈ (⋃ bound, stableChartEvent x.primary c bound) → ∀ b, S x L c b (q i) := by
  refine ae_of_ae_map (p := fun s => ∀ c : FiniteChartCode, c.Separable → c.HasReservoir →
    s ∈ (⋃ bound, stableChartEvent x.primary c bound) → ∀ b, S x L c b s) hq.aemeasurable (h.ae_le ?_)
  refine ae_all_iff.2 fun c => ?_
  by_cases h1 : c.Separable
  · by_cases h2 : c.HasReservoir
    · filter_upwards [ae_imp_of_ae_restrict (hS κ Ω x T F L hx c h1 h2)] with s hs _ _ hm
      exact hs hm
    · exact ae_of_all _ fun s _ h => absurd h h2
  · exact ae_of_all _ fun s h => absurd h h1

end CriticalFK.P1624
