import CriticalFK.P1998Defs

/-! P1998: the entries of the block of y from those of its twin in x (the proof of `P1624Assembly` with two charts). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1998
open I01 P701 P1622 P1624

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
  {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} {e e' : LocalChartType} {q : (Ω × MosaicMarks) × (Ω' × MosaicMarks)}

theorem trees_of (ht : 0 < t) {C : ℝ} {G : S12.PrimaryNode → EuclideanSpace ℝ (Fin 2)} (hn : TwinNames L N e e' q)
    (hA : TwinAreas x y L N t e e' q) (hP : TwinPerimeters x y L N t e e' q) (hx : NodesAreRoutes C G x L e.1 e.2 q.1)
    (hy : NodesAreRoutes C G y N e'.1 e'.2 q.2) (ho : TwinNodeOrder x y L N t e e' q) : TwinTrees x y L N t e e' q := by
  intro i
  funext a
  have hna : ∀ a, (trees N e'.1 e'.2 q.2 i a).map id nodeNames = (trees L e.1 e.2 q.1 i a).map id nodeNames := hn.2 i
  have h := hna a
  change _ = (trees L e.1 e.2 q.1 i a).map id (convertNode t)
  rcases hv : trees L e.1 e.2 q.1 i a with u | v
  · rw [hv] at h
    rcases hw : trees N e'.1 e'.2 q.2 i a with u' | w
    · rfl
    · rw [hw] at h; exact absurd h (by simp)
  rcases hw : trees N e'.1 e'.2 q.2 i a with u' | w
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

theorem sweeps_of (ht : 0 < t) {C : ℝ} (hn : TwinNames L N e e' q) (hP : TwinPerimeters x y L N t e e' q)
    (hx : SweepsAreRoutes C x L e.1 e.2 q.1) (hy : SweepsAreRoutes C y N e'.1 e'.2 q.2)
    (ho : TwinSweepOrder x y L N t e e' q) : TwinSweeps x y L N t e e' q := by
  intro k i i' hk hk'
  obtain ⟨ζ, τ, σ, hl, hr, h0⟩ := hx k i hk
  obtain ⟨ζ', τ', σ', hl', hr', h0'⟩ := hy k i' hk'
  obtain ⟨he, hor⟩ := ho k i i' hk hk'
  have hor := hor C C ζ ζ' τ τ' σ σ' hr hr'
  rw [he] at hr'
  obtain ⟨h1, h2⟩ := route_convert ht hr hr' (fun j _ => positive_of_names (hn.2 j []))
    (fun j _ => hP j []) hor (by rw [h0, h0', smul_zero])
  refine ⟨?_, h2⟩
  rw [hl, hl', h1]; field_simp

/-- Two lists of one length whose members correspond by position. -/
theorem map_twin {A B C : Type} {l : List A} {l' : List B} {f : A → C} {g : B → C} (hl : l'.length = l.length)
    (h : ∀ (k : ℕ) (a : A) (b : B), l[k]? = some a → l'[k]? = some b → g b = f a) : l'.map g = l.map f := by
  refine List.ext_getElem (by simp [hl]) fun k h1 h2 => ?_
  simp only [List.length_map] at h1 h2
  rw [List.getElem_map, List.getElem_map]
  exact h k _ _ (List.getElem?_eq_getElem h2) (List.getElem?_eq_getElem h1)

theorem parameter_of (ht : 0 < t) (hs : SameLocal e e') (hS : TwinSweeps x y L N t e e' q) (hC : TwinChunks x y L N t e e' q)
    (hR : ∀ (k : ℕ) r r', e.1.rows[e.2][k]? = some r → e'.1.rows[e'.2][k]? = some r' → (∀ j, r ≠ SlotRowQuery.outer j) →
      rowValue e'.1 (N.cut e'.1 q.2).1 r' = rowValue e.1 (L.cut e.1 q.1).1 r / t) :
    scaleParameter e'.1 e'.2 (N.cut e'.1 q.2).1 = convertParameter t (scaleParameter e.1 e.2 (L.cut e.1 q.1).1) := by
  obtain ⟨-, -, h2, h3, h4, -, -⟩ := hs
  have hlen : (e'.1.rows[e'.2]).length = (e.1.rows[e.2]).length := by have := congrArg List.length h2; simpa using this.symm
  have hrow : (e'.1.rows[e'.2]).map (rowValue e'.1 (N.cut e'.1 q.2).1) = (e.1.rows[e.2]).map fun r => rowValue e.1 (L.cut e.1 q.1).1 r / t := by
    refine map_twin hlen fun k r r' hr hr' => ?_
    by_cases h : ∃ j, r = .outer j
    · obtain ⟨j, rfl⟩ := h
      have h5 := congrArg (fun l => l[k]?) h2
      simp only [List.getElem?_map, hr, hr', Option.map_some] at h5
      have h6 : ∃ j', r' = .outer j' := by
        have h7 := Option.some.inj h5
        cases r' <;> simp only [localRow, reduceCtorEq] at h7
        exact ⟨_, rfl⟩
      obtain ⟨j', rfl⟩ := h6
      exact hC.1 k j j' hr hr'
    · exact hR k r r' hr hr' (not_exists.1 h)
  have ofFn : ∀ (c : FiniteChartCode) (b : Fin c.blocks) (f : SlotRowQuery → ℝ), (List.ofFn fun i : Fin (c.dim b) => f c.rows[b][i]) = (c.rows[b]).map f := fun c b f => by
    refine List.ext_getElem (by simp [FiniteChartCode.dim]) fun k h1 h2 => ?_
    simp
  refine Prod.ext ?_ ?_
  · funext i
    change (blockValues e'.1 e'.2 (N.cut e'.1 q.2).1)[i]?.getD 0 = (blockValues e.1 e.2 (L.cut e.1 q.1).1)[i]?.getD 0 / t
    have hv : blockValues e'.1 e'.2 (N.cut e'.1 q.2).1 = (blockValues e.1 e.2 (L.cut e.1 q.1).1).map (· / t) := by
      unfold blockValues
      rw [ofFn, ofFn, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map]
      congr 1
      · congr 1
        exact map_twin h3.symm fun k a b ha hb => (hS k a b ha hb).1
      · have hv : ∀ {n : ℕ} (l : List (Fin n)), (do let a ← l; pure (a : ℕ)) = l.map (·.val) := fun l => by
          induction l with
          | nil => rfl
          | cons a l ih => exact congrArg (a.val :: ·) ih
        rw [hv, hv, List.map_map, List.map_map]
        exact map_twin h4.symm fun k a b ha hb => hC.2 k a b ha hb
    rw [hv, List.getElem?_map]
    cases (blockValues e.1 e.2 (L.cut e.1 q.1).1)[i]? <;> simp
  · funext k
    change (match (compiledLayout e'.1 e'.2).sweeps[k]? with
      | some i => (N.cut e'.1 q.2).1.2.2 i | none => stepWordPath 0 []) =
      convertPath t (match (compiledLayout e.1 e.2).sweeps[k]? with
      | some i => (L.cut e.1 q.1).1.2.2 i | none => stepWordPath 0 [])
    rcases h : (compiledLayout e.1 e.2).sweeps[k]? with _ | i
    · have h' : (compiledLayout e'.1 e'.2).sweeps[k]? = none := List.getElem?_eq_none (h3 ▸ List.getElem?_eq_none_iff.1 h)
      rw [h']; exact (emptyPath_convert ht).symm
    · have h5 : k < (compiledLayout e'.1 e'.2).sweeps.length := h3 ▸ (List.getElem?_eq_some_iff.1 h).1
      rw [List.getElem?_eq_getElem h5]
      exact (hS k i _ h (List.getElem?_eq_getElem h5)).2

theorem values_of (ht : 0 < t) {C C' : ℝ} {G : S12.PrimaryNode → EuclideanSpace ℝ (Fin 2)} (hs : SameLocal e e')
    (hn : TwinNames L N e e' q) (hA : TwinAreas x y L N t e e' q) (hP : TwinPerimeters x y L N t e e' q)
    (hx : NodesAreRoutes C G x L e.1 e.2 q.1) (hy : NodesAreRoutes C G y N e'.1 e'.2 q.2)
    (ho : TwinNodeOrder x y L N t e e' q) (hsx : SweepsAreRoutes C' x L e.1 e.2 q.1)
    (hsy : SweepsAreRoutes C' y N e'.1 e'.2 q.2) (hso : TwinSweepOrder x y L N t e e' q)
    (hC : TwinChunks x y L N t e e' q) (hR : TwinRows x y L N t e e' q) : TwinValues t L N e e' q := by
  have hT := trees_of ht hn hA hP hx hy ho
  have hS := sweeps_of ht hn hP hsx hsy hso
  exact Prod.ext (parameter_of (x := x) (y := y) ht hs hS hC (hR hT hS hC)) (Prod.ext hn.1 (funext hT))

end
end CriticalFK.P1998
