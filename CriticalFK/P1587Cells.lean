import CriticalFK.P1587Places
import CriticalFK.P1587Limit
import CriticalFK.P1374Cells

/-! P1587: the core of a caller lies in the limit of its finite cells. Late descendants have small cells in the limit
(`S12.L7_2_mesh_exact`), and the finite cells are near them (`PrimaryCellComparison`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1587
open I01 S48

theorem side_address (a : S12.Address) : ∃ s l, a = sideAddress s l := by
  rcases a with _ | ⟨_ | i,l⟩
  · exact ⟨false,[],rfl⟩
  · exact ⟨true,l,rfl⟩
  · exact ⟨false,i :: l,rfl⟩

theorem side_below (s : Bool) (l e : List ℕ) :
    P598.below' (sideAddress s l) e = sideAddress s (l ++ e) := by
  cases s <;> cases l <;> cases e <;> simp [P598.below', sideAddress]

variable {Ω : Type} [MeasurableSpace Ω]

theorem cell_below (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (a e : S12.Address) :
    finitePrimaryCell p ω j (P598.below' a e) ⊆ finitePrimaryCell p ω j a := by
  obtain ⟨s,l,rfl⟩ := side_address a
  rw [side_below]
  unfold finitePrimaryCell
  cases hd : finiteCaller (p.finite j ω) (sideAddress s (l ++ e)) with
  | none => exact empty_subset _
  | some d =>
    cases hc : finiteCaller (p.finite j ω) (sideAddress s l) with
    | none =>
      exfalso
      have h := P560.finiteCaller_below (p.finite j ω) (sideAddress s l) e
      rw [below_eq, side_below, hd, hc] at h
      cases h
    | some c => exact image_mono (P1374.cell_descend hc hd)

/-- The cell of a descendant, from the caller. -/
theorem descend_cell (p : PrimaryData Ω) (ω : Ω) (j : ℕ) {a : S12.Address} (e : S12.Address)
    {d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} (hd : finiteCaller (p.finite j ω) a = some d) :
    p.placement ω j '' ((descendCaller (p.finite j ω).2.1 d e).map (·.disk.cell)).getD ∅ =
      finitePrimaryCell p ω j (P598.below' a e) := by
  have h := P560.finiteCaller_below (p.finite j ω) a e
  rw [below_eq, hd, Option.bind_some] at h
  unfold finitePrimaryCell
  rw [h]
  cases descendCaller (p.finite j ω).2.1 d e with
  | none => exact image_empty _
  | some c => rfl

/-- The reading of the places gives back the closure. -/
theorem placed_closure (x : RawSurfaceData Ω) (ω : Ω) (a : S12.Address) :
    P598.placed (surfaceInput x ω) a = closure ((x.primary.limit ω).cell a) := by
  ext z
  rw [mem_closure_iff]
  have h (i : ℕ) : (surfaceInput x ω).2.2 a i = true ↔ ((x.primary.limit ω).cell a ∩ ballUnion i).Nonempty := by
    simp only [surfaceInput, embeddedPart, placedCells, primaryPlaces, decide_eq_true_eq]
  constructor
  · intro hz U hU hzU
    obtain ⟨l,hl,hl'⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hU (singleton_subset_iff.2 hzU)
    obtain ⟨y,hy,hy'⟩ := (h l).1 (hz l (hl rfl))
    exact ⟨y,hl' hy',hy⟩
  · intro hz i hi
    obtain ⟨y,hy,hy'⟩ := hz _ (P591.ballUnion_open i) hi
    exact (h i).2 ⟨y,hy',hy⟩

/-- Present nodes have finite callers from some size on. -/
theorem caller_ev {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}
    (hv : (p.limit ω).tree a = .inr v)
    (h : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    ∀ᶠ j in atTop, ∃ d, finiteCaller (p.finite j ω) a = some d := by
  rw [hv] at h
  filter_upwards [h (isOpen_range_inr.mem_nhds (mem_range_self v))] with j hj
  obtain ⟨w,hw⟩ := hj
  cases hd : finiteCaller (p.finite j ω) a with
  | none => simp [finitePrimary, hd] at hw
  | some d => exact ⟨d,rfl⟩

theorem below_injective (a : S12.Address) : Function.Injective (P598.below' a) := by
  obtain ⟨s,l,rfl⟩ := side_address a
  intro e e' h
  rw [side_below, side_below] at h
  cases s
  · cases l <;> cases e <;> cases e' <;> simp_all [sideAddress]
  · simpa [sideAddress] using h

/-- **Every point of the core is a limit of points of the finite cells, along all sizes.** -/
theorem core_fill {x : RawSurfaceData Ω} (hp : IsPrimaryExtraction x.primary) :
    ∀ᵐ ω ∂x.primary.law, ∀ a, ∀ z ∈ rawCore (surfaceInput x ω) a, ∀ ε > 0,
      ∀ᶠ j in atTop, ∃ w ∈ finitePrimaryCell x.primary ω j a, dist z w < ε := by
  obtain ⟨-,-,-,-,hm,-,hc,hl,-⟩ := hp
  filter_upwards [hm,hc,hl] with ω hm hc hl a z hz ε hε
  obtain ⟨A,hA⟩ := hm (ε/4) (by positivity)
  -- late descendants are not in A
  have hfin : {e : S12.Address | P598.below' a e ∈ A}.Finite :=
    (A.finite_toSet).preimage (below_injective a).injOn
  obtain ⟨n,hn⟩ := (hfin.image (Encodable.encode (α := S12.Address))).bddAbove
  obtain ⟨w,hw,hzw⟩ := Metric.mem_closure_iff.1 (mem_iInter.1 hz (n+1)) (ε/4) (by positivity)
  obtain ⟨e,⟨he,hs⟩,hwe⟩ := mem_iUnion₂.1 hw
  rw [placed_closure] at hwe
  obtain ⟨y,hy,hwy⟩ := Metric.mem_closure_iff.1 hwe (ε/4) (by positivity)
  have hnode : ∃ v, (x.primary.limit ω).tree (P598.below' a e) = .inr v := by
    unfold P598.nodeAt at hs
    change (match (x.primary.limit ω).tree (P598.below' a e) with | .inl _ => none | .inr p => some p).isSome = true at hs
    cases h : (x.primary.limit ω).tree (P598.below' a e) with
    | inl u => simp [h] at hs
    | inr v => exact ⟨v,rfl⟩
  have hnA : P598.below' a e ∉ A := fun h => by
    have := hn (mem_image_of_mem _ (show e ∈ {e : S12.Address | P598.below' a e ∈ A} from h))
    omega
  have hsmall := hA (P598.below' a e) ⟨hnA,hnode⟩
  obtain ⟨v,hv⟩ := hnode
  filter_upwards [hc.1 (P598.below' a e) (ε/4) (by positivity),
    caller_ev hv (hl (P598.below' a e)).2.2.2] with j hj1 hj2
  obtain ⟨d,hd⟩ := hj2
  obtain ⟨q,hq⟩ := P1374.cell_nonempty d.disk
  have hq' : x.primary.placement ω j q ∈ finitePrimaryCell x.primary ω j (P598.below' a e) := by
    unfold finitePrimaryCell; rw [hd]; exact mem_image_of_mem _ hq
  obtain ⟨u,hu,hqu⟩ := hj1 _ hq'
  refine ⟨_,cell_below _ _ _ _ _ hq',?_⟩
  have h1 := hsmall y hy u hu
  calc dist z _ ≤ dist z w + dist w y + dist y u + dist u _ := by
        have := dist_triangle4 z w y u
        have := dist_triangle z u (x.primary.placement ω j q)
        linarith
    _ < ε := by rw [dist_comm u]; linarith

/-- **Half of the comparison: the core is in the limit of the finite cells.** -/
theorem core_subset {x : RawSurfaceData Ω} (hp : IsPrimaryExtraction x.primary) :
    ∀ᵐ ω ∂x.primary.law, ∀ a, rawCore (surfaceInput x ω) a ⊆
      spatialUpperLimit fun j => finitePrimaryCell x.primary ω j a := by
  filter_upwards [core_fill hp] with ω h a z hz
  refine mem_iInter.2 fun k => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨j,⟨w,hw,hd⟩,hj⟩ := ((h a z hz ε hε).and (eventually_ge_atTop k)).exists
  exact ⟨w,mem_iUnion₂.2 ⟨j,hj,hw⟩,hd⟩

end CriticalFK.P1587
#print axioms CriticalFK.P1587.core_subset
