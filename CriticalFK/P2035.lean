import CriticalFK.P2035Pair

/-! P2035: **`P1550.Gap3`**: explorations which show their ends in a connected window by the same seeds fall into finitely many classes. The colour of an exploration is its class in one level K
which contains O, and the three marks of `P2035Pair`. The marks take finitely many values, because few callers are large (`P1815.cross_finite`, `P1815.root_finite`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open IGBlueprint hiding Wall Frame
open scoped ENNReal Classical Topology
namespace CriticalFK.P2035
open P1759 (level callerOf rootTrace LargeFinite)
open S11
open P1815 (srcMark crossPats rootPats)

/-- The pattern of the blue root caller is one of finitely many. -/
theorem root_among {w : P1868.Full} (h : P1550.Nice w) {L V O : Window} (hOL : points O ⊆ points L) :
    rootMark L V O w ∈ insert none (some '' (crossPats L V O w.2.1.1 ∪ rootPats L O w.2.1.1)) := by
  unfold rootMark
  split_ifs with hc
  · refine .inr ⟨_,?_,rfl⟩
    have e0 := root_front h
    obtain ⟨v,hv,e⟩ := root_mem h
    by_cases ht : rootTrace w.2.1.1 ⊆ onSphere O
    · obtain ⟨v',hv',e'⟩ := ht (e0 ▸ ⟨v,hv,rfl⟩ : pt v ∈ rootTrace w.2.1.1)
      obtain rfl : v' = v := OnePoint.coe_injective e'
      exact .inr ⟨ht,_,root_present h,P1815.touches_at hv (hOL hv'),e0.symm.subset,rfl⟩
    · obtain ⟨v',hv',e'⟩ := hc.resolve_right ht
      obtain rfl : v' = v := OnePoint.coe_injective (e'.trans e)
      have t := P1815.touches_at (L := V) hv hv'
      refine .inl ⟨_,root_present h,⟨t.1,t.2,fun hc => ht ?_⟩,rfl⟩
      rw [← e0]
      exact image_mono (frontier_subset_closure.trans hc)
  · exact .inl rfl

/-- **`P1550.Gap3`.** -/
theorem Gap3_of : CriticalFK.P1550.Gap3 := by
  intro N C hroom _ ω s S T R hn hf hA _ hs V O hVO hO _
  obtain ⟨K,hK⟩ := P1815.level_exhausts (a := .patch C) hroom hO
  obtain ⟨M,c,hc⟩ := hA K
  have hC : ∀ t, Copy N C K (S K) (T K) (R K) s (ω t) := fun t => ⟨hn t,hs t K⟩
  have hOL : points O ⊆ points (level (.patch C) K) := subset_closure.trans hK
  have hVO' : points V ⊆ points O := subset_closure.trans hVO.2
  have hLU : level (.patch C) K ≤ C := P1815.level_sub (.patch C) K
  have hFL : ∀ t t', restrictField (level (.patch C) K) (K13.frameOf (ω t)).1.1.1 = restrictField (level (.patch C) K) (K13.frameOf (ω t')).1.1.1 := fun t t' => by
    have e : restrictField C (K13.frameOf (ω t)).1.1.1 = restrictField C (K13.frameOf (ω t')).1.1.1 := congrArg Prod.fst (hf t t')
    rw [← MoT.S03S2.rest_rest hLU le_top (K13.frameOf (ω t)).1.1.1, ← MoT.S03S2.rest_rest hLU le_top (K13.frameOf (ω t')).1.1.1, e]
  have hLg : ∀ t, LargeFinite (level (.patch C) K) (ω t).2.1.1 := fun t => (hn t).typ.large (P1898.level_bounded (.patch C) K)
  have f1 : (⋃ t, crossPats (level (.patch C) K) V O (ω t).2.1.1).Finite := P1896.union_finite c (fun t => P1815.cross_finite (hLg t) hVO hOL) fun t t' e =>
    (P1815.cross_mono (hc t t' e) hOL hVO').antisymm (P1815.cross_mono (hc t' t e.symm) hOL hVO')
  have f2 : (⋃ t, rootPats (level (.patch C) K) O (ω t).2.1.1).Finite := P1896.union_finite c
    (fun t => P1815.root_finite (hLg t) (P1815.root_rim (hn t).typ (isRoot (hn t))).2.2) fun t t' e =>
      (P1815.root_mono (hc t t' e) hOL).antisymm (P1815.root_mono (hc t' t e.symm) hOL)
  refine P1896.classes_of_finite (fun t => (c t,srcMark (level (.patch C) K) V O (ω t),rootMark (level (.patch C) K) V O (ω t),decide ((ω t).2.2 ∈ onSphere V))) ?_ fun t t' e => ?_
  · refine (finite_univ.prod (f1.finite_subsets.prod (((f1.union f2).image some).insert none |>.prod finite_univ))).subset ?_
    rintro _ ⟨t,rfl⟩
    refine ⟨mem_univ _,?_,?_,mem_univ _⟩
    · rintro _ ⟨n,h1,h2,-,rfl⟩; exact mem_iUnion.2 ⟨t,n,h1,h2,rfl⟩
    · exact insert_subset_insert (image_mono (union_subset_union (subset_iUnion (fun t => crossPats (level (.patch C) K) V O (ω t).2.1.1) t)
        (subset_iUnion (fun t => rootPats (level (.patch C) K) O (ω t).2.1.1) t))) (root_among (hn t) hOL)
  · obtain ⟨a1,e⟩ := Prod.mk.inj e
    obtain ⟨a2,e⟩ := Prod.mk.inj e
    obtain ⟨a3,a4⟩ := Prod.mk.inj e
    exact pair_same (hC t) (hC t') hVO' hOL (hFL t t') (hc t t' a1) (hO.1.isBounded.subset subset_closure) a2 a3 (decide_eq_decide.1 a4)

end CriticalFK.P2035
#print axioms CriticalFK.P2035.Gap3_of
