import CriticalFK.P1815Pair

/-! P1815, part 15: **copies with the same seeds fall into finitely many classes** (`classes_same`): the marks of `P1815Pair` take finitely many values, because few callers are large. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open IGBlueprint hiding Wall Frame
open scoped ENNReal NNReal Classical Topology
namespace CriticalFK.P1815
open S15 P557 P701 P1602 I01
open P1759 (Spot Base level isPresent callerOf rootTrace rimLength Touches AgreeIn Partner Classes LargeFinite)
open S11
open P1896 (Typ)

/-- The levels exhaust the window of the spot. -/
theorem level_exhausts {a : Spot} (ha : LeavesRoom a.win) {O : Window} (hO : P598.Inside O a.win) : ∃ K, closure (points O) ⊆ points (level a K) := by
  cases a with
  | proto => obtain ⟨K,hK⟩ := P1759.inner_exhausts ha hO; exact ⟨K,hK K le_rfl⟩
  | patch U => obtain ⟨K,hK⟩ := P1759.inner_exhausts ha hO; exact ⟨K,hK K le_rfl⟩
  | shell c =>
    let O' : Window := ⟨P1898.simil c ⁻¹' points O,O.isOpen.preimage (P1898.simil c).continuous⟩
    have e : closure (points O') = P1898.simil c ⁻¹' closure (points O) := ((P1898.simil c).preimage_closure _).symm
    have hr := P1759.radius_pos c
    have h1 : P598.Inside O' P1602.protoWindow := by
      refine ⟨by rw [e]; exact (P1898.simil c).isCompact_preimage.2 hO.1,?_⟩
      rw [e]
      intro w hw
      obtain ⟨q1,q2⟩ : 1/2 * (P557.ringAt c).radius < ‖P1898.simil c w - (P557.ringAt c).center‖ ∧ ‖P1898.simil c w - (P557.ringAt c).center‖ < 3 * (P557.ringAt c).radius := hO.2 hw
      have e1 : P1898.simil c w - (P557.ringAt c).center = ((P557.ringAt c).radius : ℂ) * (w - 10) := by
        have e0 : shellShift c = (P557.ringAt c).center - (P557.ringAt c).radius * 10 := rfl
        rw [P1898.simil_apply, e0]; ring
      rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at q1 q2
      exact ⟨by nlinarith,by nlinarith⟩
    obtain ⟨K,hK⟩ := P1759.inner_exhausts protoWindow_room h1
    refine ⟨K,fun z hz => ?_⟩
    have h2 : (P1898.simil c).symm z ∈ closure (points O') := by rw [e, mem_preimage, Homeomorph.apply_symm_apply]; exact hz
    have h3 := P1898.level_eq (.shell c) K
    change z ∈ (level (.shell c) K : Set ℂ)
    rw [h3]
    exact ⟨_,hK K le_rfl h2,(P1898.simil c).apply_symm_apply z⟩

/-- Patterns of all callers which cross from V out of O. -/
def crossPats (L V O : Window) (b : Base) : Set CellPattern :=
  {p | ∃ n, isPresent b n ∧ CrossingCaller (callerOf b n) (points V) (points O) ∧ p = restrictCaller (callerOf b n) L []}
/-- Patterns of the callers whose rim contains the central loop, if this loop is in O. -/
def rootPats (L O : Window) (b : Base) : Set CellPattern :=
  {p | rootTrace b ⊆ onSphere O ∧ ∃ n, isPresent b n ∧ Touches b n L ∧ rootTrace b ⊆ pt '' frontier (points (callerOf b n).node.domain) ∧ p = restrictCaller (callerOf b n) L []}

theorem ediam_le {S : Set ℂ} {x y : ℂ} (hx : x ∈ closure S) (hy : y ∈ closure S) : edist x y ≤ Metric.ediam S := by
  have h := Metric.edist_le_ediam_of_mem hx hy
  rwa [Metric.ediam_closure] at h

section Finite
variable {b : Base} {L V O : Window} (hL : LargeFinite L b)
include hL

theorem cross_finite (hVO : P598.Inside V O) (hOL : points O ⊆ points L) : (crossPats L V O b).Finite := by
  obtain ⟨δ,hδ,h⟩ := hVO.1.exists_thickening_subset_open O.isOpen hVO.2
  have hVL : points V ⊆ points L := (subset_closure.trans hVO.2).trans hOL
  refine ((hL (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)).image fun n => restrictCaller (callerOf b n) L []).subset ?_
  rintro _ ⟨n,hn,hc,rfl⟩
  refine ⟨n,⟨hn,⟨hc.1.mono (inter_subset_inter_right _ hVL),hc.2.1.mono (inter_subset_inter_right _ hVL)⟩,?_⟩,rfl⟩
  obtain ⟨x,hx,hxV⟩ := hc.2.1
  obtain ⟨y,hy,hyO⟩ := not_subset.1 hc.2.2
  refine le_trans ?_ (ediam_le (subset_closure hx) hy)
  rw [edist_dist]
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => hyO (h ?_))
  exact Metric.mem_thickening_iff.2 ⟨x,subset_closure hxV,by rwa [dist_comm]⟩

theorem root_finite (ht : (rootTrace b).Nontrivial) : (rootPats L O b).Finite := by
  by_cases h : rootTrace b ⊆ onSphere O
  · obtain ⟨p,hp,q,hq,hpq⟩ := ht
    obtain ⟨x,-,rfl⟩ := h hp
    obtain ⟨y,-,rfl⟩ := h hq
    have hxy : x ≠ y := fun e => hpq (by rw [e])
    have mem : ∀ {S : Set ℂ} {z : ℂ}, (pt z : Sph) ∈ pt '' S → z ∈ S := fun {S z} hz => by
      obtain ⟨z',h1,h2⟩ := hz; rwa [← OnePoint.coe_injective h2]
    refine ((hL (edist x y) (edist_pos.2 hxy)).image fun n => restrictCaller (callerOf b n) L []).subset ?_
    rintro _ ⟨-,n,hn,hT,hs,rfl⟩
    exact ⟨n,⟨hn,hT,ediam_le (frontier_subset_closure (mem (hs hp))) (frontier_subset_closure (mem (hs hq)))⟩,rfl⟩
  · convert finite_empty
    exact eq_empty_of_forall_notMem fun p hp => h hp.1
end Finite

section Mono
variable {b b' : Base} {L V O : Window} {H : Base → Base → ℕ → ℕ → Prop} (h : AgreeIn L H b b') (hOL : points O ⊆ points L)
include h hOL

theorem cross_mono (hVO : points V ⊆ points O) : crossPats L V O b ⊆ crossPats L V O b' := by
  have hVL := hVO.trans hOL
  rintro _ ⟨n,hn,hc,rfl⟩
  obtain ⟨m,hm,hP,-⟩ := h.2.2 n hn ⟨hc.1.mono (inter_subset_inter_right _ hVL),hc.2.1.mono (inter_subset_inter_right _ hVL)⟩
  exact ⟨m,hm,cross_of hP hVL hOL hc,hP.1⟩

theorem root_mono : rootPats L O b ⊆ rootPats L O b' := by
  rintro _ ⟨hO,n,hn,hT,hs,rfl⟩
  have hOL' : onSphere O ⊆ onSphere L := image_mono hOL
  have e := h.2.1 (hO.trans hOL')
  obtain ⟨m,hm,hP,-⟩ := h.2.2 n hn hT
  refine ⟨e ▸ hO,m,hm,⟨touch_eq hP.1 Subset.rfl hT.1,dom_meet hP.1 Subset.rfl hT.2⟩,?_,hP.1⟩
  rw [← e]
  intro x hx
  obtain ⟨v,hv,rfl⟩ := hs hx
  obtain ⟨v',hv',e'⟩ := hOL' (hO hx)
  obtain rfl : v' = v := OnePoint.coe_injective e'
  exact ⟨v',front_eq hP.1 ⟨hv,hv'⟩,rfl⟩
end Mono

/-- The pattern of the blue root caller is one of finitely many. -/
theorem root_among {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} {σ : J₀ → ℝ} {w : P1868.Full} (C : Copy R N a σ w) {L V O : Window} (hOL : points O ⊆ points L) :
    rootMark R L V O w ∈ insert none (some '' (crossPats L V O w.2.1.1 ∪ rootPats L O w.2.1.1)) := by
  unfold rootMark
  split_ifs with h
  · refine .inr ⟨_,?_,rfl⟩
    have e0 : pt '' frontier (points (callerOf w.2.1.1 (R.rt w.2.1.1)).node.domain) = rootTrace w.2.1.1 := (root_rim C.nice.typ C.isRoot).2.1
    obtain ⟨v,hv,e⟩ := C.root_mem
    by_cases ht : rootTrace w.2.1.1 ⊆ onSphere O
    · obtain ⟨v',hv',e'⟩ := ht (e0 ▸ ⟨v,hv,rfl⟩ : pt v ∈ rootTrace w.2.1.1)
      obtain rfl : v' = v := OnePoint.coe_injective e'
      exact .inr ⟨ht,_,C.fits.root,touches_at hv (hOL hv'),e0.symm.subset,rfl⟩
    · obtain ⟨v',hv',e'⟩ := h.resolve_right ht
      obtain rfl : v' = v := OnePoint.coe_injective (e'.trans e)
      have t := touches_at (L := V) hv hv'
      refine .inl ⟨_,C.fits.root,⟨t.1,t.2,fun hc => ht ?_⟩,rfl⟩
      rw [← e0]
      exact image_mono (frontier_subset_closure.trans hc)
  · exact .inl rfl

/-- **Finitely many classes.** -/
theorem classes_same {R : Reader} {N : Spot → ℕ → Base → ℕ → ℕ} {a : Spot} (ha : LeavesRoom a.win) {σ : J₀ → ℝ} {ω : ℕ → P1868.Full} (hC : ∀ s, Copy R N a σ (ω s))
    (hF : ∀ s t, restrictField a.win (K13.frameOf (ω s)).1.1.1 = restrictField a.win (K13.frameOf (ω t)).1.1.1)
    (hA : ∀ K, Classes (fun u u' : P1759.Frame => AgreeIn (level a K) (fun b b' n m => ∀ k ≤ K, N a k b n = N a k b' m) u.2 u'.2) fun s => K13.frameOf (ω s))
    {V O : Window} (hVO : P598.Inside V O) (hO : P598.Inside O a.win) : Classes (fun w w' => K13.SameLocal V O w.2 w'.2) ω := by
  obtain ⟨K,hK⟩ := level_exhausts ha hO
  obtain ⟨M,c,hc⟩ := hA K
  have hOL : points O ⊆ points (level a K) := subset_closure.trans hK
  have hVO' : points V ⊆ points O := subset_closure.trans hVO.2
  have hLU : level a K ≤ a.win := level_sub a K
  have hFL : ∀ s t, restrictField (level a K) (K13.frameOf (ω s)).1.1.1 = restrictField (level a K) (K13.frameOf (ω t)).1.1.1 := fun s t => by
    rw [← MoT.S03S2.rest_rest hLU le_top (K13.frameOf (ω s)).1.1.1, ← MoT.S03S2.rest_rest hLU le_top (K13.frameOf (ω t)).1.1.1, hF s t]
  have hLg : ∀ s, LargeFinite (level a K) (ω s).2.1.1 := fun s => (hC s).nice.typ.large (P1898.level_bounded a K)
  have f1 : (⋃ s, crossPats (level a K) V O (ω s).2.1.1).Finite := P1896.union_finite c (fun s => cross_finite (hLg s) hVO hOL) fun s t e =>
    (cross_mono (hc s t e) hOL hVO').antisymm (cross_mono (hc t s e.symm) hOL hVO')
  have f2 : (⋃ s, rootPats (level a K) O (ω s).2.1.1).Finite := P1896.union_finite c
    (fun s => root_finite (hLg s) (root_rim (hC s).nice.typ (hC s).isRoot).2.2) fun s t e => (root_mono (hc s t e) hOL).antisymm (root_mono (hc t s e.symm) hOL)
  refine P1896.classes_of_finite (fun s => (c s,srcMark (level a K) V O (ω s),rootMark R (level a K) V O (ω s),decide ((ω s).2.2 ∈ onSphere V))) ?_ fun s t e => ?_
  · refine (finite_univ.prod (f1.finite_subsets.prod (((f1.union f2).image some).insert none |>.prod finite_univ))).subset ?_
    rintro _ ⟨s,rfl⟩
    refine ⟨mem_univ _,?_,?_,mem_univ _⟩
    · rintro _ ⟨n,h1,h2,-,rfl⟩; exact mem_iUnion.2 ⟨s,n,h1,h2,rfl⟩
    · exact insert_subset_insert (image_mono (union_subset_union (subset_iUnion (fun s => crossPats (level a K) V O (ω s).2.1.1) s)
        (subset_iUnion (fun s => rootPats (level a K) O (ω s).2.1.1) s))) (root_among (hC s) hOL)
  · obtain ⟨a1,e⟩ := Prod.mk.inj e
    obtain ⟨a2,e⟩ := Prod.mk.inj e
    obtain ⟨a3,a4⟩ := Prod.mk.inj e
    exact pair_same (hC s) (hC t) hVO' hOL (hO.1.isBounded.subset subset_closure) (hFL s t) (hc s t a1) a2 a3 (decide_eq_decide.1 a4)

end CriticalFK.P1815
#print axioms CriticalFK.P1815.classes_same
