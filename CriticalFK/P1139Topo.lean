import CriticalFK.P1086Plan
import CriticalFK.P212Invariance
import CriticalFK.P208LocalGerms
import IGBlueprint.Lib.N21_3Kern

/-! P1139: topology of one side of a wall in a valid system which avoids infinity: the parent on the
side of infinity, siblings, and connectedness of the complement of the holes. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P1139
open S10 P202 P209

/-- The complement of a family of disjoint open sets with connected frontiers is connected. -/
theorem compl_connected {ι X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {D : ι → Set X} (hD : ∀ i, IsOpen (D i)) (hf : ∀ i, IsPreconnected (frontier (D i)))
    (hd : ∀ i j, Disjoint (frontier (D i)) (D j)) (hp : ∀ i j, (D i ∩ D j).Nonempty → D i = D j) :
    IsPreconnected (⋃ i, D i)ᶜ := by
  set K : Set X := (⋃ i, D i)ᶜ with hK
  have hKc : IsClosed K := (isOpen_iUnion hD).isClosed_compl
  have hfK : ∀ i, frontier (D i) ⊆ K := fun i x hx hx' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact (hd i j).le_bot ⟨hx, hj⟩
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hKc]
  intro u v hu hv huv hduv
  have hor : ∀ i, frontier (D i) ⊆ u ∨ frontier (D i) ⊆ v := fun i =>
    (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1 (hf i) u v hu hv
      ((hfK i).trans huv) hduv
  let G : Set X → Set X := fun w => (K ∩ w) ∪ ⋃ i, ⋃ (_ : frontier (D i) ⊆ w), D i
  have hop : ∀ a b : Set X, IsClosed b → K ⊆ a ∪ b → Disjoint a b →
      (∀ i, frontier (D i) ⊆ a ∨ frontier (D i) ⊆ b) → IsOpen (G a) := by
    intro a b hb hab hdab hor'
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rcases hx with ⟨hxK, hxa⟩ | hx
    · have hxb : bᶜ ∈ 𝓝 x := hb.isOpen_compl.mem_nhds fun h => disjoint_left.1 hdab hxa h
      obtain ⟨N, hNb, hNo, hxN, hNc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x _ hxb
      refine mem_of_superset (hNo.mem_nhds hxN) fun y hy => ?_
      by_cases hyK : y ∈ K
      · exact Or.inl ⟨hyK, (hab hyK).resolve_right (hNb hy)⟩
      · rw [hK, notMem_compl_iff] at hyK
        obtain ⟨i, hi⟩ := mem_iUnion.1 hyK
        have hxi : x ∉ D i := fun h => hxK (mem_iUnion.2 ⟨i, h⟩)
        obtain ⟨w, hw, hwf⟩ := Lib.N21_3.inter_frontier_nonempty_of_isPreconnected hNc.isPreconnected hy hi hxN hxi
        exact Or.inr (mem_iUnion₂.2 ⟨i, (hor' i).resolve_right fun h => hNb hw (h hwf), hi⟩)
    · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact mem_of_superset ((hD i).mem_nhds hxi) fun y hy => Or.inr (mem_iUnion₂.2 ⟨i, hi, hy⟩)
  have h1 := hop u v hv huv hduv hor
  have h2 := hop v u hu (by rwa [union_comm]) hduv.symm fun i => (hor i).symm
  have hun : G u ∪ G v = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ K
    · exact (huv hx).imp (fun h => Or.inl ⟨hx, h⟩) fun h => Or.inl ⟨hx, h⟩
    · rw [hK, notMem_compl_iff] at hx
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (hor i).imp (fun h => Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩)) fun h => Or.inr (mem_iUnion₂.2 ⟨i, h, hi⟩)
  by_cases hKu : K ⊆ u
  · exact Or.inl hKu
  right
  by_contra hKv
  obtain ⟨x, hxK, hxu⟩ := not_subset.1 hKu
  obtain ⟨y, hyK, hyv⟩ := not_subset.1 hKv
  obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_univ (α := X) (G u) (G v) h1 h2 hun.ge
    ⟨y, trivial, Or.inl ⟨hyK, (huv hyK).resolve_right hyv⟩⟩ ⟨x, trivial, Or.inl ⟨hxK, (huv hxK).resolve_left hxu⟩⟩
  rcases hz1 with ⟨hzK, hzu⟩ | hz1
  · rcases hz2 with ⟨-, hzv⟩ | hz2
    · exact hduv.le_bot ⟨hzu, hzv⟩
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hz2
      exact hzK (mem_iUnion.2 ⟨i, hi⟩)
  · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz1
    rcases hz2 with ⟨hzK, -⟩ | hz2
    · exact hzK (mem_iUnion.2 ⟨i, hzi⟩)
    · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz2
      have he := hp i j ⟨z, hzi, hzj⟩
      rw [← he] at hj
      have he' : frontier (D i) = ∅ := subset_empty_iff.1 fun w hw => hduv.le_bot ⟨hi hw, hj hw⟩
      have hcl : IsClopen (D i) := isClopen_iff_frontier_eq_empty.2 he'
      rcases isClopen_iff.1 hcl with h | h
      · rw [h] at hzi; exact hzi
      · exact hxK (mem_iUnion.2 ⟨i, by rw [h]; trivial⟩)

theorem pole_side {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    pole ∈ W.side s ∨ pole ∈ W.side s.opp :=
  ((sides hW s).union ▸ hp : pole ∈ W.side s ∪ W.side s.opp)

/-- The side of `X` away from `W` lies in every side of `W` which it meets. -/
theorem away_sub {W X : Wall} (hW : W.Valid) (hX : X.Valid) {s x : Side} (h : W.loop.trace ⊆ X.side x.opp)
    {z : Sph} (hz : z ∈ X.side x ∪ X.loop.trace) (hzW : z ∈ W.side s) : X.side x ∪ X.loop.trace ⊆ W.side s := by
  refine sub_side hW (side_union_connected hX x).isPreconnected ?_ ⟨z, hz, hzW⟩
  exact (disjoint_union_left.2 ⟨(sides hX x).disj, (side_disj hX _).symm⟩).mono_right h

variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace)
include hS

omit hS in
theorem trace_ne {W V : Wall} (hW : W.Valid) (hV : V.Valid) {s : Side} (h : V.loop.trace ⊆ W.side s) :
    V.loop ≠ W.loop := fun e => by
  obtain ⟨x, hx⟩ := (trace_connected hV).nonempty
  exact (side_disj hW s).le_bot ⟨h hx, e ▸ hx⟩

theorem loop_eq {W V : Wall} (hW : Occurs S W) (hV : Occurs S V) (h : W.loop = V.loop) : W = V := by
  obtain ⟨n, hn⟩ := hW
  obtain ⟨m, hm⟩ := hV
  have := hS.2.1 n m W V hn hm h
  subst this
  exact Option.some.inj (hn.symm.trans hm)

include hp

/-- The direct child on the side of infinity whose side contains infinity is a parent. -/
theorem child_is_parent {W P : Wall} {s v : Side} (hW : Occurs S W) (hP : DirectChild S W s P)
    (hv : P.side v ⊆ W.side s) (hpv : pole ∈ P.side v) : DirectChild S P v.opp W := by
  have hWv := valid_of hS hW
  have hPv := valid_of hS hP.1
  have hne := trace_ne hWv hPv hP.2.1
  have hWP : W.loop.trace ⊆ P.side v.opp := by
    rcases (sides hPv v).side_of (trace_connected hWv).isPreconnected (disj_of hS hW hP.1 hne.symm) with h | h
    · obtain ⟨x, hx⟩ := (trace_connected hWv).nonempty
      exact ((side_disj hWv s).le_bot ⟨hv (h hx), hx⟩).elim
    · exact h
  refine ⟨hW, hWP, ?_⟩
  rintro ⟨X, hX, hXW, hXP, x, hWX, hXs⟩
  have hXv := valid_of hS hX
  have hpX : pole ∈ X.side x.opp := (pole_side hXv (hp X hX) x).resolve_left fun h =>
    (sides hPv v).disj.le_bot ⟨hpv, hXs h⟩
  have hsub := away_sub hWv hXv (x := x.opp) (by rwa [opp_opp]) (Or.inl hpX) (hv hpv)
  have hPX := trace_ne hPv hXv hXP
  have hPt : P.loop.trace ⊆ X.side x.opp := by
    rcases (sides hXv x).side_of (trace_connected hPv).isPreconnected (disj_of hS hP.1 hX hPX.symm) with h | h
    · obtain ⟨y, hy⟩ := (trace_connected hPv).nonempty
      exact ((side_disj hPv _).le_bot ⟨hXs (h hy), hy⟩).elim
    · exact h
  exact hP.2.2 ⟨X, hX, hPX, subset_union_right.trans hsub, x.opp, hPt, subset_union_left.trans hsub⟩

/-- A wall which is surrounded has a direct parent. -/
theorem exists_parent {W P₀ : Wall} {s t : Side} (hW : Occurs S W) (hs : pole ∈ W.side s)
    (hP₀ : Occurs S P₀) (ht : pole ∉ P₀.side t) (hsub : W.loop.trace ⊆ P₀.side t) :
    ∃ P v, DirectChild S W s P ∧ P.side v ⊆ W.side s ∧ pole ∈ P.side v ∧ DirectChild S P v.opp W := by
  have hWv := valid_of hS hW
  have hPv := valid_of hS hP₀
  have hpP : pole ∈ P₀.side t.opp := (pole_side hPv (hp _ hP₀) t).resolve_left ht
  have h1 := away_sub hWv hPv (x := t.opp) (by rwa [opp_opp]) (Or.inl hpP) hs
  obtain ⟨P, v, hPi, hPc, hPs⟩ := exists_child hS hW
    ⟨hP₀, (trace_ne hPv hWv hsub).symm, subset_union_left.trans h1⟩
  exact ⟨P, v, hPc, hPi.2.2, hPs hpP, child_is_parent hS hp hW hPc hPi.2.2 (hPs hpP)⟩

/-- The other direct children on the side of infinity are siblings. -/
theorem sibling {W P V : Wall} {s t u : Side} (hs : pole ∈ W.side s) (hP : Occurs S P)
    (hWP : DirectChild S P t W) (ht : pole ∉ P.side t) (hV : DirectChild S W s V)
    (hu : V.side u ⊆ W.side s) (hpu : pole ∉ V.side u) : DirectChild S P t V := by
  have hW := hWP.1
  have hWv := valid_of hS hW
  have hPv := valid_of hS hP
  have hVv := valid_of hS hV.1
  have hpP : pole ∈ P.side t.opp := (pole_side hPv (hp _ hP) t).resolve_left ht
  have hPW := away_sub hWv hPv (x := t.opp) (by rw [opp_opp]; exact hWP.2.1) (Or.inl hpP) hs
  obtain ⟨w, hw⟩ := (trace_connected hWv).nonempty
  have hVP : V.loop.trace ⊆ P.side t := by
    by_cases he : V.loop = P.loop
    · have := loop_eq hS hV.1 hP he
      subst this
      rcases side_cases u t with rfl | rfl
      · exact ((side_disj hWv s).le_bot ⟨hu (hWP.2.1 hw), hw⟩).elim
      · exact ((pole_side hVv (hp _ hP) u).elim hpu ht).elim
    rcases (sides hPv t).side_of (trace_connected hVv).isPreconnected (disj_of hS hV.1 hP he) with h | h
    · exact h
    · exact (hV.2.2 ⟨P, hP, Ne.symm he, subset_union_right.trans hPW, t.opp, h, subset_union_left.trans hPW⟩).elim
  refine ⟨hV.1, hVP, ?_⟩
  rintro ⟨X, hX, hXV, hXP, x, hVX, hXs⟩
  have hXv := valid_of hS hX
  obtain ⟨y, hy⟩ := (trace_connected hVv).nonempty
  by_cases he : X.loop = W.loop
  · have := loop_eq hS hX hW he
    subst this
    rcases side_cases s x with rfl | rfl
    · exact ht (hXs hs)
    · exact (sides hXv s).disj.le_bot ⟨hV.2.1 hy, hVX hy⟩
  rcases (sides hXv x).side_of (trace_connected hWv).isPreconnected (disj_of hS hW hX (Ne.symm he)) with h | h
  · exact hWP.2.2 ⟨X, hX, he, hXP, x, h, hXs⟩
  · have h1 := away_sub hWv hXv h (Or.inl (hVX hy)) (hV.2.1 hy)
    exact hV.2.2 ⟨X, hX, hXV, subset_union_right.trans h1, x, hVX, subset_union_left.trans h1⟩

/-- The carpet on the side of infinity lies in the carpet and the loop of the parent. -/
theorem outer_carpet {W P : Wall} {s t : Side} (hs : pole ∈ W.side s) (hP : Occurs S P)
    (hWP : DirectChild S P t W) (ht : pole ∉ P.side t) :
    W.side s \ hol S W s ⊆ (P.side t \ hol S P t) ∪ P.loop.trace := by
  have hW := hWP.1
  have hWv := valid_of hS hW
  have hPv := valid_of hS hP
  have hpP : pole ∈ P.side t.opp := (pole_side hPv (hp _ hP) t).resolve_left ht
  have hPW := away_sub hWv hPv (x := t.opp) (by rw [opp_opp]; exact hWP.2.1) (Or.inl hpP) hs
  rintro z ⟨hz, hzh⟩
  by_cases hzP : z ∈ P.loop.trace
  · exact Or.inr hzP
  have hz1 : z ∈ P.side t := by
    refine ((sides hPv t).union ▸ hzP : z ∈ P.side t ∪ P.side t.opp).resolve_right fun h => hzh ?_
    exact ⟨P, t.opp, ⟨hP, (trace_ne hPv hWv hWP.2.1).symm, subset_union_left.trans hPW⟩, h⟩
  refine Or.inl ⟨hz1, ?_⟩
  rintro ⟨V, u, hV, hzV⟩
  obtain ⟨X, v, hX, hXc, hVX⟩ := exists_child hS hP hV
  have hXv := valid_of hS hX.1
  by_cases he : X.loop = W.loop
  · have := loop_eq hS hX.1 hW he
    subst this
    rcases side_cases s v with rfl | rfl
    · exact ht (hX.2.2 hs)
    · exact (sides hXv s).disj.le_bot ⟨hz, hVX hzV⟩
  rcases (sides hXv v).side_of (trace_connected hWv).isPreconnected (disj_of hS hW hX.1 (Ne.symm he)) with h | h
  · exact hWP.2.2 ⟨X, hX.1, he, hXc.2.1, v, h, hX.2.2⟩
  · have h1 := away_sub hWv hXv h (Or.inl (hVX hzV)) hz
    exact hzh ⟨X, v, ⟨hX.1, he, subset_union_left.trans h1⟩, hVX hzV⟩

end CriticalFK.P1139
