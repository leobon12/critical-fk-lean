import CriticalFK.P1077Plan
import IGBlueprint.Lib.N46_1Band

/-! Proof of P1077.Gap3: the active nodes of the canonical hierarchy on one
side of a counted wall are exactly the sides of the counted walls reached by
successive direct children. The coordinate pole may lie in any domain. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1111
open S10 P801 P1013 P1077

/-- The rim of a Jordan disk is connected. -/
theorem rim_preconnected {A : Region} (hA : JordanDisk A) :
    IsPreconnected (frontier A) := by
  obtain ⟨-, f, hf, -, he⟩ := Lib.N46_1.disk_rim A hA
  rw [← he]
  exact (isPreconnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) 1).image _ hf

/-- A Jordan domain which agrees with a wall side in the plane chart agrees
with it on the sphere, also at the coordinate pole. -/
theorem domain_eq_side {A : Region} (hA : JordanDisk A) {V : S10.Wall} (hV : V.Valid)
    {u : Side} (he : pt ⁻¹' A = pt ⁻¹' V.side u) : A = V.side u := by
  have hs := P209.sides hV u
  have hAo : IsOpen A := (Lib.N46_1.disk_rim A hA).1
  have hfin (z : ℂ) : pt z ∈ A ↔ pt z ∈ V.side u := Set.ext_iff.1 he z
  have hsub : A ⊆ V.side u := by
    rw [P209.sub_iff hV hAo, ← P209.not_meet hAo hs.openB]
    rintro ⟨n, h1, h2⟩
    exact hs.disj.le_bot ⟨(hfin _).1 h1, h2⟩
  refine hsub.antisymm fun x hx => ?_
  cases x using OnePoint.rec with
  | coe z => exact (hfin z).2 hx
  | infty =>
    by_contra hn
    -- otherwise the pole is an isolated point of the rim of A
    have hdense (O : Set Sph) (hO : IsOpen O) (hne : (O ∩ V.side u).Nonempty) :
        (O ∩ A).Nonempty := by
      obtain ⟨n, h1, h2⟩ := P209.exists_rp (hO.inter hs.openA) hne
      exact ⟨P209.rp n, h1, (hfin _).2 h2⟩
    have hcl : V.side u ⊆ closure A := fun y hy =>
      _root_.mem_closure_iff.2 fun O hO hyO => hdense O hO ⟨y, hyO, hy⟩
    have hpole : (OnePoint.infty : Sph) ∈ frontier A := by
      rw [hAo.frontier_eq]
      exact ⟨hcl hx, hn⟩
    obtain ⟨y, hy⟩ := (P202.trace_connected hV).nonempty
    have hyV : y ∉ V.side u := fun h => (P202.side_disj hV u).le_bot ⟨h, hy⟩
    have hyA : y ∈ frontier A := by
      rw [hAo.frontier_eq]
      exact ⟨closure_minimal hcl isClosed_closure (hs.clA hy), fun h => hyV (hsub h)⟩
    have hy0 : y ≠ OnePoint.infty := fun h => hyV (h ▸ hx)
    obtain ⟨w, hw, hwV, hw0⟩ := rim_preconnected hA (V.side u) {OnePoint.infty}ᶜ
      hs.openA isClosed_singleton.isOpen_compl
      (fun w _ => by
        by_cases h : w = OnePoint.infty
        · exact Or.inl (h ▸ hx)
        · exact Or.inr h)
      ⟨_, hpole, hx⟩ ⟨y, hyA, hy0⟩
    rw [hAo.frontier_eq] at hw
    cases w using OnePoint.rec with
    | infty => exact hw0 rfl
    | coe z => exact hw.2 ((hfin z).2 hwV)

/-- A side of a counted wall determines the wall and the choice of side. -/
theorem side_injective {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {V X : S10.Wall} (hV : Occurs S V) (hX : Occurs S X) {t u : Side}
    (he : V.side t = X.side u) : V = X ∧ t = u := by
  have hv := (hS.1 V hV).1
  have hx := (hS.1 X hX).1
  have hl : V.loop = X.loop := by
    apply P209.loop_eq_of_trace_eq hv.1 hx.1
    rw [← (P209.sides hv t).frontierA, ← (P209.sides hx u).frontierA, he]
  obtain rfl := P208.occurs_eq_of_loop_eq hS hV hX hl
  exact ⟨rfl, P208.inner_side_unique hv hv Subset.rfl he.symm.subset⟩

/-- Every canonical window stays in the root window. -/
theorem state_le_root (U : Window) (c : ℝ) (k : Fld U) (a : Address) :
    (S43.nodeState U c k a).1 ≤ U := by
  induction a with
  | nil => exact le_rfl
  | cons i a ih => exact (P202.cell_le' _ _ _).trans ih

section
variable {p : Bool} {S : WallSystem} {h : PlaneField} {W : S10.Wall} {s : Side}
  {D : JordanHierarchy}

/-- At a node which is a counted side with its physical height, the next
canonical layer is the physical layer of that side, in the same field. -/
theorem layer_eq (hS : ValidSystem p S)
    (hr : RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h)) D)
    {a : Address} (ha : D.tree.active a) {V : S10.Wall} {t : Side} (hV : Occurs S V)
    (hd : V.side t = D.tree.domain a) (hh : realSideMean h V t = D.height a) :
    (S43.nodeState (sideWindow W s) (W.datum s)
        (restrictField (sideWindow W s) h) a).1 = sideWindow V t ∧
      S43.nodeLayer (sideWindow W s) (W.datum s)
        (restrictField (sideWindow W s) h) a = physicalLayer h V t := by
  have h1 : (S43.nodeState (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h) a).1 = sideWindow V t := by
    refine TopologicalSpace.Opens.ext ?_
    show points _ = points _
    rw [P209.points_sideWindow (hS.1 V hV).1, hd]
    exact hr.2.1 a ha
  have h2 : (S43.nodeState (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h) a).2 = realSideMean h V t :=
    (hr.2.2 a ha).symm.trans hh.symm
  have hle : sideWindow V t ≤ sideWindow W s := by
    rw [← h1]
    exact state_le_root _ _ _ a
  refine ⟨h1, ?_⟩
  unfold S43.nodeLayer physicalLayer
  generalize S43.nodeState (sideWindow W s) (W.datum s)
    (restrictField (sideWindow W s) h) a = q at h1 h2 ⊢
  obtain ⟨q1, q2⟩ := q
  dsimp only at h1 h2 ⊢
  subst h1 h2
  rw [P202.restrict_restrict le_top hle]

/-- Active children are the canonical cells of the physical layer. -/
theorem active_cons (hS : ValidSystem p S)
    (hr : RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h)) D)
    {a : Address} (ha : D.tree.active a) {V : S10.Wall} {t : Side} (hV : Occurs S V)
    (hd : V.side t = D.tree.domain a) (hh : realSideMean h V t = D.height a) (i : ℕ) :
    D.tree.active (i :: a) ↔ CellIndex (sideWindow V t) (physicalLayer h V t) i := by
  obtain ⟨h1, h2⟩ := layer_eq hS hr ha hV hd hh
  have h3 : S43.ActiveNode (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h) a := of_decide_eq_true ((hr.1 a).1 ha)
  rw [hr.1 (i :: a)]
  refine decide_eq_true_iff.trans ?_
  show _ ∧ CellIndex _ _ i ↔ _
  rw [h1, h2]
  exact and_iff_right h3

/-- Domain and height of an active child, read in the physical layer. -/
theorem child_state (hS : ValidSystem p S)
    (hr : RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h)) D)
    {a : Address} (ha : D.tree.active a) {V : S10.Wall} {t : Side} (hV : Occurs S V)
    (hd : V.side t = D.tree.domain a) (hh : realSideMean h V t = D.height a) {i : ℕ}
    (hi : D.tree.active (i :: a)) {X : S10.Wall} {u : Side} (hX : Occurs S X)
    (hc : cell (sideWindow V t) (physicalLayer h V t) i = sideWindow X u) :
    X.side u = D.tree.domain (i :: a) ∧
      D.height (i :: a) = (physicalLayer h V t).label i := by
  obtain ⟨h1, h2⟩ := layer_eq hS hr ha hV hd hh
  have h3 : S43.nodeState (sideWindow W s) (W.datum s)
      (restrictField (sideWindow W s) h) (i :: a) =
      (cell (sideWindow V t) (physicalLayer h V t) i, (physicalLayer h V t).label i) := by
    rw [← h2, ← h1]
    rfl
  have hXv := (hS.1 X hX).1
  constructor
  · refine (domain_eq_side (D.jordan _ (List.cons_ne_nil _ _) hi) hXv ?_).symm
    rw [← hr.2.1 _ hi, ← P209.points_sideWindow hXv]
    show points (S43.nodeState _ _ _ (i :: a)).1 = _
    rw [h3, hc]
  · rw [hr.2.2 _ hi]
    show (S43.nodeState _ _ _ (i :: a)).2 = _
    rw [h3]

end

theorem Gap3_of : CriticalFK.P1077.Gap3 := by
  intro p S hS h W hW s D hm hC hH hroot hr
  have hN : NodesMatch h S D := by
    intro a
    induction a with
    | nil =>
      intro ha
      exact ⟨W, s, hW, hroot.symm, hm.trans (hr.2.2 [] ha).symm⟩
    | cons i a ih =>
      intro hi
      have ha := D.tree.parent_active i a hi
      obtain ⟨V, t, hV, hd, hh⟩ := ih ha
      have hidx := (active_cons hS hr ha hV hd hh i).1 hi
      obtain ⟨X, u, hX, hu, hc⟩ := P208.child_of_cell hS hV (hC V hV t).symm hidx
      obtain ⟨h1, h2⟩ := child_state hS hr ha hV hd hh hi hX.1 hc
      exact ⟨X, u, hX.1, h1, (hH V hV t i hidx X u hX hu hc).symm.trans h2.symm⟩
  refine ⟨hN, ?_⟩
  intro a ha V t hV hd X u hX hu
  obtain ⟨V', t', hV', hd', hh⟩ := hN a ha
  obtain ⟨rfl, rfl⟩ := side_injective hS hV' hV (hd'.trans hd.symm)
  obtain ⟨n, hn⟩ := P209.exists_rp (P209.side_open (hS.1 X hX.1).1 u)
    (P209.sides (hS.1 X hX.1).1 u).connA.nonempty
  obtain ⟨i, hidx, hc, -⟩ := P208.cell_of_child hS hV (hC _ hV _).symm hX hu hn
  have hi := (active_cons hS hr ha hV hd hh i).2 hidx
  exact ⟨i, hi, (child_state hS hr ha hV hd hh hi hX.1 hc).1⟩

#print axioms Gap3_of
end CriticalFK.P1111
