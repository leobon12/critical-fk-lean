import CriticalFK.P231Steps
import CriticalFK.P231Fields
import CriticalFK.P220Relative

/-! P231, part (1), deterministic: a caller of copy J inside a common internal caller, which descends from it or
whose base wall has its closed disk in U, is a caller of copy J'. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped Classical
namespace CriticalFK.P231
open S10 S11 P214 P223 P202

/-- What is used of two copies. -/
structure CopyPair (U : Window) (J J' : AuxiliaryField) : Prop where
  fair : Fair J
  fair' : Fair J'
  loc : P209.SameIn (onSphere U) (walls false J) (walls false J')
  loc' : P209.SameIn (onSphere U) (walls false J') (walls false J)
  fld : localField U J = localField U J'
  lift : ∀ W, Occurs (walls false J) W → LiftAtWall J W (liftAtWall J W)
  lift' : ∀ W, Occurs (walls false J') W → LiftAtWall J' W (liftAtWall J' W)

variable {d : DepthReader} {J J' : AuxiliaryField} {U : Window}

theorem caller_node {r n : ℕ} {s : Side} {a : List ℕ} {W : Wall} (h : comparisonWalls J n = some W) :
    (callerFrom d J r n s a).node = swp J W s a := node_eq h

theorem caller_kind {r n : ℕ} {s : Side} {a : List ℕ} :
    (callerFrom d J r n s a).kind = if a = [] then 0 else if Even a.length then 2 else 1 := rfl

/-- The kind names the parity of the depth. -/
theorem kind_eq {a b : List ℕ} (h : (if a = [] then (0 : Fin 3) else if Even a.length then 2 else 1) =
    if b = [] then 0 else if Even b.length then 2 else 1) : (a = [] ↔ b = []) ∧ (Even a.length ↔ Even b.length) := by
  by_cases h1 : a = [] <;> by_cases h2 : b = []
  · subst h1; subst h2; simp
  · subst h1; by_cases h3 : Even b.length <;> simp [h2, h3] at h
  · subst h2; by_cases h3 : Even a.length <;> simp [h1, h3] at h
  · by_cases h3 : Even a.length <;> by_cases h4 : Even b.length <;> simp [h1, h2, h3, h4] at h ⊢

theorem kind_append {a b e : List ℕ} (he : e ≠ []) (h : Even a.length ↔ Even b.length) :
    (if a ++ e = [] then (0 : Fin 3) else if Even (a ++ e).length then 2 else 1) =
      if b ++ e = [] then 0 else if Even (b ++ e).length then 2 else 1 := by
  have h1 : a ++ e ≠ [] := by simp [he]
  have h2 : b ++ e ≠ [] := by simp [he]
  simp only [ite_eq_right h1, ite_eq_right h2, List.length_append, Nat.even_add, h]

theorem occurs_of (hJ : Fair J) {n : ℕ} {W : Wall} (h : comparisonWalls J n = some W) (hp : WallParity false W) :
    Occurs (walls false J) W := ⟨_, (comparison_parity hJ.good.valid h hp).1⟩

theorem node_nonempty (hJ : Fair J) {W : Wall} (hW : Occurs (walls false J) W) (s : Side) {a : List ℕ}
    (hp : (swp J W s a).present = true) : (points (swp J W s a).domain).Nonempty := by
  rcases List.eq_nil_or_concat a with h0 | ⟨b, i, h0⟩
  · subst h0
    have hv := valid_of (hJ.good.valid false) hW
    obtain ⟨x, hx⟩ := (P209.sides hv s).connA.nonempty
    obtain ⟨_, hz, ⟨z, rfl⟩⟩ := _root_.mem_closure_iff.1 ((OnePoint.denseRange_coe (X := ℂ)) x) _ (P209.side_open hv s) hx
    exact ⟨z, by show z ∈ points (sideWindow W s); rw [P209.points_sideWindow hv]; exact hz⟩
  · have h1 : a = b ++ [i] := by simpa using h0
    subst h1
    rw [swp_snoc] at hp ⊢
    exact ⟨_, P211.cell_nonempty (child_flags hp).2.1⟩

/-- **The base walls agree on the stopping rule**: two copies of one node with a present child. -/
theorem same_live (h : CopyPair U J J') {W W' : Wall} (hW : Occurs (walls false J) W) (hW' : Occurs (walls false J') W')
    {s s' : Side} {a a' : List ℕ} (hp' : (swp J' W' s' a').present = true)
    (hd : (swp J W s a).domain = (swp J' W' s' a').domain) (hm : (swp J W s a).mean = (swp J' W' s' a').mean)
    (hf : ∃ g g' : PlaneField, (swp J W s a).field = restrictField (swp J W s a).domain g ∧
      (swp J' W' s' a').field = restrictField (swp J' W' s' a').domain g' ∧
      restrictField (swp J W s a).domain g' = restrictField (swp J W s a).domain g)
    (h0 : a = [] ↔ a' = []) (hpar : Even a.length ↔ Even a'.length)
    (hU : closure (points (swp J W s a).domain) ⊆ points U) {j : ℕ}
    (hc : (swp J W s (a ++ [j])).present = true) :
    baseMean W s = baseMean W' s' ∧ swp J W s a = swp J' W' s' a' := by
  have hc0 := hc
  rw [swp_snoc] at hc0
  obtain ⟨hl, hj, -⟩ := child_flags hc0
  have hl' : Live (swp J' W' s' a') := by
    by_cases he : Even a.length
    · by_cases hn : a = []
      · rw [h0.1 hn]; exact ⟨rfl, rfl⟩
      · exact active_common h.fair' h.fair h.loc' hW' hW hn hp' hd.symm (hd ▸ hU) hl
    · exact odd_live h.fair' hW' s' (fun h' => he (hpar.2 h')) hp'
  have hnode : swp J W s a = swp J' W' s' a' :=
    node_ext hd hm hf (hl.1.trans hl'.1.symm) (hl.2.trans hl'.2.symm)
  refine ⟨?_, hnode⟩
  obtain ⟨e1, e2⟩ := live_mean h.fair hW s a hl
  obtain ⟨e1', e2'⟩ := live_mean h.fair' hW' s' a' hl'
  by_cases he : Even a.length
  · rw [← e1 he, ← e1' (hpar.1 he), hm]
  -- odd depth: the child decides
  have hep : Even (a ++ [j]).length := by
    have hlen : (a ++ [j]).length = a.length + 1 := by simp
    rw [hlen, Nat.even_add_one]; exact he
  have hep' : Even (a' ++ [j]).length := by
    have hlen : (a' ++ [j]).length = a'.length + 1 := by simp
    rw [hlen, Nat.even_add_one, ← hpar]; exact he
  have hc' : (swp J' W' s' (a' ++ [j])).present = true := by
    rw [swp_snoc]
    exact decide_eq_true ⟨hl'.1, hl'.2, hnode ▸ hj⟩
  have cd : (swp J W s (a ++ [j])).domain = (swp J' W' s' (a' ++ [j])).domain := by
    rw [swp_snoc, swp_snoc, hnode]; rfl
  have cm : (swp J W s (a ++ [j])).mean = (swp J' W' s' (a' ++ [j])).mean := by
    rw [swp_snoc, swp_snoc, hnode]; rfl
  have cU : closure (points (swp J W s (a ++ [j])).domain) ⊆ points U := by
    refine (closure_mono ?_).trans hU
    rw [swp_snoc]; exact P202.cell_le' _ _ _
  have ha : a ++ [j] ≠ [] := by simp
  have ha' : a' ++ [j] ≠ [] := by simp
  have m1 := child_mean h.fair hW s hc
  have m2 := child_mean h.fair' hW' s' hc'
  by_cases hk : Live (swp J W s (a ++ [j]))
  · have hk' := active_common h.fair' h.fair h.loc' hW' hW ha hc' cd.symm (cd ▸ cU) hk
    rw [← (live_mean h.fair hW s _ hk).1 hep, ← (live_mean h.fair' hW' s' _ hk').1 hep', cm]
  · have hk' : ¬ Live (swp J' W' s' (a' ++ [j])) := fun hk' =>
      hk (active_common h.fair h.fair' h.loc hW hW' ha' hc cd cU hk')
    -- neither child is active: both stopped two steps from the base
    have key : ∀ {J : AuxiliaryField} {W : Wall} {s : Side} {a : List ℕ}, (swp J W s (a ++ [j])).present = true →
        ¬ Live (swp J W s (a ++ [j])) →
        (swp J W s (a ++ [j])).mean = baseMean W s - 2 ∨ (swp J W s (a ++ [j])).mean = baseMean W s + 2 := by
      intro J W s a h1 h2
      by_contra h3
      push Not at h3
      refine h2 ⟨h1, ?_⟩
      rw [swp_snoc] at h1 h3 ⊢
      exact (child_flags h1).2.2.2 h3
    have k1 := key hc hk
    have k2 := key hc' hk'
    have o1 := e2 he
    have o2 := e2' (fun h' => he (hpar.2 h'))
    rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;> rcases o1 with o1 | o1 <;> rcases o2 with o2 | o2 <;>
      rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> linarith

/-- The first address which is not present. -/
theorem first_absent {c : ℝ} (e : List ℕ) : ∀ N : HalfNode, N.present = true → (e.foldl (nextHalf c) N).present ≠ true →
    ∃ e₁ j e₂, e = e₁ ++ j :: e₂ ∧ (e₁.foldl (nextHalf c) N).present = true ∧
      (nextHalf c (e₁.foldl (nextHalf c) N) j).present ≠ true := by
  induction e with
  | nil => intro N h h'; exact absurd h h'
  | cons i e ih =>
    intro N h h'
    by_cases hi : (nextHalf c N i).present = true
    · obtain ⟨e₁, j, e₂, h1, h2, h3⟩ := ih _ hi h'
      exact ⟨i :: e₁, j, e₂, by rw [h1]; rfl, h2, h3⟩
    · exact ⟨[], i, e, rfl, h, hi⟩

/-- **A base wall below a terminal cell lies inside it.** -/
theorem base_inside (hJ : Fair J) {W V R : Wall} (hW : Occurs (walls false J) W) (hV : Occurs (walls false J) V)
    (hR : Occurs (walls false J) R) {s t : Side} (rW : W = R ∨ Disjoint R.loop.trace (W.side s))
    (rV : V = R ∨ Disjoint R.loop.trace (V.side t)) {a b : List ℕ} (hp : (swp J W s a).present = true)
    (hn : ¬ Live (swp J W s a)) (hb : (swp J V t b).present = true) {j : ℕ}
    (hsub : points (swp J V t b).domain ⊆ points (cell (swp J W s a).domain (lay (swp J W s a)) j)) :
    points (sideWindow V t) ⊆ points (swp J W s a).domain := by
  have hS := hJ.good.valid false
  obtain ⟨X, u, hX, hXW, hXE⟩ := terminal_wall hJ hW hp hn
  have hXv := valid_of hS hX
  have hVv := valid_of hS hV
  have hWv := valid_of hS hW
  obtain ⟨z, hz⟩ := node_nonempty hJ hV t hb
  have hzE : z ∈ points (swp J W s a).domain := (P202.cell_le _ _ _ (hsub hz)).1
  have hzX : pt z ∈ X.side u := by
    have h : z ∈ points (sideWindow X u) := hXE ▸ hzE
    rwa [P209.points_sideWindow hXv] at h
  have hzV : pt z ∈ V.side t := by
    have h := swp_le J V t b hz
    rwa [P209.points_sideWindow hVv] at h
  suffices h : V.side t ⊆ X.side u by
    rw [← hXE, P209.points_sideWindow hXv, P209.points_sideWindow hVv]; exact preimage_mono h
  by_cases hl : X.loop = V.loop
  · exact sub_side hXv (P209.sides hVv t).connA.isPreconnected (hl ▸ side_disj hVv t) ⟨_, hzV, hzX⟩
  have rX : X = R ∨ Disjoint R.loop.trace (X.side u) := by
    right
    rcases rW with rfl | rW
    · exact (side_disj hWv s).symm.mono_right hXW
    · exact rW.mono_right hXW
  rcases nested hS hX hV hR hl rX rV ⟨_, hzX, hzV⟩ with h | h
  · exact h
  exfalso
  have hc : IsPreconnected (points (sideWindow X u)) := by
    rcases P220.sideWindow_dirichlet hXv (hJ.good.ok X hX).1 u with h | h
    · exact (P201.dirichlet_iff1.1 h).1.isPreconnected
    · exact (P201.dirichlet_iff2.1 h).1.isPreconnected
  have hle : points (sideWindow X u) ⊆ points (sideWindow V t) := by
    rw [P209.points_sideWindow hXv, P209.points_sideWindow hVv]; exact preimage_mono h
  have hbig : points (sideWindow X u) ⊆ points (swp J V t b).domain :=
    fold_conn hc b _ hb hle (drawn_miss hJ.good hV hX (Ne.symm hl) h) ⟨z, hXE ▸ hzE, hz⟩
  -- the terminal cell would lie in one of its own children
  obtain ⟨x, hx⟩ := (trace_connected hXv).nonempty
  cases x using OnePoint.rec with
  | infty => exact (hJ.good.ok X hX).1 hx
  | coe y =>
    have hy : y ∈ frontier (points (swp J W s a).domain) := by
      have hO : IsOpen (points (swp J W s a).domain) := (swp J W s a).domain.isOpen
      rw [hO.frontier_eq, ← hXE]
      refine ⟨?_, fun h' => ?_⟩
      · rw [_root_.mem_closure_iff]
        intro O hO hyO
        obtain ⟨_, ⟨w, hw, rfl⟩, hwX⟩ := _root_.mem_closure_iff.1 ((P209.sides hXv u).clA hx) (pt '' O)
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ hO) ⟨y, hyO, rfl⟩
        exact ⟨w, hw, by rw [P209.points_sideWindow hXv]; exact hwX⟩
      · rw [P209.points_sideWindow hXv] at h'
        exact (side_disj hXv u).le_bot ⟨h', hx⟩
    obtain ⟨i, hyi, -⟩ := P201.exists_bl (O := (univ : Set ℂ)) isOpen_univ (mem_univ y)
    exact free_no_bad hJ hW s hp (bad_of (i := i) hy hyi hsub (fun w hw => hbig (hXE ▸ hw.1))
      (P202.index_of_mem (hsub hz)))

/-- The case of a base wall in the window. -/
theorem copy_base (h : CopyPair U J J') {r r' m : ℕ} {t : Side} {b : List ℕ} {V : Wall}
    (hD : CallerAt d J r m t b V) (hU : closure (points (sideWindow V t)) ⊆ points U)
    (hr' : Disjoint (wallTrace (comparisonWalls J') r') (V.side t)) :
    ∃ m' Y, CallerAt d J' r' m' t b Y ∧ SameCaller (callerFrom d J r m t b) (callerFrom d J' r' m' t b) := by
  have hV := occurs_of h.fair hD.wall hD.parity
  obtain ⟨n, Y, hn, hside, hnode⟩ := base_copy h.fair h.fair' h.loc h.fld h.lift h.lift' hV hU
  have hY : comparisonWalls J' (2 * n + 1) = some Y := (P220.comparisonWalls_odd _ _).trans hn
  have hnd : (callerFrom d J' r' (2 * n + 1) t b).node = (callerFrom d J r m t b).node := by
    rw [caller_node hY, caller_node hD.wall, hnode]
  refine ⟨2 * n + 1, Y, ⟨hY, ((h.fair'.good.valid false).1 _ ⟨_, hn⟩).2.1, Or.inr ?_, ?_⟩, ?_⟩
  · rw [hside]; exact hr'
  · rw [hnd]; exact hD.present
  · exact ⟨by rw [hnd], by rw [hnd], rfl, rfl⟩

/-- **Callers which descend from a common internal caller.** -/
theorem copy_descends (h : CopyPair U J J') {r r' n n' m : ℕ} {s s' t : Side} {a a' b : List ℕ} {W W' V R R' : Wall}
    (hR : comparisonWalls J r = some R) (hRp : WallParity false R)
    (hR' : comparisonWalls J' r' = some R') (hRp' : WallParity false R')
    (hC : CallerAt d J r n s a W) (hC' : CallerAt d J' r' n' s' a' W') (hD : CallerAt d J r m t b V)
    (hi : InternalCaller (callerFrom d J r n s a) (points U))
    (he : SameCaller (callerFrom d J r n s a) (callerFrom d J' r' n' s' a'))
    (hf : SameField (callerFrom d J r n s a) (callerFrom d J' r' n' s' a'))
    (hde : Descends (callerFrom d J r n s a) (callerFrom d J r m t b)) :
    ∃ m' t' b' Y, CallerAt d J' r' m' t' b' Y ∧ SameCaller (callerFrom d J r m t b) (callerFrom d J' r' m' t' b') := by
  have oW := occurs_of h.fair hC.wall hC.parity
  have oW' := occurs_of h.fair' hC'.wall hC'.parity
  have oV := occurs_of h.fair hD.wall hD.parity
  have oR := occurs_of h.fair hR hRp
  have n1 := caller_node (d := d) (r := r) (s := s) (a := a) hC.wall
  have n2 := caller_node (d := d) (r := r') (s := s') (a := a') hC'.wall
  have n3 := caller_node (d := d) (r := r) (s := t) (a := b) hD.wall
  have p1 := hC.present; rw [n1] at p1
  have p2 := hC'.present; rw [n2] at p2
  have p3 := hD.present; rw [n3] at p3
  obtain ⟨e, h1, h2, h3, h4⟩ := hde
  have n4 : ∀ (k : Fin 3) (i : Bool) (q : ℕ),
      (⟨(callerFrom d J r n s a).root, a ++ e, k, i, q⟩ : UnroutedCaller).node = swp J W s (a ++ e) := fun k i q =>
    caller_node (d := d) (r := r) (s := s) (a := a ++ e) hC.wall
  have h1 : (callerFrom d J r m t b).node.domain = (swp J W s (a ++ e)).domain := h1.trans (congrArg _ (n4 _ _ _))
  have h2 : (callerFrom d J r m t b).node.mean = (swp J W s (a ++ e)).mean := h2.trans (congrArg _ (n4 _ _ _))
  have h3 : (callerFrom d J r m t b).kind = if a ++ e = [] then 0 else if Even (a ++ e).length then 2 else 1 := h3
  have h4 : (callerFrom d J r m t b).interiorSide = (callerFrom d J r n s a).interiorSide := h4
  by_cases hen : e = []
  · subst hen
    rw [List.append_nil] at h1 h2 h3
    refine ⟨n', s', a', W', hC', ?_, ?_, h3.trans he.2.2.1, h4.trans he.2.2.2⟩
    · rw [h1, ← n1]; exact he.1
    · rw [h2, ← n1]; exact he.2.1
  obtain ⟨k0, kp⟩ := kind_eq he.2.2.1
  by_cases hp : (swp J W s (a ++ e)).present = true
  · -- the node is present: the same sweep in both copies
    obtain ⟨j, e', rfl⟩ := List.exists_cons_of_ne_nil hen
    have hj : (swp J W s (a ++ [j])).present = true := by
      have h5 : a ++ j :: e' = (a ++ [j]) ++ e' := by simp
      rw [h5, swp_append] at hp
      exact foldl_present _ _ _ hp
    have hU : closure (points (swp J W s a).domain) ⊆ points U := by
      have h5 := hi; unfold InternalCaller at h5; rwa [n1] at h5
    obtain ⟨c0, c1⟩ := same_live h oW oW' p2 (by rw [← n1, ← n2]; exact he.1) (by rw [← n1, ← n2]; exact he.2.1)
      (by unfold SameField at hf; rwa [n1, n2] at hf) k0 kp hU hj
    have c2 : swp J' W' s' (a' ++ j :: e') = swp J W s (a ++ j :: e') := by
      rw [swp_append, swp_append, c0, c1]
    have n5 := caller_node (d := d) (r := r') (s := s') (a := a' ++ j :: e') hC'.wall
    refine ⟨n', s', a' ++ j :: e', W', ⟨hC'.wall, hC'.parity, hC'.root, ?_⟩, ?_, ?_, ?_, h4.trans he.2.2.2⟩
    · rw [n5, c2]; exact hp
    · rw [n5, c2]; exact h1
    · rw [n5, c2]; exact h2
    · exact h3.trans (kind_append hen kp)
  · -- a node below a terminal cell: the base wall lies in that cell
    have hp0 := hp
    rw [swp_append] at hp0
    obtain ⟨e₁, j, e₂, rfl, q1, q2⟩ := first_absent e _ p1 hp0
    rw [← swp_append] at q1 q2
    have hdom : points (swp J V t b).domain ⊆
        points (cell (swp J W s (a ++ e₁)).domain (lay (swp J W s (a ++ e₁))) j) := by
      rw [← n3, h1]
      have h5 : a ++ (e₁ ++ j :: e₂) = (a ++ e₁) ++ (j :: e₂) := by simp
      rw [h5, swp_append]
      exact fold_domain_le e₂ (nextHalf (baseMean W s) (swp J W s (a ++ e₁)) j)
    obtain ⟨z, hz⟩ := node_nonempty h.fair oV t p3
    have hn : ¬ Live (swp J W s (a ++ e₁)) := fun hl =>
      q2 (decide_eq_true ⟨hl.1, hl.2, P202.index_of_mem (hdom hz)⟩)
    have tR : wallTrace (comparisonWalls J) r = R.loop.trace := by simp [wallTrace, hR]
    have rW : W = R ∨ Disjoint R.loop.trace (W.side s) := hC.root.imp
      (fun h => Option.some_injective _ (by rw [← hC.wall, h, hR])) fun h => tR ▸ h
    have rV : V = R ∨ Disjoint R.loop.trace (V.side t) := hD.root.imp
      (fun h => Option.some_injective _ (by rw [← hD.wall, h, hR])) fun h => tR ▸ h
    have hin := base_inside h.fair oW oV oR rW rV q1 hn p3 hdom
    have hinC : points (sideWindow V t) ⊆ points (swp J W s a).domain := by
      refine hin.trans ?_
      rw [swp_append]; exact fold_domain_le e₁ _
    have hU : closure (points (sideWindow V t)) ⊆ points U := by
      have h5 := hi; unfold InternalCaller at h5; rw [n1] at h5
      exact (closure_mono hinC).trans h5
    have hWv := valid_of (h.fair'.good.valid false) oW'
    have hVv := valid_of (h.fair.good.valid false) oV
    have hin' : ∀ w, pt w ∈ V.side t → pt w ∈ W'.side s' := fun w hw => by
      have h6 : w ∈ points (swp J W s a).domain := hinC (by rw [P209.points_sideWindow hVv]; exact hw)
      have h7 : w ∈ points (sideWindow W' s') := by
        refine swp_le J' W' s' a' ?_
        rw [← n2, ← he.1, n1]; exact h6
      rwa [P209.points_sideWindow hWv] at h7
    have tR' : wallTrace (comparisonWalls J') r' = R'.loop.trace := by simp [wallTrace, hR']
    have hWR : Disjoint R'.loop.trace (W'.side s') := by
      rcases hC'.root with h6 | h6
      · have h7 : W' = R' := Option.some_injective _ (by rw [← hC'.wall, h6, hR'])
        rw [← h7]; exact (side_disj hWv s').symm
      · exact tR' ▸ h6
    obtain ⟨m', Y, q3, q4⟩ := copy_base (r' := r') h hD hU (by
      rw [tR', disjoint_left]
      intro x hx hxV
      cases x using OnePoint.rec with
      | infty => exact (h.fair'.good.ok R' (occurs_of h.fair' hR' hRp')).1 hx
      | coe w => exact hWR.le_bot ⟨hx, hin' w hxV⟩)
    exact ⟨m', t, b, Y, q3, q4⟩

end CriticalFK.P231
